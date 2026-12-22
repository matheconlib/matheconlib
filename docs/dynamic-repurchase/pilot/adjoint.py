"""Numerical check of the conditional Bellman adjoint and the full fitted-AR(1) equilibrium.

The only inputs from the independent equilibrium solver are the converged delta and inclusive
values at each point. Reconstruct the conditional values, differentiate AR fitting, both
transition matrices, purchase probabilities and chronological holdings. Profile the two linear
coefficients. The central-difference calculation below is a separate check, not an adjoint input.
"""
import argparse
import csv
from pathlib import Path
import numpy as np
from common import B, DATA, FD_STEP, POINTS, W, X, Z, check, solve

N, T, I, S, H = 12, 4, 4, 10, 13
BETA = DATA['discount']
PRICE = np.asarray(DATA['price'])
MU = np.outer(DATA['nodes'], DATA['quality'])
# Differentiate along the axes of delta, four paths of length four, sigma and price.
NY = N + T*I
D = NY + 2
IDENTITY = np.eye(D)
DX = IDENTITY[N:NY].reshape(T, I, D)
NV = I*H*S


def transition(x, dx):
    """Fit the capped slope and its tangent on a fixed branch. All min/max choices are local."""
    u, y = x[:-1], x[1:]
    du, dy = dx[:-1], dx[1:]
    z = u - u.mean()
    w = y - y.mean()
    denom = z @ z
    assert denom > 1e-14
    raw = z @ w / denom
    draw = (w @ du + z @ dy - 2*raw*(z @ du)) / denom
    assert abs(abs(raw)-.95) > 1e-9
    rho = np.clip(raw, -.95, .95)
    drho = draw if abs(raw) < .95 else np.zeros_like(draw)
    a = y.mean() - rho*u.mean()
    da = dy.mean(0) - rho*du.mean(0) - u.mean()*drho
    err = y - a - rho*u
    derr = dy - da - rho*du - u[:, None]*drho
    sd = np.linalg.norm(err) / np.sqrt(len(x)-3)
    assert sd > 1e-8
    ds = (err @ derr) / (sd*(len(x)-3))
    mean = a/(1-rho)
    dmean = (da + mean*drho)/(1-rho)
    radius = 4*sd/np.sqrt(1-rho*rho)
    dr = radius*(ds/sd+rho*drho/(1-rho*rho))
    image = a + rho*x
    di = da + drho*x[:, None] + rho*dx
    lo, hi = x.argmin(), x.argmax()
    p, q = image.argmin(), image.argmax()
    span, dsp = max([(x[hi]-x[lo], dx[hi]-dx[lo]), (sd, ds)], key=lambda v: v[0])
    left, dl = min([(x[lo],dx[lo]),(image[p],di[p])], key=lambda v:v[0])
    right, dh = max([(x[hi],dx[hi]),(image[q],di[q])], key=lambda v:v[0])
    left, dl = min([(left-4*sd,dl-4*ds), max([(mean-radius,dmean-dr),(x[lo]-span,dx[lo]-dsp)],
                   key=lambda v:v[0])],key=lambda v:v[0])
    right, dh = max([(right+4*sd,dh+4*ds), min([(mean+radius,dmean+dr),(x[hi]+span,dx[hi]+dsp)],
                     key=lambda v:v[0])],key=lambda v:v[0])
    choices = (int(lo),int(hi),int(p),int(q),x[hi]-x[lo]>sd,
               x[lo]<image[p],x[hi]>image[q],mean-radius>x[lo]-span,mean+radius<x[hi]+span,
               min(x[lo],image[p])-4*sd<max(mean-radius,x[lo]-span),
               max(x[hi],image[q])+4*sd>min(mean+radius,x[hi]+span))
    grid = np.linspace(left, right, S)
    dg = np.linspace(dl, dh, S)

    def integrate(state, tangent):
        out = np.zeros((len(state), S))
        change = np.zeros((len(state), S, D))
        branch = []
        for i, current in enumerate(state):
            for node, weight in zip(check.NODES, check.WEIGHTS):
                forecast = a + rho*current + sd*node
                df = da + drho*current + rho*tangent[i] + ds*node
                if forecast < left:
                    out[i,0] += weight
                    branch.append(-1)
                    continue
                j = min(int((forecast-left)/(grid[1]-left)), S-2)
                branch.append(j)
                h = grid[j+1]-grid[j]
                t = (forecast-grid[j])/h
                dt = (df-dg[j]-t*(dg[j+1]-dg[j]))/h
                out[i,j] += weight*(1-t)
                out[i,j+1] += weight*t
                change[i,j] -= weight*dt
                change[i,j+1] += weight*dt
        np.testing.assert_allclose(out.sum(1),1.,atol=2e-14,rtol=0)
        np.testing.assert_allclose(change.sum(1),0.,atol=1e-11,rtol=0)
        return out, change, branch

    P, dP, bp = integrate(grid, dg)
    O, dO, bo = integrate(x, dx)
    expected = check.fitted(x)
    for v,ref in zip((grid,P,O),expected[:3]):
        np.testing.assert_allclose(v,ref,rtol=0,atol=1e-12)
    return dict(raw=raw, rho=rho, a=a, sd=sd, drho=drho, da=da, ds=ds, grid=grid, dg=dg,
                P=P, dP=dP, O=O, dO=dO, branch=(raw < -.95,raw > .95,bp,bo,choices))


def conditional(point, data):
    x = data['inclusive_values']
    fits = [transition(x[:,i],DX[:,i]) for i in range(I)]
    grid, P, O = [np.stack([f[k] for f in fits]) for k in ('grid','P','O')]
    q = BETA*np.abs(P).sum(2).max()
    assert q < 1
    flow = np.zeros((I,H))
    flow[:,1:] = data['delta'] + point[0]*MU - point[1]*PRICE
    v = np.zeros((I,H,S))
    for _ in range(500):
        new = np.logaddexp(grid[:,None,:],flow[:,:,None]+BETA*(v@P.swapaxes(1,2)))
        if np.max(abs(new-v)) < 2e-14:
            return fits,grid,P,O,flow,new,q
        v = new
    raise RuntimeError('conditional values did not converge')


def gradient(point,data):
    fits,grid,P,O,flow,v,q = conditional(point,data)
    dg,dP,dO = [np.stack([f[k] for f in fits]) for k in ('dg','dP','dO')]
    df = np.zeros((I,H,D))
    df[:,1:,:N] = np.eye(N)
    df[:,1:,-2] = MU
    df[:,1:,-1] = -PRICE
    keep = flow[:,:,None] + BETA*(v@P.swapaxes(1,2))
    r = np.exp(keep-v)
    L = np.eye(S) - BETA*r[:,:,:,None]*P[:,None,:,:]
    source = ((1-r[:,:,:,None])*dg[:,None,:,:] + r[:,:,:,None]*
              (df[:,:,None,:]+BETA*np.einsum('isjd,ihj->ihsd', dP, v)))

    # F contains the 12 product share errors and 16 inclusive-value errors.
    # Columns 0:D of its Jacobian hold the conditional values fixed.
    # Remaining columns perturb the 520 values directly.
    future = O @ v.swapaxes(1,2)
    d_ev = np.empty((I,T,H,D+NV))
    d_ev[:,:,:,:D] = np.einsum('itsd,ihs->ithd',dO,v)
    d_ev[:,:,:,D:] = np.einsum('its,ihsk->ithk', O, np.eye(NV).reshape(I,H,S,NV))
    mass = np.zeros((I,H))
    mass[:,0] = DATA['weights']
    dm = np.zeros((I,H,D+NV))
    F = np.zeros((NY,D+NV))
    for t in range(T):
        np.testing.assert_allclose(mass,data['holdings'][t],rtol=0,atol=1e-10)
        np.testing.assert_allclose(dm.sum(1),0.,rtol=0,atol=1e-10)
        j = slice(3*t,3*t+3)
        new = slice(3*t+1,3*t+4)
        buy = data['delta'][j]+point[0]*MU[:,j]+BETA*future[:,t,new]
        dbuy = BETA*d_ev[:,t,new,:]
        dbuy[:,:,:N] += np.eye(N)[j]
        dbuy[:,:,D-2] += MU[:,j]
        x = np.logaddexp.reduce(buy, axis=1)
        np.testing.assert_allclose(x,data['inclusive_values'][t],rtol=0,atol=1e-10)
        cond = np.exp(buy-x[:,None])
        dx = np.einsum('ij,ijk->ik',cond,dbuy)
        dc = cond[:,:,None]*(dbuy-dx[:,None,:])
        F[N+t*I:N+(t+1)*I] = dx
        F[N+t*I:N+(t+1)*I,:D] -= DX[t]
        keep = flow + BETA*future[:,t]
        dk = BETA*d_ev[:,t]
        dk[:,:,:D] += df
        prob = np.exp(x[:,None]-np.logaddexp(x[:,None],keep))
        dp = (prob*(1-prob))[:,:,None]*(dx[:,None,:]-dk)
        bought = mass*prob
        db = dm*prob[:,:,None]+mass[:,:,None]*dp
        mass -= bought
        dm -= db
        mass[:,new] = bought.sum(1)[:,None]*cond
        dm[:,new] = db.sum(1)[:,None,:]*cond[:,:,None] + bought.sum(1)[:,None,None]*dc
        F[j] = dm[:,new].sum(0)
        np.testing.assert_allclose(mass[:,new].sum(0),data['shares'][j],atol=1e-10,rtol=0)

    # Eliminate conditional values by small independent solves. Solve the transpose
    # of the resulting 28-equation system once for the profiled scalar objective.
    C = F[:,D:]
    tangent = np.linalg.solve(L, source)
    A = F[:,:D]+C@tangent.reshape(NV,D)
    y = data['delta']-point[1]*PRICE
    residual = np.eye(N)-X@B
    g = 2*residual.T @ Z @ W @ Z.T @ residual @ y / N
    eta = np.linalg.solve(A[:,:NY].T, np.r_[g,np.zeros(T*I)])
    lam = np.linalg.solve(L.swapaxes(-1,-2), (-C.T@eta).reshape(I,H,S,1))[...,0]
    grad = np.array([0.,-PRICE@g])-eta@F[:,NY:D]+lam.ravel()@source.reshape(NV,D)[:,NY:]
    # A separate forward contraction checks the adjoint, then gives the paths
    # for the per-type gradient checks, including active slope caps.
    directions = np.vstack([np.linalg.solve(A[:,:NY],-A[:,NY:]),np.eye(2)])
    np.testing.assert_allclose(grad,g@directions[:N]+[0.,-PRICE@g],rtol=0,atol=1e-11)
    value_grad = tangent @ directions
    return grad,directions,fits,value_grad,q


def run(out):
    rows = []
    summary = []
    for j,point in enumerate(POINTS):
        data,_,_,value = solve(point)
        grad,dirs,fits,dv,q = gradient(point,data)
        for k,direction in enumerate(np.eye(2)):
            # Compare at the advertised step first. If a pair straddles a knot,
            # retain its discrepancy and halve until both sides use the center branch.
            step = FD_STEP
            crossed = set()
            for attempt in range(13):
                pert = []
                for sign in [1,-1]:
                    p = point + sign*step*direction
                    a,_,_,obj = solve(p)
                    b = conditional(p,a)
                    pert.append((b[0],b[5],obj))
                high,low = pert
                fd = (high[2]-low[2])/(2*step)
                if attempt==0:
                    original_fd = fd
                changes = set()
                for i,f in enumerate(fits):
                    for label,h,l,center in zip(('low_cap','high_cap','P','O','grid'), high[0][i]['branch'],
                                                low[0][i]['branch'],f['branch']):
                        if h!=center or l!=center:
                            changes.add(f'{i}-{label}')
                if not changes:
                    break
                crossed |= changes
                step /= 2
            else:
                raise ValueError('no stable local branch', j, k)
            if crossed:
                print('point',j,'direction',k,'changed',sorted(crossed),'new step',step,flush=True)
            for i,f in enumerate(fits):
                h,l = high[0][i],low[0][i]
                assert h['branch']==f['branch']==l['branch'], (i,j,k,'branch change')
                errors = []
                slopes = []
                for key,dkey in [('rho','drho'),('a','da'),('sd','ds'),('grid','dg'),('P','dP'),('O','dO')]:
                    analytic = f[dkey] @ dirs[:,k]
                    numeric = (h[key]-l[key])/(2*step)
                    errors.append(np.max(np.abs(analytic-numeric)))
                    if key in ['rho','a','sd']:
                        slopes.append(analytic)
                err = np.max(abs(dv[i,:,:,k]-(high[1][i]-low[1][i])/(2*step)))
                rows.append([j,i,k,f['raw'],f['rho'],int(abs(f['raw'])>.95),*slopes,*errors,err])
            summary.append([j,*point,k,value,grad[k],original_fd,abs(grad[k]-original_fd),
                            step,' '.join(sorted(crossed)),fd,abs(grad[k]-fd),q])
        print(j,'gradient',grad,'finite difference gap',max(r[-2] for r in summary[-2:]),flush=True)
    bytype = np.asarray(rows)
    print('Max errors for slope, intercept, scale, grid, P, O and values',bytype[:,9:].max(0),flush=True)
    assert np.isfinite(bytype).all() and np.count_nonzero(bytype[:,5])==30
    assert (bytype[bytype[:,5]==1,6]==0).all()
    assert max(row[7] for row in summary) < 1e-6
    assert max(row[-2] for row in summary) < 1e-6
    assert bytype[:,9:].max() < 1e-6
    out.mkdir()
    for name,head,vals in [
        ('by-type.csv',['point','type','direction','raw','slope','clipped','d_slope','d_intercept','d_scale',
                        'slope_gap','intercept_gap','scale_gap','grid_gap','P_gap','O_gap','value_gap'],rows),
        ('objective.csv',['point','sigma','price_coefficient','direction','objective','adjoint','central_1e-5','gap_1e-5',
                          'local_step','crossed_types','central_local','gap_local',
                          'max_discounted_row_sum'],summary)]:
        with (out/name).open('x',newline='') as fp:
            writer = csv.writer(fp,lineterminator='\n')
            writer.writerow(head)
            writer.writerows(vals)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out',type=Path)
    run(parser.parse_args().out)
