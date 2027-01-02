"""Policy iteration on the seven public AR(1) points, conditional and coupled tests."""
import argparse
import csv
from pathlib import Path
from time import perf_counter_ns
import numpy as np
from common import POINTS, KEYS, DATA, check, objective, solve
from adjoint import BETA, PRICE, MU, H, S, I, T, conditional, gradient

def policy_step(P,keep,tv,res):
    # With the current logit probabilities fixed, solve for V(policy) - V.
    p_keep=np.exp(keep-tv)
    A=np.eye(S)-BETA*p_keep[...,None]*P[:,None]
    return np.linalg.solve(A,res[...,None])[...,0]

def fixed(data,policy):
    grid,P,flow=data
    v=np.zeros((I,H,S))
    for k in range(1,501):
        keep=flow[:,:,None]+BETA*(v@P.swapaxes(-1,-2))
        tv=np.logaddexp(grid[:,None,:],keep)
        res=tv-v
        err=np.max(abs(res))
        if err<2e-14:
            return v,k,err
        v=v+policy_step(P,keep,tv,res) if policy else tv
    raise ArithmeticError('conditional Bellman residual')

def coupled(point,method):
    # Same initial values, refit, chronological inversion, relaxation and raw residual.
    shares=np.array(DATA['fitted']['shares']).reshape(T,3)
    weights=np.array(DATA['weights'])
    total=shares.sum(1)
    x=np.tile(np.log(total/(1-total))[:,None],(1,I))
    v=np.zeros((I,H,S))
    mu=point[0]*MU
    payment=point[1]*PRICE
    calls=0
    def sweep(x,v):
        nonlocal calls
        calls+=1
        matrices=[check.fitted(z) for z in x.T]
        grid,P,O=[np.stack(a) for a in list(zip(*matrices))[:3]]
        expected=(O@v.swapaxes(1,2)).swapaxes(0,1)
        flow=np.zeros((I,H))
        mass=np.zeros_like(flow)
        mass[:,0]=weights
        delta=np.empty(12)
        nx=np.empty_like(x)
        implied=np.empty_like(shares)
        purchase=np.empty_like(x)
        history=[]
        for t in range(T):
            first=3*t
            old=slice(0,first+1)
            new=slice(first+1,first+4)
            rows=slice(first,first+3)
            history.append(mass.copy())
            keep=flow[:,old]+BETA*expected[t,:,old]
            scale=np.sum(mass[:,old]*np.exp(-np.logaddexp(x[t,:,None],keep)),axis=1)
            offset=mu[:,rows]+BETA*expected[t,:,new]
            delta[rows]=np.log(shares[t])-np.log(scale@np.exp(offset))
            flow[:,new]=delta[rows]+mu[:,rows]-payment[rows]
            buy=delta[rows]+offset
            nx[t]=np.logaddexp.reduce(buy,axis=1)
            fraction=1/(1+np.exp(keep-nx[t,:,None]))
            total_buying=np.sum(mass[:,old]*fraction,axis=1)
            purchase[t]=total_buying/weights
            mass[:,old]*=1-fraction
            mass[:,new]=total_buying[:,None]*np.exp(buy-nx[t,:,None])
            implied[t]=mass[:,new].sum(0)
        keep=flow[:,:,None]+BETA*(v@P.swapaxes(-1,-2))
        tv=np.logaddexp(grid[:,None,:],keep)
        result=dict(delta=delta,shares=implied.ravel(),inclusive_values=nx,
                    holdings=np.asarray(history),purchase_probabilities=purchase)
        return nx-x,tv-v,result,(P,keep,tv)
    def unpack(z):
        return z[:x.size].reshape(x.shape),z[x.size:].reshape(v.shape)
    def residual(z):
        rx,rv,_,_=sweep(*unpack(z))
        return np.concatenate([rx.ravel(),rv.ravel()])
    for k in range(1,501):
        dx,dv,result,work=sweep(x,v)
        err=max(np.max(abs(dx)),np.max(abs(dv)))
        if not np.isfinite(err):
            raise ArithmeticError('nonfinite panel residual')
        if err<1e-12:
            return result,k,err,calls
        if method=='policy':
            dv=policy_step(*work,dv)
        elif method=='krylov' and k>5:
            # One restarted GMRES cycle approximates the Newton step. Refits are
            # included in each Jacobian product. Fall back to the original map.
            from scipy.sparse.linalg import LinearOperator,gmres
            z=np.concatenate([x.ravel(),v.ravel()])
            r=np.concatenate([dx.ravel(),dv.ravel()])
            def jvp(y):
                if not np.any(y):
                    return np.zeros_like(y)
                h=1e-6/np.linalg.norm(y)
                return (residual(z+h*y)-r)/h
            A=LinearOperator((len(z),len(z)),matvec=jvp,dtype=float)
            step,info=gmres(A,-r,rtol=.03,atol=0,restart=12,maxiter=1)
            if info>=0 and np.isfinite(step).all():
                trial=z+step
                if max(abs(residual(trial))) < .9*err:
                    x,v=unpack(trial)
                    continue
        x=x+.65*dx
        v=v+.65*dv
    raise ArithmeticError('panel residual')

def save(out,rows):
    with out.open('x',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)

def run(out,rounds,krylov):
    out.mkdir()
    methods=['value','policy']+(['krylov'] if krylov else [])
    checks=[]
    inputs=[]
    for i,point in enumerate(POINTS):
        ref,_,_,q=solve(point)
        grad=gradient(point,ref)[0]
        _,g,P,_,f,v,_=conditional(point,ref)
        inputs.append((g,P,f))
        for method in methods:
            a,n,e,calls=coupled(point,method)
            diff={name+'_gap':np.max(abs(a[name]-ref[name])) for name in KEYS}
            diff['objective_gap']=abs(q-objective(a['delta'],point))
            diff['adjoint_gap']=max(abs(grad-gradient(point,a)[0]))
            # Independent check through complete refits at the same local steps as adjoint.py.
            h=6.25e-7 if i==3 else 1e-5
            def score(p):
                return objective(coupled(p,method)[0]['delta'],p)
            fd=np.array([(score(point+d)-score(point-d))/(2*h) for d in np.eye(2)*h])
            assert max(diff.values())<1e-8 and max(abs(fd-grad))<1e-6
            fixed_info=dict(fixed_steps='',fixed_error='',fixed_value_gap='')
            if method!='krylov':
                vf,nf,ef=fixed(inputs[-1],method=='policy')
                assert np.max(abs(v-vf))<1e-12
                fixed_info=dict(fixed_steps=nf,fixed_error=ef,fixed_value_gap=np.max(abs(v-vf)))
            checks.append(dict(point=i,method=method,steps=n,sweeps=calls,residual=e,
                               **fixed_info,**diff,step=h,fd_gap=max(abs(fd-grad))))
            print(i,method,n,calls,e,checks[-1]['fd_gap'],flush=True)
    save(out/'checks.csv',checks)
    timings=[]
    from itertools import permutations
    for part in ['fixed','coupled']:
        orders=list(permutations(methods if part=='coupled' else methods[:2]))
        for r in range(rounds):
            for method in orders[r%len(orders)]:
                t=perf_counter_ns()
                if part=='fixed':
                    for inp in inputs:
                        fixed(inp,method=='policy')
                else:
                    for p in POINTS:
                        coupled(p,method)
                timings.append(dict(part=part,round=r,method=method,ns_for_seven=perf_counter_ns()-t))
    save(out/'timing.csv',timings)
    for part in ['fixed','coupled']:
        for method in methods:
            ms=[r['ns_for_seven']/1e6 for r in timings if r['part']==part and r['method']==method]
            if ms:
                print(part,method,np.median(ms),min(ms),max(ms))
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out',type=Path)
    parser.add_argument('--rounds',type=int,default=12)
    parser.add_argument('--krylov',action='store_true',help='include optional SciPy GMRES test')
    args=parser.parse_args()
    run(args.out,args.rounds,args.krylov)
