# Scalar constant: exact extremal reduction and numerical candidate

Source: https://hexagonmath.org/api/v1/works/2612.03328v1/source?path=main.tex (equations key_inequality and prop).

For v>=1, R>=2v, K>0, the maximal admissible g is exactly K min(v|t|,v^2 t^2 exp(v|t|-R)). Let w=W(exp(R)) be the positive solution w exp(w)=exp(R), and s=w/v. The optimal universal constant is exactly the supremum over v>=1,R>=2v of

2 exp(R/(4v)) [v integral_0^s pi t^2 exp(vt-R)/sinh(pi t)^2 dt + integral_s^infty pi t/sinh(pi t)^2 dt].

This equality follows by pointwise domination and attainment by the envelope for every parameter pair. The tail integral is s coth(pi s)-log(2 sinh(pi s))/pi. Numerical quadrature and differential evolution on 1<=v<=30, 1<=R/(2v)<=15 locate a candidate maximum at v=1,R=2, value 0.1099839491296. This is not a certified global maximum or rigorous numerical enclosure. The global maximization is still open.

A rigorous improved upper bound C=1/2 follows from the previous split T=R/(2v)>=1. The normalized near term is <=4/(e pi). For t>=T, sinh(pi t)>= (2/5) exp(pi t), since exp(-2pi)<1/5. The normalized tail is therefore <= (25/4)(T+1/(2pi)) exp(-(2pi-1/2)T), decreasing for T>=1. Its value at T=1 plus 4/(e pi) is <1/2 (e.g. pi>3.14, e>2.718). Thus the exact supremum lies below 1/2. The numerical candidate is approximately 0.11. No Lean or CI verification claimed.

Kim's source uses an implicit multiplicative constant in the locality estimate and v=O(1+beta J), eta=Omega(1+log(1+1/(beta J))). This scalar result applies with R=eta r when R>=2v and v>=1; it does not establish an explicit main theorem prefactor without tracking those constants and the other regimes.
