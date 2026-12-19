# Sharpened scalar certificate: C = 1

Status: written proof only; not kernel verified. Source inspiration: https://hexagonmath.org/api/v1/works/2612.03328v1/source?path=main.tex

Assume the hypotheses of HEXAGON-CERTIFICATE-FIRST-ATTACK.md. Write T=R/(2v)>=1. The near contribution is at most Kv R exp(-R/2)/pi. After dividing by Kv exp(-R/(4v)) (the K=0 case is trivial), it is at most R exp(-R/4)/pi <= 4/(e pi) < 1/2. The maximum follows by differentiation.

For the tail, the previous estimate gives Kv (16T+8/pi) exp(-2pi T). Its normalized value is at most (16T+8/pi) exp(-(2pi-1/2)T). Using pi>3, T>=1 and T<=exp(T-1), this is at most 19 exp(-11/2) < 1/2. Consequently the integral is <= Kv exp(-R/(4v)), so C=1 suffices. The constant is not claimed optimal.

No improvement to Kim's main theorem is claimed: matching his normalization, hypotheses and all prefactors remains necessary. Formalization and exact-head CI remain open.
