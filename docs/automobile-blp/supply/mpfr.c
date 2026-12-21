/* Outward-rounded MPFR interval arithmetic, 160 bits. No global rounding mode.
   Explicit outside/other attraction sums avoid subtracting probabilities
   from 1. B is conditional on all individual moves being unprofitable at
   constant costs; zero-mass moves still supply those individual optimality
   inequalities. */
#include <math.h>
#include <mpfr.h>
#include <stdint.h>
#include <stdlib.h>
typedef struct {
  mpfr_t l, h;
} I;
static void init(I *z) {
  mpfr_init2(z->l, 160);
  mpfr_init2(z->h, 160);
}
static void clear(I *z) {
  mpfr_clear(z->l);
  mpfr_clear(z->h);
}
static void set(I *z, double x) {
  mpfr_set_d(z->l, x, MPFR_RNDD);
  mpfr_set_d(z->h, x, MPFR_RNDU);
}
static void copy(I *z, const I *x) {
  mpfr_set(z->l, x->l, MPFR_RNDD);
  mpfr_set(z->h, x->h, MPFR_RNDU);
}
static void add(I *z, const I *x, const I *y) {
  mpfr_add(z->l, x->l, y->l, MPFR_RNDD);
  mpfr_add(z->h, x->h, y->h, MPFR_RNDU);
}
static void neg(I *z, const I *x) {
  I t;
  init(&t);
  mpfr_neg(t.l, x->h, MPFR_RNDD);
  mpfr_neg(t.h, x->l, MPFR_RNDU);
  copy(z, &t);
  clear(&t);
}
static void sub(I *z, const I *x, const I *y) {
  I t;
  init(&t);
  neg(&t, y);
  add(z, x, &t);
  clear(&t);
}
static void mul(I *z, const I *x, const I *y) {
  I t;
  init(&t);
  mpfr_t q;
  mpfr_init2(q, 160);
  mpfr_set_inf(t.l, 1);
  mpfr_set_inf(t.h, -1);
  const mpfr_t *xx[2] = {&x->l, &x->h}, *yy[2] = {&y->l, &y->h};
  for (int i = 0; i < 2; i++)
    for (int j = 0; j < 2; j++) {
      mpfr_mul(q, *xx[i], *yy[j], MPFR_RNDD);
      if (mpfr_less_p(q, t.l))
        mpfr_set(t.l, q, MPFR_RNDD);
      mpfr_mul(q, *xx[i], *yy[j], MPFR_RNDU);
      if (mpfr_greater_p(q, t.h))
        mpfr_set(t.h, q, MPFR_RNDU);
    }
  copy(z, &t);
  clear(&t);
  mpfr_clear(q);
}
static int divp(I *z, const I *x, const I *y) {
  if (mpfr_sgn(y->l) <= 0)
    return 0;
  I t;
  init(&t);
  mpfr_ui_div(t.l, 1, y->h, MPFR_RNDD);
  mpfr_ui_div(t.h, 1, y->l, MPFR_RNDU);
  mul(z, x, &t);
  clear(&t);
  return 1;
}
static int expo(I *z, const I *x, int em1) {
  if (mpfr_cmp_si(x->l, -1000000) < 0 || mpfr_cmp_si(x->h, 1000000) > 0)
    return 0;
  if (em1) {
    mpfr_expm1(z->l, x->l, MPFR_RNDD);
    mpfr_expm1(z->h, x->h, MPFR_RNDU);
  } else {
    mpfr_exp(z->l, x->l, MPFR_RNDD);
    mpfr_exp(z->h, x->h, MPFR_RNDU);
  }
  return 1;
}
static void absi(I *z, const I *x) {
  I t;
  init(&t);
  if (mpfr_sgn(x->l) >= 0)
    copy(&t, x);
  else if (mpfr_sgn(x->h) <= 0)
    neg(&t, x);
  else {
    mpfr_set_zero(t.l, 1);
    mpfr_neg(t.h, x->l, MPFR_RNDU);
    if (mpfr_greater_p(x->h, t.h))
      mpfr_set(t.h, x->h, MPFR_RNDU);
  }
  copy(z, &t);
  clear(&t);
}
static I *arr(size_t n) {
  if (n > SIZE_MAX / sizeof(I))
    return NULL;
  I *z = malloc(n * sizeof(I));
  if (!z)
    return NULL;
  for (size_t k = 0; k < n; k++) {
    init(z + k);
    set(z + k, 0);
  }
  return z;
}
static void freea(I *z, size_t n) {
  if (z) {
    for (size_t k = 0; k < n; k++)
      clear(z + k);
    free(z);
  }
}
void ito_enclose(size_t n, size_t nd, size_t nf, size_t nm, const double *p,
                 const double *x, const double *w, const double *a,
                 const double *u, const size_t *js, const size_t *mj,
                 const double *md, const double *mw, double *out) {
  out[0] = -INFINITY;
  out[1] = INFINITY;
  out[2] = INFINITY;
  if (n == SIZE_MAX || nf > SIZE_MAX / 2 || nd > SIZE_MAX / n ||
      nd > SIZE_MAX / nf)
    return;
  I *q = arr(nd * nf), *rest = arr(nd * nf), *at = arr(n), *pre = arr(n + 1),
    *suf = arr(n + 1), *dq = arr(nf), *total = arr(nf), *best = arr(2 * nf);
  I s[18];
  for (int k = 0; k < 18; k++) {
    init(s + k);
    set(s + k, 0);
  }
  if (!q || !rest || !at || !pre || !suf || !dq || !total || !best)
    goto done;
  for (size_t k = 0; k < 2 * nf; k++)
    mpfr_set_inf(best[k].h, 1);
  /* s: 0,1 scratch; 2 denominator; 3 exp; 4 expm1; 5 factor;
     6 dq scratch; 7 qprime; 8 revenue; 9 weighted revenue total;
     10 abs; 11 other sum; 12 dominance; 13 ratio; 14 price;
     15 draw weight; 16 mixture mass; 17 l1 total. */
  for (size_t i = 0; i < nd; i++) {
    set(pre, 1);
    set(suf + n, 0);
    for (size_t j = 0; j < n; j++) {
      set(s, a[i]);
      set(s + 1, x[j]);
      mul(s, s, s + 1);
      set(s + 1, u[i * n + j]);
      sub(s, s + 1, s);
      if (!expo(at + j, s, 0))
        goto done;
      add(pre + j + 1, pre + j, at + j);
    }
    for (size_t j = n; j-- > 0;)
      add(suf + j, suf + j + 1, at + j);
    for (size_t k = 0; k < nf; k++) {
      size_t j = js[k];
      if (!divp(q + i * nf + k, at + j, pre + n))
        goto done;
      add(s, pre + j, suf + j + 1);
      if (!divp(rest + i * nf + k, s, pre + n))
        goto done;
    }
  }
  for (size_t h = 0; h < nm; h++) {
    size_t own = 0;
    while (own < nf && js[own] != mj[h])
      own++;
    if (own == nf)
      goto done;
    for (size_t k = 0; k < nf; k++)
      set(dq + k, 0);
    set(s + 8, 0);
    for (size_t i = 0; i < nd; i++) {
      set(s, a[i]);
      set(s + 1, -md[h]);
      mul(s, s, s + 1);
      if (!expo(s + 3, s, 0) || !expo(s + 4, s, 1))
        goto done;
      I *qi = q + i * nf, *ri = rest + i * nf;
      mul(s + 2, qi + own, s + 3);
      add(s + 2, s + 2, ri + own);
      mul(s + 5, qi + own, s + 4);
      if (!divp(s + 5, s + 5, s + 2))
        goto done;
      mul(s + 7, qi + own, s + 3);
      if (!divp(s + 7, s + 7, s + 2))
        goto done;
      set(s + 15, w[i]);
      for (size_t k = 0; k < nf; k++) {
        if (k == own)
          mul(s + 6, s + 5, ri + own);
        else {
          mul(s + 6, s + 5, qi + k);
          neg(s + 6, s + 6);
        }
        mul(s + 6, s + 6, s + 15);
        add(dq + k, dq + k, s + 6);
      }
      set(s, md[h]);
      mul(s, s, s + 7);
      mul(s, s, s + 15);
      add(s + 8, s + 8, s);
    }
    for (size_t k = 0; k < nf; k++) {
      set(s + 14, p[js[k]]);
      set(s, x[js[k]]);
      add(s + 14, s + 14, s);
      mul(s, s + 14, dq + k);
      add(s + 8, s + 8, s);
    }
    set(s + 16, mw[h]);
    mul(s, s + 8, s + 16);
    add(s + 9, s + 9, s);
    for (size_t k = 0; k < nf; k++) {
      mul(s, dq + k, s + 16);
      add(total + k, total + k, s);
    }
    /* Strict aggregate own-sales sign and strict diagonal dominance. */
    int sign = md[h] > 0 ? 1 : 0;
    if ((md[h] > 0 && mpfr_sgn(dq[own].h) < 0) ||
        (md[h] < 0 && mpfr_sgn(dq[own].l) > 0)) {
      set(s + 11, 0);
      for (size_t k = 0; k < nf; k++)
        if (k != own) {
          absi(s + 10, dq + k);
          add(s + 11, s + 11, s + 10);
        }
      absi(s + 10, dq + own);
      sub(s + 12, s + 10, s + 11);
      if (mpfr_sgn(s[12].l) > 0) {
        absi(s + 10, s + 8);
        if (!divp(s + 13, s + 10, s + 12))
          goto done;
        if (mpfr_less_p(s[13].h, best[2 * own + sign].h))
          copy(best + 2 * own + sign, s + 13);
      }
    }
  }
  for (size_t k = 0; k < nf; k++) {
    absi(s + 10, total + k);
    add(s + 17, s + 17, s + 10);
  }
  out[0] = mpfr_get_d(s[9].l, MPFR_RNDD);
  out[1] = mpfr_get_d(s[17].h, MPFR_RNDU);
  out[2] = 0;
  for (size_t k = 0; k < 2 * nf; k++) {
    double b = mpfr_get_d(best[k].h, MPFR_RNDU);
    if (b > out[2])
      out[2] = b;
  }
done:
  freea(q, nd * nf);
  freea(rest, nd * nf);
  freea(at, n);
  freea(pre, n + 1);
  freea(suf, n + 1);
  freea(dq, nf);
  freea(total, nf);
  freea(best, 2 * nf);
  for (int k = 0; k < 18; k++)
    clear(s + k);
}
