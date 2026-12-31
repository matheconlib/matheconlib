/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib.RevealedPreference.GARP

/-! # Reindexing and finite character independent of Reny rationalization -/

set_option linter.privateModule false

assert_not_exists MathEconLib.RevealedPreference.RenyRationalizes

open MathEconLib.RevealedPreference

example {L : ℕ} {T S : Type*} (p q : T → Bundle L) (f : S → T)
    {s t : S} (hst : RevealedPreferred (p ∘ f) (q ∘ f) s t) :
    RevealedPreferred p q (f s) (f t) :=
  revealedPreferred_reindex p q f hst

example {L : ℕ} {T S : Type*} (p q : T → Bundle L) (f : S → T)
    (hg : GraphGARP p q) : GraphGARP (p ∘ f) (q ∘ f) :=
  graphGARP_reindex p q f hg

example {L : ℕ} {T : Type*} (p q : T → Bundle L)
    {s t : T} (hst : RevealedPreferred p q s t) :
    ∃ (F : Finset T) (hs : s ∈ F) (ht : t ∈ F),
      RevealedPreferred (fun z : F => p z) (fun z : F => q z) ⟨s, hs⟩ ⟨t, ht⟩ :=
  exists_finset_revealedPreferred p q hst

example {L : ℕ} {T : Type*} (p q : T → Bundle L) :
    GraphGARP p q ↔ ∀ F : Finset T, GraphGARP (fun z : F => p z) (fun z : F => q z) :=
  graphGARP_iff_all_finite_restrictions p q
