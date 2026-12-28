# DocsFixture.ImplicitArguments — Declaration Signatures

Auto-extracted from `api-docs.db` by `scripts/extract_signatures.py`.

## DocsFixture.ImplicitArguments

```
structure DocsFixture.Game (A : Type) : Type
  where
    DocsFixture.Game.payoff : A → Nat
```
- `definition DocsFixture.Game.IsDominant {A : Type} {G : Game A} (a : A) : Prop`
- `definition DocsFixture.Game.const (A : Type) (n : Nat) : Game A`
- `theorem DocsFixture.Game.payoff_le {A : Type} {G : Game A} {a : A} (ha : IsDominant (G := G) a) (b : A) : G.payoff b ≤ G.payoff a`
- `theorem DocsFixture.Game.isDominant_const {A : Type} (n : Nat) (a : A) : IsDominant (G := const A n) a`
```
structure DocsFixture.DominantAction {A : Type} (G : Game A) : Type
  where
    DocsFixture.DominantAction.action : A
    DocsFixture.DominantAction.dominant : Game.IsDominant (G := G) self.action
```
- `theorem DocsFixture.Game.id_eq {A : Type} (G : Game A) : id G = G`

---
*7 declarations across 1 modules.*
