# sep-alg

Separation algebras and separation logic for any state type, in Lean 4 with Mathlib.

Resources come from the state type itself: a part of the state is described by a lens (or a
prism, or any setter), and two parts separate exactly when their updates commute. The logic needs
nothing else from the user.

| Library | What it holds |
| --- | --- |
| `SepAlg` | Separation algebras, quantales and convolution; resources as closed sets of functions and of relations; one points-to for lenses, prisms and any setter; conditional ownership through prisms; septraction; liberation of one step; the tactics `sep_cancel`, `sep_wand` and `sep_solve`, `sep_pull` (existentials, disjunctions and pure facts into Lean), `sep_mp` (using a wand among the resources; generically `res_mp`, modus ponens for any residual); named factors `x ∷ A`, given by `sep_name`, so that `sep_mp h using [a, b] as q` refers to resources by name, with no separate proof mode and the search `sep_auto`; assertions as an ordered commutative monoid, so big separating conjunctions are `Finset.prod`; and the connectives' monotonicity registered for Mathlib's `gcongr` and `grw` |
| `SepAlgTest` | Examples and regression tests |

## Building

Lean `v4.36.0-rc2`, Mathlib `v4.36.0-rc2`, and [`lean-optics`](https://github.com/fraware/lean-optics):

```sh
lake exe cache get
lake build
```

Everything builds with no `sorry`s; `SepAlgTest/Axioms.lean` checks, as it builds, that every
declaration uses no axioms beyond Lean's own.

## Related repositories

- [`rg-algebra`](https://github.com/onomatic/rg-algebra): a rely-guarantee algebra for concurrent
  programs, independent of this one.
- [`sep-rg`](https://github.com/onomatic/sep-rg): separation logic on concurrent programs, built
  on this repository and `rg-algebra`.
- [`sep-rg-showcase`](https://github.com/onomatic/sep-rg-showcase): worked examples of all three.
