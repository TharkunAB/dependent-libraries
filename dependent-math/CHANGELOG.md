# Revision history for dependent-math

## 0.5.2.0 -- 2026-12-17

* Fix substitution under linear HOL quantifiers. Add scope witnesses and
  simultaneous substitution for linear sequents.
* Preserve captured continuations when moving a let through a proof.
  Prove typing for open zeta reduction with the supported return forms.
* Add naturality laws for dependent sums and prove the identity law for
  the action of dependent products with fixed choices.
* Prove that distinct active interaction pairs are disjoint.

## 0.5.1.1 -- 2026-12-16

* Mark `lafontCriticalPairIrrel` and `holCProofIrrel` in
  `Data.Logic.Adjoint.HOL.Dependent` with `NOINLINE` pragmas so `-O2`
  interface files load cleanly in downstream modules.

## 0.5.1.0 -- 2026-12-15

* Extend `Data.Logic.Adjoint.Mode.Dependent` with permission-set intersection
  (`boolAnd`, `permAnd`, `inPermAndIntro`/`Fst`/`Snd`), context mode relabeling
  (`mapModeCtx`), and Cartesian product adjoint mode theories (`ProdMode`,
  `ProdGe`, `ProdHasRule`, `prodModeTheory`, and coordinate context witnesses).
* Add `Data.Logic.Adjoint.Dual.Dependent` for involutive dual adjoint mode
  theories, pairwise sequent compatibility (`Compat`, `WfSeq`), dual completion,
  intuitionistic envelopes, value/hypothesis mode classes, and Ghost Doubling.
* Add `Data.Logic.Adjoint.HOL.Dependent` for the 3-mode classical HOL dual mode
  theory, syntactic Lafont proof irrelevance (`ProofEquiv`), `HOLCalc` soundness
  and non-degeneracy, mode-sensitive Hilbert choice, a classical tripos
  (`holTripos`), and a pairing of intuitionistic mode theory, tripos and
  fiberwise nucleus (`intTriposModeTheory`, `TriposALBridge`).
* Add `Data.Logic.Adjoint.Level.Dependent` for predicative universe-level
  join-semilattice ACUI normal forms, decidable entailment and equality,
  formation-level codes with a Hook-Howe bound, and mode boundary checks
  on descriptors.
* Add `Data.Logic.Adjoint.NonComputable.Dependent` for the 4-mode
  soundness-by-executability lattice, 5-mode dual HOL bridge, `NCTerm` calculus
  with constructive logical canonicity, and direct/set-model soundness for
  classical choice.
* Add `AdjointLayersLaws` law tests covering product mode theories and the
  adjoint dual, HOL, universe-level, and non-computable modules.

## 0.5.0.0 -- 2026-12-15

* Add 62 modules covering Scott-encoded lambda lemmas, total/substructural/
  exponential combinatory algebras, commutative semirings and dimension-indexed
  semiring matrices, Geometry of Interaction token machines and Lafont
  interaction combinators, intuitionistic adjoint logic and Herbelin collapse,
  relation-indexed slice categories, tripos-to-topos constructions, and
  realizability (assemblies, CwFs, System T realizability, realizability topoi).
* Add `CombinatoryLinearLaws` and `AdjointRealizabilityLaws` test modules.

## 0.4.1.0 -- 2026-12-14

* Add 34 modules covering retained witnesses, finite equality-constrained tree
  automata, de Bruijn lambda calculus and Tromp BLC, unified combinator and Iota
  calculi, Hilbert/substructural logic, Edinburgh LF tree and flat DAG checkers,
  and Goedel System T normalization and confluence.
