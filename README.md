# A universal interpreter, a normal form and Levin search for Cobham's class in Lean 4

Lean 4 proof that Cobham's class of word functions (identity, `[]`, the successors, the pairing
projections and `smash`, closed under composition, pairing and limited recursion on notation)
is exactly the class of functions computed in polynomial time by a concrete machine model, with
the consequences built on top of it:

- `CobhamLean.cobham_iff_polyTime : Cobham f ↔ PolyTime f` (Cobham's theorem, both directions),
  and `CobhamLean.inP_iff_cobham` for languages;
- programs: Cobham terms (type `WTerm`, a syntax with a total, clamped evaluator) denote exactly Cobham's class (`cobham_iff_exists_wterm`), and every
  two-tier Bellantoni–Cook safe-recursion term denotes a function in it (`safe_to_cobham`);
- a step-clocked universal interpreter of Cobham terms that runs in polynomial time
  (`polyTime_universalSteps`) and the normal form it gives: every function of Cobham's class is
  the interpreter applied to (code, input, polynomial clock) (`cobham_iff_normalForm`), with one
  interpreter of fixed recursion depth (`exists_depth_normalForm`);
- clocked Levin search over Cobham terms: each search is in Cobham's class (`cobham_levinT`), and
  if `P = NP` some search decides SAT (`levinT_optimality`);
- positive 1-in-3-SAT: every NP language reduces to it (`polyRed_oneInThreeSAT`, through the
  Cook–Levin construction and a clause gadget), 3-SAT reduces to it, it is NP-complete
  (`oneInThreeSAT_np_complete`); if `P = NP` it is decided by a Cobham reduction to SAT followed
  by Levin search (`pEqNP_oneInThreeSAT_levin`); the polymorphisms of the 1-in-3 relation are the
  projections (`polN_atomΓ_eq_proj`).

Two statements equivalent to `P = NP` are also stated in the framework,
`pEqNP_iff_cobham_sat` and `pEqNP_iff_exists_levinT`. They are reformulations; nothing here
asserts `P = NP` or its negation.

Cobham's theorem itself is not new in Lean 4: Complexitylib
(github.com/SamuelSchlesinger/complexitylib-v1, `CobhamFP_eq_FP`, by Bolton Bailey) proves it
for multi-tape Turing machines. The version here is for the single-tape model below, which the
other results are stated in.

## Files

- `CobhamLean/Defs.lean`: every definition the 16 main statements use, directly or through
  other definitions (108 declarations, about 500 lines), and the one lemma used inside a
  definition body (`PNP.Machine.Schaefer.bitsVal_lt`). It imports only `Mathlib`; the library
  builds on it.
- `CobhamLean/Challenge.lean`: imports only `Mathlib`; a verbatim copy of the body of
  `CobhamLean/Defs.lean`, then the 16 main statements, each proved by `sorry`. Comparator
  compiles it alone, so it may not import any project file; since the Solution's definitions
  come from `CobhamLean.Defs`, both sides declare the same constants.
- `CobhamLean/Solution.lean`: the same statements, verbatim, proved from the library.
- `CobhamLean/Library.lean` and `CobhamLean/Library/Part01.lean` … `Part06.lean`: the whole
  development, generated (162 source files in dependency order, 106 of them vendored, plus an
  empty entry module), minus the definitions moved to `CobhamLean/Defs.lean`. `Library.lean`
  publicly imports the six parts and carries the bundle notes and the provenance table (source
  file → part and line range); each part publicly imports the previous one, the first imports
  `Mathlib` and `CobhamLean.Defs`. It was produced by a bundling
  script that is not part of this release, then split at source-file boundaries into parts of
  under 8,000 lines (the only code change of the split: the generated resets of Lean's
  `match`-auxiliary cache are dropped, since a module cannot reach that private extension); its
  comments were edited to remove references to files that are not shipped. It contains no `sorry`, no `axiom` and no `native_decide`.
- Every `.lean` file is a module of the Lean module system (`module`, `public import`,
  `@[expose] public section`).
- `comparator.json`: the configuration for Comparator (`challenge_module`, `solution_module`,
  the 16 theorem names, `permitted_axioms`).
- `scripts/check.py`: local checker. Compiles Challenge and Solution, checks that every
  `.lean` file has at most 10,000 lines and begins with `module`, that every Solution theorem
  has the Challenge's statement text, that the Challenge imports only Lean core and `Mathlib`
  and begins with the body of `CobhamLean/Defs.lean` verbatim, runs `#print axioms`, and runs
  `lake comparator` on the exports when `leanexport` is available.
- `formalization.yaml`: metadata.
- `licenses/`: licences of the vendored sources.

## Definitions to check

The statements use only these definitions, all in `CobhamLean/Defs.lean` and, verbatim, at
the top of `CobhamLean/Challenge.lean` (with the auxiliary definitions they are built from,
in the same files):

The vendored definitions come from a library whose README states that no human has reviewed
its mathematics; check them against the textbook
definitions rather than relying on that library.

- the machine model and polynomial time (namespace `Complexity`): `Machine`, `runInput`,
  `Tape.output`, `powerBound`, `PolyTime`, `PolynomialTimeMachine`, `Accepts`, `InP`, `InNP`,
  `PolyRed`, `NPHard`, `NPComplete`, `pairWords`, `SAT.SAT`, `SAT.ThreeSAT`;
- `PNP.Machine.PEqNP := InP = InNP`;
- Cobham's class (namespace `PNP.Machine.CobhamFP`): `Cobham`, `pairFst`, `pairSnd`, `smash`,
  `recNotation`; Cobham terms `WTerm`, `WTerm.eval`; `SafeRec.SafeTerm`, `SafeRec.evalW`;
  `universalSteps`, `optDecode`, `clockWord`, `univOut`, `CobhamDepth`; `Levin.levinT`,
  `Levin.satBit`, `indicator`;
- `PNP.Machine.Atom.OneInThreeSAT`, `PNP.Machine.Schaefer.atomΓ`, `PNP.Machine.BoolLP.PolN`.

## Provenance

The machine model, the definitions of P, NP and reductions, and the Cook–Levin construction are
vendored from RBarish-UTokyo/NPCompleteness-Lean4 (Apache 2.0); the circuit and natural-proofs
files used by one auxiliary module are vendored from zzyzek/NaturalProof-Lean (CC0). Each
vendored block keeps its provenance header. Everything else is by Attia Ahmed.

The library also contains modules that the main results import but that are not part of this
release's claims (worst-case one-way functions and a subset-sum XOR map, restatements of `¬ PEqNP` and
sufficient conditions for it, circuits and `P/poly` with the vendored natural-proofs barrier,
Schaefer templates and Boolean LP/affine relaxations, pulled in by imports). They are `sorry`-free and compiled, but the README, the paper and
`formalization.yaml` make no claim about them.

## Build and check

Lean `v4.35.0-rc4`, Mathlib `f0469b25`.

```sh
lake exe cache get
lake build
python3 scripts/check.py .
```

`#print axioms` for every theorem of `comparator.json` gives `propext`, `Classical.choice`,
`Quot.sound`.

Licence: Apache 2.0.
