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
- `CobhamLean/Library.lean`, `CobhamLean/Core/Part01.lean` … `Part04.lean` and
  `CobhamLean/Library/Part01.lean`, `Part02.lean`: the whole development, generated (162 source
  files in dependency order, 106 of them vendored, plus an empty entry module), minus the
  definitions moved to `CobhamLean/Defs.lean`. The first four parts are the core,
  `CobhamLean.Core` (see [The core](#the-core)); the first of them imports `Mathlib` and
  `CobhamLean.Defs`, the two `Library` parts import the core, and each part publicly imports the
  previous one. `CobhamLean/Core.lean` publicly imports the four core parts and lists the core's
  contents and provenance; `Library.lean` publicly imports the core and the two other parts and
  carries the bundle notes and the provenance table of the whole library (source file → part and
  line range). The library was produced by a bundling script that is not part of this release,
  then split at source-file boundaries into parts of under 8,000 lines (the only code change of
  the split: the generated resets of Lean's `match`-auxiliary cache are dropped, since a module
  cannot reach that private extension), and later re-cut into the core and the rest without
  changing, adding, removing or renaming any declaration; its comments were edited to remove
  references to files that are not shipped. It contains no `sorry`, no `axiom` and no
  `native_decide`.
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
- `licenses/`: licences of the vendored sources; `NOTICE`: attribution notices for them.

## The core

`CobhamLean.Core` is the part of the library that another project needs for the machine model,
Cobham's theorem and the NP-completeness results, and nothing else. A project that requires this
package and imports `CobhamLean.Core` (instead of `CobhamLean.Library` or a part of it) builds
only the core; `lake build CobhamLean.Core` does the same here. It contains:

- the machine model and the complexity definitions (namespace `Complexity`): `Machine`,
  `PolyTime`, `InP`, `InNP`, `PolyRed`, `NPHard`, `NPComplete`, the SAT and 3-SAT languages,
  and all the vendored results on them, among them the Cook–Levin theorem
  `Complexity.sat_np_complete`, `Complexity.threeSAT_np_complete`,
  `Complexity.exactThreeSAT_np_complete`, `Complexity.leOneLeTwoSAT_np_complete` and
  `Complexity.inNP_iff_nondeterministicPolyTime`;
- Cobham's class and Cobham's theorem, `PNP.Machine.CobhamFP.cobham_iff_polyTime` and
  `PNP.Machine.CobhamFP.inP_iff_cobham` (restated as `CobhamLean.cobham_iff_polyTime` and
  `CobhamLean.inP_iff_cobham` in `CobhamLean/Solution.lean`);
- the reusable combinators: closure properties of `PolyTime` and `InP` under composition,
  pairing, conditionals, bounded iteration and loops (namespaces `PNP.Machine`,
  `PNP.Machine.Pairing`, `PNP.Machine.Arith`, `PNP.Machine.Loops`, `PNP.Machine.CobhamFP`),
  `PNP.Machine.XorF.polyTime_cite`, `PNP.Machine.PreLang.polyTime_unaryPoly`, and a total parser
  of 3-CNF codes with a polynomial-time syntax check (`PNP.Machine.SSR.parse`,
  `PNP.Machine.SSR.inP_valid`);
- positive 1-in-3-SAT: `PNP.Machine.Atom.polyRed_oneInThreeSAT`,
  `PNP.Machine.Atom.threeSAT_polyRed_oneInThreeSAT` and
  `PNP.Machine.CobhamFP.oneInThreeSAT_np_complete`.

It contains nothing of the files on worst-case one-way functions and the subset-sum XOR map, the
Cobham terms, the universal interpreter, Levin search, safe recursion, the failure chain,
circuits and natural proofs, Schaefer templates, Boolean LP relaxations or minions. Eight
source files outside it contribute a few declarations, verbatim and under their old names,
because a core theorem uses them or they are reusable combinators next to such a declaration:
`cite` and `polyTime_cite` (`XorF`), `polynomialBound_eval` and `polyTime_unaryPoly`
(`PreLang`), the 3-CNF parser that `oneInThreeSAT_inNP` uses (`SSRedParse`, `SSRedBits`,
`SSRedMachine`, namespace `PNP.Machine.SSR`), `inP_iff_cobham` (`CobhamPNP`), `bitIndex` and
`oneInThree_bitIndex` (`SizeCurve`), and `oneInThreeSAT_np_complete` (`AtomOneInThree`).
`CobhamLean/Core.lean` lists them all.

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

Two Lean developments are vendored (copied into the library). Each vendored block keeps its
provenance header, which names its source file and the changes; `NOTICE` records both.

- **RBarish-UTokyo/NPCompleteness-Lean4**
  (https://github.com/RBarish-UTokyo/NPCompleteness-Lean4, commit
  `3e603e795b44fedcf7d6dd65b7d1e30547ead925`, Palomar entry PALOMAR-2026-10-02-000013), Apache
  License 2.0 (copy in `licenses/LICENSE-NPCompleteness-Lean4`). Taken: 101 files of its
  `Complexity` library, which provide the single-tape machine model and its stack-program
  compiler, polynomial time, P, NP, polynomial-time reductions, NP-hardness and NP-completeness,
  the SAT and 3-SAT codes, the Cook–Levin construction (`Complexity.sat_np_complete`,
  `Complexity.threeSAT_np_complete`), exactly-3-SAT and (≤1,≤2)-SAT
  (`Complexity.exactThreeSAT_np_complete`, `Complexity.leOneLeTwoSAT_np_complete`) and NP as
  nondeterministic polynomial time (`Complexity.inNP_iff_nondeterministicPolyTime`). Where: all
  101 files are in the core (`CobhamLean/Vendor/Complexity/…` rows of the provenance table, in
  `CobhamLean/Core/Part01.lean` … `Part04.lean`); none is outside it. The definitions among
  them that the main statements use are in `CobhamLean/Defs.lean` and, verbatim, in
  `CobhamLean/Challenge.lean`. Changes: import paths renamed; in the bundle the `module` and
  `import` lines dropped and each file's body wrapped in a `section`; the Mathlib-compatibility
  edits of proofs and the keyword escapes listed per file in the bundle notes of
  `CobhamLean/Library.lean`; in `Defs.lean` one docstring and one linter option added.
- **zzyzek/NaturalProof-Lean** (https://github.com/zzyzek/NaturalProof-Lean, commit
  `8c1df29730a2f34d3513b693a5bac5d33abe1520`), dedicated to the public domain under CC0 1.0
  Universal (copy in `licenses/LICENSE-NaturalProof-Lean-CC0`). Taken: 5 files of its
  `NaturalProofs` library (`Defs`, `Circuits`, `Prob`, `GGM`, `Main`): Boolean circuits,
  natural properties and pseudorandom generators, and the natural-proofs barrier of Razborov and
  Rudich. Where: outside the core, in `CobhamLean/Library/Part02.lean`
  (`CobhamLean/Vendor/NaturalProofs/…` rows), used by the circuit modules
  `CobhamLean/Machine/Circuit/…` and by `CobhamLean/Machine/AssumePEqNP.lean`; no main statement
  and nothing in the core uses them. Changes: import paths renamed.

Everything else is by Attia Ahmed.

The library also contains modules that the main results import but that are not part of this
release's claims (worst-case one-way functions and a subset-sum XOR map, restatements of `¬ PEqNP` and
sufficient conditions for it, circuits and `P/poly` with the vendored natural-proofs barrier,
Schaefer templates and Boolean LP/affine relaxations, pulled in by imports). They are `sorry`-free and compiled, but the README, the paper and
`formalization.yaml` make no claim about them.

## Build and check

Lean `v4.35.0-rc4`, Mathlib `f0469b25`.

```sh
lake exe cache get
lake build                    # everything; `lake build CobhamLean.Core` builds the core only
python3 scripts/check.py .
```

`#print axioms` for every theorem of `comparator.json` gives `propext`, `Classical.choice`,
`Quot.sound`.

Licence: Apache 2.0.
