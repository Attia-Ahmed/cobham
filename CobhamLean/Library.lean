/-
Copyright (c) 2026 Attia Ahmed.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import CobhamLean.Library.Part01
public import CobhamLean.Library.Part02
public import CobhamLean.Library.Part03
public import CobhamLean.Library.Part04
public import CobhamLean.Library.Part05
public import CobhamLean.Library.Part06

/-!
# Generated library: bundle of `CobhamLean.CobhamLeanRoot`, split into parts

163 source files (106 vendored), in dependency order. `sorry` occurs
only in: none.

Provenance (source file -> part and line range):

| source file | part | lines |
|---|---|---|
| `CobhamLean/Vendor/Complexity/Machine.lean` | `CobhamLean/Library/Part01.lean` | 19–277 |
| `CobhamLean/Vendor/Complexity/StackMachine.lean` | `CobhamLean/Library/Part01.lean` | 278–454 |
| `CobhamLean/Vendor/Complexity/StackProgram.lean` | `CobhamLean/Library/Part01.lean` | 455–895 |
| `CobhamLean/Vendor/Complexity/StackCompiler.lean` | `CobhamLean/Library/Part01.lean` | 896–1428 |
| `CobhamLean/Vendor/Complexity/TapeEquiv.lean` | `CobhamLean/Library/Part01.lean` | 1429–1648 |
| `CobhamLean/Vendor/Complexity/StackPop.lean` | `CobhamLean/Library/Part01.lean` | 1649–1863 |
| `CobhamLean/Vendor/Complexity/StackEncoding.lean` | `CobhamLean/Library/Part01.lean` | 1864–2080 |
| `CobhamLean/Vendor/Complexity/StackSimulation.lean` | `CobhamLean/Library/Part01.lean` | 2081–2957 |
| `CobhamLean/Vendor/Complexity/StackWords.lean` | `CobhamLean/Library/Part01.lean` | 2958–3321 |
| `CobhamLean/Vendor/Complexity/TapeToStacks.lean` | `CobhamLean/Library/Part01.lean` | 3322–3899 |
| `CobhamLean/Vendor/Complexity/Classes.lean` | `CobhamLean/Library/Part01.lean` | 3900–4049 |
| `CobhamLean/Vendor/Complexity/Clock.lean` | `CobhamLean/Library/Part01.lean` | 4050–4184 |
| `CobhamLean/Vendor/Complexity/PolynomialBound.lean` | `CobhamLean/Library/Part01.lean` | 4185–4268 |
| `CobhamLean/Vendor/Complexity/StackInit.lean` | `CobhamLean/Library/Part01.lean` | 4269–4459 |
| `CobhamLean/Vendor/Complexity/StackCompile.lean` | `CobhamLean/Library/Part01.lean` | 4460–4595 |
| `CobhamLean/Vendor/Complexity/Composition.lean` | `CobhamLean/Library/Part01.lean` | 4596–4678 |
| `CobhamLean/Vendor/Complexity/SAT.lean` | `CobhamLean/Library/Part01.lean` | 4679–5090 |
| `CobhamLean/Vendor/Complexity/ThreeSAT.lean` | `CobhamLean/Library/Part01.lean` | 5091–5427 |
| `CobhamLean/Vendor/Complexity/SATBounds.lean` | `CobhamLean/Library/Part01.lean` | 5428–5609 |
| `CobhamLean/Vendor/Complexity/StackParse.lean` | `CobhamLean/Library/Part01.lean` | 5610–5861 |
| `CobhamLean/Vendor/Complexity/StackPair.lean` | `CobhamLean/Library/Part01.lean` | 5862–6162 |
| `CobhamLean/Vendor/Complexity/StackTableauEmitter.lean` | `CobhamLean/Library/Part01.lean` | 6163–6277 |
| `CobhamLean/Vendor/Complexity/Constraints.lean` | `CobhamLean/Library/Part01.lean` | 6278–6492 |
| `CobhamLean/Vendor/Complexity/CSPSAT.lean` | `CobhamLean/Library/Part01.lean` | 6493–6879 |
| `CobhamLean/Vendor/Complexity/LocalConstraint.lean` | `CobhamLean/Library/Part01.lean` | 6880–7022 |
| `CobhamLean/Vendor/Complexity/Tableau.lean` | `CobhamLean/Library/Part01.lean` | 7023–7270 |
| `CobhamLean/Vendor/Complexity/RawConstraint.lean` | `CobhamLean/Library/Part01.lean` | 7271–7355 |
| `CobhamLean/Vendor/Complexity/ConstraintEmitter.lean` | `CobhamLean/Library/Part01.lean` | 7356–7456 |
| `CobhamLean/Vendor/Complexity/EmitterTools.lean` | `CobhamLean/Library/Part01.lean` | 7457–7594 |
| `CobhamLean/Vendor/Complexity/OneHotEmitter.lean` | `CobhamLean/Library/Part02.lean` | 19–86 |
| `CobhamLean/Vendor/Complexity/Execution.lean` | `CobhamLean/Library/Part02.lean` | 87–276 |
| `CobhamLean/Vendor/Complexity/BoundedExecution.lean` | `CobhamLean/Library/Part02.lean` | 277–508 |
| `CobhamLean/Vendor/Complexity/FiniteRows.lean` | `CobhamLean/Library/Part02.lean` | 509–964 |
| `CobhamLean/Vendor/Complexity/WordShape.lean` | `CobhamLean/Library/Part02.lean` | 965–1079 |
| `CobhamLean/Vendor/Complexity/InitialWord.lean` | `CobhamLean/Library/Part02.lean` | 1080–1372 |
| `CobhamLean/Vendor/Complexity/CookLevin.lean` | `CobhamLean/Library/Part02.lean` | 1373–1613 |
| `CobhamLean/Vendor/Complexity/InitialEmitter.lean` | `CobhamLean/Library/Part02.lean` | 1614–1890 |
| `CobhamLean/Vendor/Complexity/MachineEmitter.lean` | `CobhamLean/Library/Part02.lean` | 1891–2185 |
| `CobhamLean/Vendor/Complexity/EmitterTableauTools.lean` | `CobhamLean/Library/Part02.lean` | 2186–2271 |
| `CobhamLean/Vendor/Complexity/TransitionEmitter.lean` | `CobhamLean/Library/Part02.lean` | 2272–2378 |
| `CobhamLean/Vendor/Complexity/FinalEmitter.lean` | `CobhamLean/Library/Part02.lean` | 2379–2422 |
| `CobhamLean/Vendor/Complexity/CookLevinEmitter.lean` | `CobhamLean/Library/Part02.lean` | 2423–2553 |
| `CobhamLean/Vendor/Complexity/StackTableauArithmetic.lean` | `CobhamLean/Library/Part02.lean` | 2554–2810 |
| `CobhamLean/Vendor/Complexity/StackTableauProgram.lean` | `CobhamLean/Library/Part02.lean` | 2811–3066 |
| `CobhamLean/Vendor/Complexity/StackTableauEmitterCompile.lean` | `CobhamLean/Library/Part02.lean` | 3067–3327 |
| `CobhamLean/Vendor/Complexity/StackTableauNumCorrect.lean` | `CobhamLean/Library/Part02.lean` | 3328–3536 |
| `CobhamLean/Vendor/Complexity/StackTableauBodySpec.lean` | `CobhamLean/Library/Part02.lean` | 3537–3694 |
| `CobhamLean/Vendor/Complexity/StackTableauLiteralCorrect.lean` | `CobhamLean/Library/Part02.lean` | 3695–3832 |
| `CobhamLean/Vendor/Complexity/StackTableauLoopCorrect.lean` | `CobhamLean/Library/Part02.lean` | 3833–4004 |
| `CobhamLean/Vendor/Complexity/StackTableauBranchCorrect.lean` | `CobhamLean/Library/Part02.lean` | 4005–4230 |
| `CobhamLean/Vendor/Complexity/StackTableauEmitterCorrect.lean` | `CobhamLean/Library/Part02.lean` | 4231–4335 |
| `CobhamLean/Vendor/Complexity/StackTableauNumBounds.lean` | `CobhamLean/Library/Part02.lean` | 4336–4724 |
| `CobhamLean/Vendor/Complexity/StackTableauLiteralBounds.lean` | `CobhamLean/Library/Part02.lean` | 4725–4927 |
| `CobhamLean/Vendor/Complexity/StackTableauFits.lean` | `CobhamLean/Library/Part02.lean` | 4928–5065 |
| `CobhamLean/Vendor/Complexity/StackTableauBodyBoundedSpec.lean` | `CobhamLean/Library/Part02.lean` | 5066–5139 |
| `CobhamLean/Vendor/Complexity/StackTableauLoopBounds.lean` | `CobhamLean/Library/Part02.lean` | 5140–5343 |
| `CobhamLean/Vendor/Complexity/StackTableauBranchBounds.lean` | `CobhamLean/Library/Part02.lean` | 5344–5595 |
| `CobhamLean/Vendor/Complexity/StackTableauBodyBounds.lean` | `CobhamLean/Library/Part02.lean` | 5596–5690 |
| `CobhamLean/Vendor/Complexity/StackTableauBounds.lean` | `CobhamLean/Library/Part02.lean` | 5691–5908 |
| `CobhamLean/Vendor/Complexity/StackTableauMachineBounds.lean` | `CobhamLean/Library/Part02.lean` | 5909–6054 |
| `CobhamLean/Vendor/Complexity/ChainThreeSAT.lean` | `CobhamLean/Library/Part02.lean` | 6055–6353 |
| `CobhamLean/Vendor/Complexity/StackThreeSAT.lean` | `CobhamLean/Library/Part02.lean` | 6354–7458 |
| `CobhamLean/Vendor/Complexity/StackThreeSATSemantics.lean` | `CobhamLean/Library/Part02.lean` | 7459–7805 |
| `CobhamLean/Vendor/Complexity/StackThreeSATReduction.lean` | `CobhamLean/Library/Part03.lean` | 19–59 |
| `CobhamLean/Vendor/Complexity/SATVerifier.lean` | `CobhamLean/Library/Part03.lean` | 60–218 |
| `CobhamLean/Vendor/Complexity/StackLiteral.lean` | `CobhamLean/Library/Part03.lean` | 219–682 |
| `CobhamLean/Vendor/Complexity/StackCNFVerifier.lean` | `CobhamLean/Library/Part03.lean` | 683–1288 |
| `CobhamLean/Vendor/Complexity/StackSATMachine.lean` | `CobhamLean/Library/Part03.lean` | 1289–1406 |
| `CobhamLean/Vendor/Complexity/StackThreeCNFVerifier.lean` | `CobhamLean/Library/Part03.lean` | 1407–1817 |
| `CobhamLean/Vendor/Complexity/StackThreeSATMachine.lean` | `CobhamLean/Library/Part03.lean` | 1818–1935 |
| `CobhamLean/Vendor/Complexity/Membership.lean` | `CobhamLean/Library/Part03.lean` | 1936–2028 |
| `CobhamLean/Vendor/Complexity/Reductions.lean` | `CobhamLean/Library/Part03.lean` | 2029–2088 |
| `CobhamLean/Vendor/Complexity/NPCompleteness.lean` | `CobhamLean/Library/Part03.lean` | 2089–2170 |
| `CobhamLean/Vendor/Complexity/Nondeterministic.lean` | `CobhamLean/Library/Part03.lean` | 2171–2229 |
| `CobhamLean/Vendor/Complexity/NTM/Basic.lean` | `CobhamLean/Library/Part03.lean` | 2230–2547 |
| `CobhamLean/Vendor/Complexity/NTM/Core.lean` | `CobhamLean/Library/Part03.lean` | 2548–2848 |
| `CobhamLean/Vendor/Complexity/NTM/Verifier.lean` | `CobhamLean/Library/Part03.lean` | 2849–3050 |
| `CobhamLean/Vendor/Complexity/NTM/Guess.lean` | `CobhamLean/Library/Part03.lean` | 3051–3189 |
| `CobhamLean/Vendor/Complexity/NTM/Checker.lean` | `CobhamLean/Library/Part03.lean` | 3190–3431 |
| `CobhamLean/Vendor/Complexity/NTM/ClockProgram.lean` | `CobhamLean/Library/Part03.lean` | 3432–3649 |
| `CobhamLean/Vendor/Complexity/NTM/CompileTape.lean` | `CobhamLean/Library/Part03.lean` | 3650–3866 |
| `CobhamLean/Vendor/Complexity/NTM/Guesser.lean` | `CobhamLean/Library/Part03.lean` | 3867–4227 |
| `CobhamLean/Vendor/Complexity/NondeterministicEquiv.lean` | `CobhamLean/Library/Part03.lean` | 4228–4267 |
| `CobhamLean/Machine/Bridge.lean` | `CobhamLean/Library/Part03.lean` | 4268–4576 |
| `CobhamLean/Machine/Pairing.lean` | `CobhamLean/Library/Part03.lean` | 4577–5153 |
| `CobhamLean/Machine/Arith.lean` | `CobhamLean/Library/Part03.lean` | 5154–5686 |
| `CobhamLean/Machine/Loops.lean` | `CobhamLean/Library/Part03.lean` | 5687–5974 |
| `CobhamLean/Machine/Cobham.lean` | `CobhamLean/Library/Part03.lean` | 5975–6263 |
| `CobhamLean/Machine/CobhamConverse.lean` | `CobhamLean/Library/Part03.lean` | 6264–6812 |
| `CobhamLean/Machine/OneWay.lean` | `CobhamLean/Library/Part03.lean` | 6813–7012 |
| `CobhamLean/Machine/SubsetSumXor.lean` | `CobhamLean/Library/Part03.lean` | 7013–7897 |
| `CobhamLean/Machine/BinAdd.lean` | `CobhamLean/Library/Part04.lean` | 19–349 |
| `CobhamLean/Machine/XorF.lean` | `CobhamLean/Library/Part04.lean` | 350–813 |
| `CobhamLean/Machine/PreLang.lean` | `CobhamLean/Library/Part04.lean` | 814–1205 |
| `CobhamLean/Machine/Witness.lean` | `CobhamLean/Library/Part04.lean` | 1206–1307 |
| `CobhamLean/Machine/SSRedSpec.lean` | `CobhamLean/Library/Part04.lean` | 1308–1703 |
| `CobhamLean/Machine/SSRedParse.lean` | `CobhamLean/Library/Part04.lean` | 1704–1842 |
| `CobhamLean/Machine/SSRedBits.lean` | `CobhamLean/Library/Part04.lean` | 1843–2066 |
| `CobhamLean/Machine/SSRedMachine.lean` | `CobhamLean/Library/Part04.lean` | 2067–2434 |
| `CobhamLean/Machine/SSRedOut.lean` | `CobhamLean/Library/Part04.lean` | 2435–2643 |
| `CobhamLean/Machine/SubsetSumXorFinal.lean` | `CobhamLean/Library/Part04.lean` | 2644–2713 |
| `CobhamLean/Machine/CobhamPNP.lean` | `CobhamLean/Library/Part04.lean` | 2714–2792 |
| `CobhamLean/Machine/CobhamLevin.lean` | `CobhamLean/Library/Part04.lean` | 2793–3032 |
| `CobhamLean/Machine/CobhamTerm.lean` | `CobhamLean/Library/Part04.lean` | 3033–3365 |
| `CobhamLean/Machine/CobhamTermClock.lean` | `CobhamLean/Library/Part04.lean` | 3366–3586 |
| `CobhamLean/Machine/CobhamTermStep.lean` | `CobhamLean/Library/Part04.lean` | 3587–4007 |
| `CobhamLean/Machine/SafeRec.lean` | `CobhamLean/Library/Part04.lean` | 4008–4489 |
| `CobhamLean/Machine/Universal/Code.lean` | `CobhamLean/Library/Part04.lean` | 4490–4932 |
| `CobhamLean/Machine/Universal/Stack.lean` | `CobhamLean/Library/Part04.lean` | 4933–5415 |
| `CobhamLean/Machine/Universal/Sim.lean` | `CobhamLean/Library/Part04.lean` | 5416–5711 |
| `CobhamLean/Machine/Universal/Bounds.lean` | `CobhamLean/Library/Part04.lean` | 5712–5934 |
| `CobhamLean/Machine/Universal.lean` | `CobhamLean/Library/Part04.lean` | 5935–6152 |
| `CobhamLean/Machine/CobhamFailure.lean` | `CobhamLean/Library/Part04.lean` | 6153–6382 |
| `CobhamLean/Machine/NormalForm.lean` | `CobhamLean/Library/Part04.lean` | 6383–6485 |
| `CobhamLean/Machine/CobhamLevinT1.lean` | `CobhamLean/Library/Part04.lean` | 6486–6767 |
| `CobhamLean/Machine/SatBit.lean` | `CobhamLean/Library/Part04.lean` | 6768–6786 |
| `CobhamLean/Machine/FailureChain.lean` | `CobhamLean/Library/Part04.lean` | 6787–7262 |
| `CobhamLean/Vendor/Complexity/Restricted/Commands.lean` | `CobhamLean/Library/Part04.lean` | 7263–7765 |
| `CobhamLean/Vendor/Complexity/SATVariants.lean` | `CobhamLean/Library/Part05.lean` | 19–101 |
| `CobhamLean/Vendor/Complexity/Restricted/ExactCheck.lean` | `CobhamLean/Library/Part05.lean` | 102–669 |
| `CobhamLean/Vendor/Complexity/Restricted/Embed.lean` | `CobhamLean/Library/Part05.lean` | 670–808 |
| `CobhamLean/Vendor/Complexity/Restricted/CheckedVerifier.lean` | `CobhamLean/Library/Part05.lean` | 809–1015 |
| `CobhamLean/Vendor/Complexity/Restricted/ExactMembership.lean` | `CobhamLean/Library/Part05.lean` | 1016–1061 |
| `CobhamLean/Vendor/Complexity/Restricted/Chain.lean` | `CobhamLean/Library/Part05.lean` | 1062–1241 |
| `CobhamLean/Vendor/Complexity/Restricted/Copies.lean` | `CobhamLean/Library/Part05.lean` | 1242–1786 |
| `CobhamLean/Vendor/Complexity/Restricted/Annotate.lean` | `CobhamLean/Library/Part05.lean` | 1787–2388 |
| `CobhamLean/Vendor/Complexity/Restricted/Transform.lean` | `CobhamLean/Library/Part05.lean` | 2389–2720 |
| `CobhamLean/Vendor/Complexity/Restricted/Occurrence.lean` | `CobhamLean/Library/Part05.lean` | 2721–2848 |
| `CobhamLean/Vendor/Complexity/Restricted/ExactReduction.lean` | `CobhamLean/Library/Part05.lean` | 2849–2894 |
| `CobhamLean/Vendor/Complexity/Restricted/LeExtract.lean` | `CobhamLean/Library/Part05.lean` | 2895–3575 |
| `CobhamLean/Vendor/Complexity/Restricted/Counting.lean` | `CobhamLean/Library/Part05.lean` | 3576–4015 |
| `CobhamLean/Vendor/Complexity/Restricted/LeScan.lean` | `CobhamLean/Library/Part05.lean` | 4016–4510 |
| `CobhamLean/Vendor/Complexity/Restricted/LeMembership.lean` | `CobhamLean/Library/Part05.lean` | 4511–4727 |
| `CobhamLean/Vendor/Complexity/Restricted/LeReduction.lean` | `CobhamLean/Library/Part05.lean` | 4728–4794 |
| `CobhamLean/Vendor/Complexity/RestrictedSATComplete.lean` | `CobhamLean/Library/Part05.lean` | 4795–4852 |
| `CobhamLean/Machine/FailureChainRestricted.lean` | `CobhamLean/Library/Part05.lean` | 4853–4931 |
| `CobhamLean/Machine/SizeCurve.lean` | `CobhamLean/Library/Part05.lean` | 4932–5154 |
| `CobhamLean/Machine/Atom/Gadget.lean` | `CobhamLean/Library/Part05.lean` | 5155–5468 |
| `CobhamLean/Machine/Atom/Membership.lean` | `CobhamLean/Library/Part05.lean` | 5469–5889 |
| `CobhamLean/Machine/Atom/Hardness.lean` | `CobhamLean/Library/Part05.lean` | 5890–6023 |
| `CobhamLean/Machine/AtomOneInThree.lean` | `CobhamLean/Library/Part05.lean` | 6024–6124 |
| `CobhamLean/Machine/FailureNoGo.lean` | `CobhamLean/Library/Part05.lean` | 6125–6593 |
| `CobhamLean/Vendor/NaturalProofs/Defs.lean` | `CobhamLean/Library/Part05.lean` | 6594–6726 |
| `CobhamLean/Vendor/NaturalProofs/Circuits.lean` | `CobhamLean/Library/Part05.lean` | 6727–7046 |
| `CobhamLean/Machine/Circuit/Form.lean` | `CobhamLean/Library/Part05.lean` | 7047–7224 |
| `CobhamLean/Machine/Circuit/Tableau.lean` | `CobhamLean/Library/Part05.lean` | 7225–7569 |
| `CobhamLean/Machine/Circuit/PPoly.lean` | `CobhamLean/Library/Part06.lean` | 19–190 |
| `CobhamLean/Vendor/NaturalProofs/Prob.lean` | `CobhamLean/Library/Part06.lean` | 191–393 |
| `CobhamLean/Vendor/NaturalProofs/GGM.lean` | `CobhamLean/Library/Part06.lean` | 394–753 |
| `CobhamLean/Vendor/NaturalProofs/Main.lean` | `CobhamLean/Library/Part06.lean` | 754–994 |
| `CobhamLean/Machine/Circuit/Barrier.lean` | `CobhamLean/Library/Part06.lean` | 995–1100 |
| `CobhamLean/Machine/AssumePEqNP.lean` | `CobhamLean/Library/Part06.lean` | 1101–1240 |
| `CobhamLean/Machine/Schaefer/Template.lean` | `CobhamLean/Library/Part06.lean` | 1241–1559 |
| `CobhamLean/Machine/Schaefer/CSP.lean` | `CobhamLean/Library/Part06.lean` | 1560–1717 |
| `CobhamLean/Machine/Schaefer.lean` | `CobhamLean/Library/Part06.lean` | 1718–1873 |
| `CobhamLean/Machine/BoolLP/Relaxation.lean` | `CobhamLean/Library/Part06.lean` | 1874–2076 |
| `CobhamLean/Machine/BoolLP/Atom.lean` | `CobhamLean/Library/Part06.lean` | 2077–2254 |
| `CobhamLean/Machine/BoolLP.lean` | `CobhamLean/Library/Part06.lean` | 2255–2368 |
| `CobhamLean/Machine/BoolLP/Controls.lean` | `CobhamLean/Library/Part06.lean` | 2369–2662 |
| `CobhamLean/Machine/BoolLP/Extraction.lean` | `CobhamLean/Library/Part06.lean` | 2663–3384 |
| `CobhamLean/Machine/Minion/Basic.lean` | `CobhamLean/Library/Part06.lean` | 3385–3591 |
| `CobhamLean/Machine/Minion/AtomProj.lean` | `CobhamLean/Library/Part06.lean` | 3592–3724 |
| `CobhamLean/CobhamLeanRoot.lean` | `CobhamLean/Library/Part06.lean` | 3725–3728 |
-/

/-!
## Bundle notes

The library was generated by a bundling script (not part of this release) from the module
`CobhamLean.CobhamLeanRoot` and its imports in the author's multi-file development. Its
comments were afterwards edited to remove references to files outside this release; no code
was changed.

Licences of the bundled sources:

* Files under `CobhamLean/Machine/` (and any other project file): Copyright (c) 2026
  Attia Ahmed, released under the Apache License 2.0.
* Files under `CobhamLean/Vendor/Complexity/`: copied from RBarish-UTokyo/
  NPCompleteness-Lean4 (commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925; Palomar entry
  PALOMAR-2026-10-02-000013), Copyright the authors of RBarish-UTokyo/NPCompleteness-
  Lean4, licensed under the Apache License, Version 2.0 (copy in
  `licenses/LICENSE-NPCompleteness-Lean4`). Changes: import paths renamed; in this bundle the
  `module`/`import` lines are removed and the body is wrapped in a `section`.
* Files under `CobhamLean/Vendor/NaturalProofs/`: copied from
  zzyzek/NaturalProof-Lean (commit 8c1df29730a2f34d3513b693a5bac5d33abe1520),
  dedicated to the public domain under CC0 1.0 Universal (copy in
  `licenses/LICENSE-NaturalProof-Lean-CC0`).

Every vendored file keeps its provenance header, reproduced before its section in the parts.
Mathlib compatibility: every source file
whose own imports do not reach Mathlib was written against core Lean. Its section starts with
the simp erasures `attribute [-simp] Order.lt_add_one_iff`; `attribute [-simp] List.ofFn_const` (undone at the
section's end), and in its proofs `rw [..]; omega` / `simp [..]; omega` are written with
`<;>` (same proof under core) and Mathlib-ambiguous names are qualified. Only proofs
change. Rewrites per file: `CobhamLean.Vendor.Complexity.StackPair` (2), `CobhamLean.Vendor.Complexity.InitialEmitter` (1), `CobhamLean.Vendor.Complexity.StackTableauEmitterCompile` (1), `CobhamLean.Vendor.Complexity.StackTableauNumCorrect` (9), `CobhamLean.Vendor.Complexity.StackTableauBodySpec` (7), `CobhamLean.Vendor.Complexity.StackTableauLiteralCorrect` (9), `CobhamLean.Vendor.Complexity.StackTableauLoopCorrect` (7), `CobhamLean.Vendor.Complexity.StackTableauBranchCorrect` (6), `CobhamLean.Vendor.Complexity.StackTableauEmitterCorrect` (1), `CobhamLean.Vendor.Complexity.StackTableauNumBounds` (9), `CobhamLean.Vendor.Complexity.StackTableauLiteralBounds` (13), `CobhamLean.Vendor.Complexity.StackTableauLoopBounds` (10), `CobhamLean.Vendor.Complexity.StackTableauBranchBounds` (9), `CobhamLean.Vendor.Complexity.StackTableauMachineBounds` (1), `CobhamLean.Vendor.Complexity.ChainThreeSAT` (1), `CobhamLean.Vendor.Complexity.StackThreeSAT` (4), `CobhamLean.Vendor.Complexity.StackThreeSATSemantics` (17), `CobhamLean.Vendor.Complexity.NTM.Basic` (1), `CobhamLean.Vendor.Complexity.NTM.Verifier` (2), `CobhamLean.Vendor.Complexity.NTM.Guess` (1), `CobhamLean.Vendor.Complexity.NTM.Checker` (4), `CobhamLean.Vendor.Complexity.NTM.ClockProgram` (1), `CobhamLean.Vendor.Complexity.NTM.Guesser` (5), `CobhamLean.Machine.Pairing` (5), `CobhamLean.Vendor.Complexity.Restricted.Commands` (1), `CobhamLean.Vendor.Complexity.Restricted.ExactCheck` (2), `CobhamLean.Vendor.Complexity.Restricted.CheckedVerifier` (4), `CobhamLean.Vendor.Complexity.Restricted.ExactMembership` (1), `CobhamLean.Vendor.Complexity.Restricted.Copies` (3), `CobhamLean.Vendor.Complexity.Restricted.Annotate` (1), `CobhamLean.Vendor.Complexity.Restricted.LeExtract` (7), `CobhamLean.Vendor.Complexity.Restricted.Counting` (2), `CobhamLean.Vendor.Complexity.Restricted.LeScan` (3), `CobhamLean.Vendor.Complexity.Restricted.LeMembership` (1).
Import scope: in one file every module sees all earlier ones, also those it does not
import in the library. Where that changes a proof, the bundle qualifies a name (QUALIFY)
or erases a simp lemma at the start of the module's section (SCOPE_PREAMBLE): `CobhamLean.Machine.ProofComplexity.DPLL`: `attribute [-simp] Complexity.StackTableauEmitter.encode_length_eq_formulaWeight`.
Matcher cache: the single generated file emptied Lean's `match`-auxiliary cache at the start
of each file's section (`run_cmd` on the private `matcherExt`), so that no definition reused a
matcher (`*.match_n`) of another file. A module cannot reach that private extension, so the
split parts drop these resets (the only code change of the split); within one part a
definition may reuse an earlier file's matcher, which changes auxiliary names only.
Keyword escapes: `import Mathlib` makes `stacks`, `variables` a keyword; standalone
occurrences in code are written `«...»` (the same identifier). Files affected: `CobhamLean.Vendor.Complexity.StackMachine` (20), `CobhamLean.Vendor.Complexity.StackProgram` (7), `CobhamLean.Vendor.Complexity.StackEncoding` (75), `CobhamLean.Vendor.Complexity.StackSimulation` (29), `CobhamLean.Vendor.Complexity.StackInit` (107), `CobhamLean.Vendor.Complexity.Constraints` (45), `CobhamLean.Vendor.Complexity.CSPSAT` (27), `CobhamLean.Vendor.Complexity.EmitterTools` (15), `CobhamLean.Vendor.Complexity.NTM.CompileTape` (2), `CobhamLean.Vendor.Complexity.NTM.Guesser` (2).

Palomar intake limits files to 10,000 lines, so the single generated file is split, at
source-file boundaries, into the parts `CobhamLean.Library.Part01`, …; each part
publicly imports the previous one and wraps its code in `@[expose] public section`. Apart
from the matcher-cache resets (above) no code is changed.
-/
