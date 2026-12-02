/-
Copyright (c) 2026 Attia Ahmed.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import CobhamLean.Core
public import CobhamLean.Library.Part01
public import CobhamLean.Library.Part02

/-!
# Generated library: bundle of `CobhamLean.CobhamLeanRoot`, split into parts

163 source files (106 vendored), in dependency order. `sorry` occurs
only in: none.

The first parts form the core `CobhamLean.Core` (see there); the parts
`CobhamLean.Library.Part01` … build on it.

Provenance (source file -> part and line range):

| source file | part | lines |
|---|---|---|
| `CobhamLean/Vendor/Complexity/Machine.lean` | `CobhamLean/Core/Part01.lean` | 20–193 |
| `CobhamLean/Vendor/Complexity/StackMachine.lean` | `CobhamLean/Core/Part01.lean` | 195–370 |
| `CobhamLean/Vendor/Complexity/StackProgram.lean` | `CobhamLean/Core/Part01.lean` | 372–811 |
| `CobhamLean/Vendor/Complexity/StackCompiler.lean` | `CobhamLean/Core/Part01.lean` | 813–1344 |
| `CobhamLean/Vendor/Complexity/TapeEquiv.lean` | `CobhamLean/Core/Part01.lean` | 1346–1564 |
| `CobhamLean/Vendor/Complexity/StackPop.lean` | `CobhamLean/Core/Part01.lean` | 1566–1779 |
| `CobhamLean/Vendor/Complexity/StackEncoding.lean` | `CobhamLean/Core/Part01.lean` | 1781–1996 |
| `CobhamLean/Vendor/Complexity/StackSimulation.lean` | `CobhamLean/Core/Part01.lean` | 1998–2873 |
| `CobhamLean/Vendor/Complexity/StackWords.lean` | `CobhamLean/Core/Part01.lean` | 2875–3237 |
| `CobhamLean/Vendor/Complexity/TapeToStacks.lean` | `CobhamLean/Core/Part01.lean` | 3239–3815 |
| `CobhamLean/Vendor/Complexity/Classes.lean` | `CobhamLean/Core/Part01.lean` | 3817–3900 |
| `CobhamLean/Vendor/Complexity/Clock.lean` | `CobhamLean/Core/Part01.lean` | 3902–4035 |
| `CobhamLean/Vendor/Complexity/PolynomialBound.lean` | `CobhamLean/Core/Part01.lean` | 4037–4119 |
| `CobhamLean/Vendor/Complexity/StackInit.lean` | `CobhamLean/Core/Part01.lean` | 4121–4310 |
| `CobhamLean/Vendor/Complexity/StackCompile.lean` | `CobhamLean/Core/Part01.lean` | 4312–4446 |
| `CobhamLean/Vendor/Complexity/Composition.lean` | `CobhamLean/Core/Part01.lean` | 4448–4529 |
| `CobhamLean/Vendor/Complexity/SAT.lean` | `CobhamLean/Core/Part01.lean` | 4531–4826 |
| `CobhamLean/Vendor/Complexity/ThreeSAT.lean` | `CobhamLean/Core/Part01.lean` | 4828–5163 |
| `CobhamLean/Vendor/Complexity/SATBounds.lean` | `CobhamLean/Core/Part01.lean` | 5165–5345 |
| `CobhamLean/Vendor/Complexity/StackParse.lean` | `CobhamLean/Core/Part01.lean` | 5347–5597 |
| `CobhamLean/Vendor/Complexity/StackPair.lean` | `CobhamLean/Core/Part01.lean` | 5599–5893 |
| `CobhamLean/Vendor/Complexity/StackTableauEmitter.lean` | `CobhamLean/Core/Part01.lean` | 5895–6008 |
| `CobhamLean/Vendor/Complexity/Constraints.lean` | `CobhamLean/Core/Part01.lean` | 6010–6223 |
| `CobhamLean/Vendor/Complexity/CSPSAT.lean` | `CobhamLean/Core/Part01.lean` | 6225–6610 |
| `CobhamLean/Vendor/Complexity/LocalConstraint.lean` | `CobhamLean/Core/Part01.lean` | 6612–6753 |
| `CobhamLean/Vendor/Complexity/Tableau.lean` | `CobhamLean/Core/Part01.lean` | 6755–7001 |
| `CobhamLean/Vendor/Complexity/RawConstraint.lean` | `CobhamLean/Core/Part01.lean` | 7003–7086 |
| `CobhamLean/Vendor/Complexity/ConstraintEmitter.lean` | `CobhamLean/Core/Part01.lean` | 7088–7187 |
| `CobhamLean/Vendor/Complexity/EmitterTools.lean` | `CobhamLean/Core/Part01.lean` | 7189–7326 |
| `CobhamLean/Vendor/Complexity/OneHotEmitter.lean` | `CobhamLean/Core/Part02.lean` | 19–85 |
| `CobhamLean/Vendor/Complexity/Execution.lean` | `CobhamLean/Core/Part02.lean` | 87–275 |
| `CobhamLean/Vendor/Complexity/BoundedExecution.lean` | `CobhamLean/Core/Part02.lean` | 277–507 |
| `CobhamLean/Vendor/Complexity/FiniteRows.lean` | `CobhamLean/Core/Part02.lean` | 509–963 |
| `CobhamLean/Vendor/Complexity/WordShape.lean` | `CobhamLean/Core/Part02.lean` | 965–1078 |
| `CobhamLean/Vendor/Complexity/InitialWord.lean` | `CobhamLean/Core/Part02.lean` | 1080–1371 |
| `CobhamLean/Vendor/Complexity/CookLevin.lean` | `CobhamLean/Core/Part02.lean` | 1373–1612 |
| `CobhamLean/Vendor/Complexity/InitialEmitter.lean` | `CobhamLean/Core/Part02.lean` | 1614–1889 |
| `CobhamLean/Vendor/Complexity/MachineEmitter.lean` | `CobhamLean/Core/Part02.lean` | 1891–2184 |
| `CobhamLean/Vendor/Complexity/EmitterTableauTools.lean` | `CobhamLean/Core/Part02.lean` | 2186–2270 |
| `CobhamLean/Vendor/Complexity/TransitionEmitter.lean` | `CobhamLean/Core/Part02.lean` | 2272–2377 |
| `CobhamLean/Vendor/Complexity/FinalEmitter.lean` | `CobhamLean/Core/Part02.lean` | 2379–2421 |
| `CobhamLean/Vendor/Complexity/CookLevinEmitter.lean` | `CobhamLean/Core/Part02.lean` | 2423–2552 |
| `CobhamLean/Vendor/Complexity/StackTableauArithmetic.lean` | `CobhamLean/Core/Part02.lean` | 2554–2809 |
| `CobhamLean/Vendor/Complexity/StackTableauProgram.lean` | `CobhamLean/Core/Part02.lean` | 2811–3065 |
| `CobhamLean/Vendor/Complexity/StackTableauEmitterCompile.lean` | `CobhamLean/Core/Part02.lean` | 3067–3326 |
| `CobhamLean/Vendor/Complexity/StackTableauNumCorrect.lean` | `CobhamLean/Core/Part02.lean` | 3328–3535 |
| `CobhamLean/Vendor/Complexity/StackTableauBodySpec.lean` | `CobhamLean/Core/Part02.lean` | 3537–3693 |
| `CobhamLean/Vendor/Complexity/StackTableauLiteralCorrect.lean` | `CobhamLean/Core/Part02.lean` | 3695–3831 |
| `CobhamLean/Vendor/Complexity/StackTableauLoopCorrect.lean` | `CobhamLean/Core/Part02.lean` | 3833–4003 |
| `CobhamLean/Vendor/Complexity/StackTableauBranchCorrect.lean` | `CobhamLean/Core/Part02.lean` | 4005–4229 |
| `CobhamLean/Vendor/Complexity/StackTableauEmitterCorrect.lean` | `CobhamLean/Core/Part02.lean` | 4231–4334 |
| `CobhamLean/Vendor/Complexity/StackTableauNumBounds.lean` | `CobhamLean/Core/Part02.lean` | 4336–4723 |
| `CobhamLean/Vendor/Complexity/StackTableauLiteralBounds.lean` | `CobhamLean/Core/Part02.lean` | 4725–4926 |
| `CobhamLean/Vendor/Complexity/StackTableauFits.lean` | `CobhamLean/Core/Part02.lean` | 4928–5064 |
| `CobhamLean/Vendor/Complexity/StackTableauBodyBoundedSpec.lean` | `CobhamLean/Core/Part02.lean` | 5066–5138 |
| `CobhamLean/Vendor/Complexity/StackTableauLoopBounds.lean` | `CobhamLean/Core/Part02.lean` | 5140–5342 |
| `CobhamLean/Vendor/Complexity/StackTableauBranchBounds.lean` | `CobhamLean/Core/Part02.lean` | 5344–5594 |
| `CobhamLean/Vendor/Complexity/StackTableauBodyBounds.lean` | `CobhamLean/Core/Part02.lean` | 5596–5689 |
| `CobhamLean/Vendor/Complexity/StackTableauBounds.lean` | `CobhamLean/Core/Part02.lean` | 5691–5907 |
| `CobhamLean/Vendor/Complexity/StackTableauMachineBounds.lean` | `CobhamLean/Core/Part02.lean` | 5909–6053 |
| `CobhamLean/Vendor/Complexity/ChainThreeSAT.lean` | `CobhamLean/Core/Part02.lean` | 6055–6352 |
| `CobhamLean/Vendor/Complexity/StackThreeSAT.lean` | `CobhamLean/Core/Part02.lean` | 6354–7457 |
| `CobhamLean/Vendor/Complexity/StackThreeSATSemantics.lean` | `CobhamLean/Core/Part02.lean` | 7459–7805 |
| `CobhamLean/Vendor/Complexity/StackThreeSATReduction.lean` | `CobhamLean/Core/Part03.lean` | 19–58 |
| `CobhamLean/Vendor/Complexity/SATVerifier.lean` | `CobhamLean/Core/Part03.lean` | 60–207 |
| `CobhamLean/Vendor/Complexity/StackLiteral.lean` | `CobhamLean/Core/Part03.lean` | 209–671 |
| `CobhamLean/Vendor/Complexity/StackCNFVerifier.lean` | `CobhamLean/Core/Part03.lean` | 673–1277 |
| `CobhamLean/Vendor/Complexity/StackSATMachine.lean` | `CobhamLean/Core/Part03.lean` | 1279–1395 |
| `CobhamLean/Vendor/Complexity/StackThreeCNFVerifier.lean` | `CobhamLean/Core/Part03.lean` | 1397–1806 |
| `CobhamLean/Vendor/Complexity/StackThreeSATMachine.lean` | `CobhamLean/Core/Part03.lean` | 1808–1924 |
| `CobhamLean/Vendor/Complexity/Membership.lean` | `CobhamLean/Core/Part03.lean` | 1926–2017 |
| `CobhamLean/Vendor/Complexity/Reductions.lean` | `CobhamLean/Core/Part03.lean` | 2019–2077 |
| `CobhamLean/Vendor/Complexity/NPCompleteness.lean` | `CobhamLean/Core/Part03.lean` | 2079–2159 |
| `CobhamLean/Vendor/Complexity/Nondeterministic.lean` | `CobhamLean/Core/Part03.lean` | 2161–2218 |
| `CobhamLean/Vendor/Complexity/NTM/Basic.lean` | `CobhamLean/Core/Part03.lean` | 2220–2536 |
| `CobhamLean/Vendor/Complexity/NTM/Core.lean` | `CobhamLean/Core/Part03.lean` | 2538–2837 |
| `CobhamLean/Vendor/Complexity/NTM/Verifier.lean` | `CobhamLean/Core/Part03.lean` | 2839–3039 |
| `CobhamLean/Vendor/Complexity/NTM/Guess.lean` | `CobhamLean/Core/Part03.lean` | 3041–3178 |
| `CobhamLean/Vendor/Complexity/NTM/Checker.lean` | `CobhamLean/Core/Part03.lean` | 3180–3420 |
| `CobhamLean/Vendor/Complexity/NTM/ClockProgram.lean` | `CobhamLean/Core/Part03.lean` | 3422–3638 |
| `CobhamLean/Vendor/Complexity/NTM/CompileTape.lean` | `CobhamLean/Core/Part03.lean` | 3640–3855 |
| `CobhamLean/Vendor/Complexity/NTM/Guesser.lean` | `CobhamLean/Core/Part03.lean` | 3857–4216 |
| `CobhamLean/Vendor/Complexity/NondeterministicEquiv.lean` | `CobhamLean/Core/Part03.lean` | 4218–4256 |
| `CobhamLean/Machine/Bridge.lean` | `CobhamLean/Core/Part03.lean` | 4258–4562 |
| `CobhamLean/Machine/Pairing.lean` | `CobhamLean/Core/Part03.lean` | 4564–5127 |
| `CobhamLean/Machine/Arith.lean` | `CobhamLean/Core/Part03.lean` | 5129–5653 |
| `CobhamLean/Machine/Loops.lean` | `CobhamLean/Core/Part03.lean` | 5655–5941 |
| `CobhamLean/Machine/Cobham.lean` | `CobhamLean/Core/Part03.lean` | 5943–6202 |
| `CobhamLean/Machine/CobhamConverse.lean` | `CobhamLean/Core/Part03.lean` | 6204–6751 |
| `CobhamLean/Machine/XorF.lean` (core extract) | `CobhamLean/Core/Part03.lean` | 6753–6776 |
| `CobhamLean/Machine/PreLang.lean` (core extract) | `CobhamLean/Core/Part03.lean` | 6778–6810 |
| `CobhamLean/Machine/SSRedParse.lean` (core extract) | `CobhamLean/Core/Part03.lean` | 6812–6917 |
| `CobhamLean/Machine/SSRedBits.lean` (core extract) | `CobhamLean/Core/Part03.lean` | 6919–6931 |
| `CobhamLean/Machine/SSRedMachine.lean` (core extract) | `CobhamLean/Core/Part03.lean` | 6933–7129 |
| `CobhamLean/Machine/CobhamPNP.lean` (core extract) | `CobhamLean/Core/Part03.lean` | 7131–7153 |
| `CobhamLean/Vendor/Complexity/Restricted/Commands.lean` | `CobhamLean/Core/Part04.lean` | 19–521 |
| `CobhamLean/Vendor/Complexity/SATVariants.lean` | `CobhamLean/Core/Part04.lean` | 523–604 |
| `CobhamLean/Vendor/Complexity/Restricted/ExactCheck.lean` | `CobhamLean/Core/Part04.lean` | 606–1172 |
| `CobhamLean/Vendor/Complexity/Restricted/Embed.lean` | `CobhamLean/Core/Part04.lean` | 1174–1311 |
| `CobhamLean/Vendor/Complexity/Restricted/CheckedVerifier.lean` | `CobhamLean/Core/Part04.lean` | 1313–1518 |
| `CobhamLean/Vendor/Complexity/Restricted/ExactMembership.lean` | `CobhamLean/Core/Part04.lean` | 1520–1564 |
| `CobhamLean/Vendor/Complexity/Restricted/Chain.lean` | `CobhamLean/Core/Part04.lean` | 1566–1744 |
| `CobhamLean/Vendor/Complexity/Restricted/Copies.lean` | `CobhamLean/Core/Part04.lean` | 1746–2289 |
| `CobhamLean/Vendor/Complexity/Restricted/Annotate.lean` | `CobhamLean/Core/Part04.lean` | 2291–2891 |
| `CobhamLean/Vendor/Complexity/Restricted/Transform.lean` | `CobhamLean/Core/Part04.lean` | 2893–3223 |
| `CobhamLean/Vendor/Complexity/Restricted/Occurrence.lean` | `CobhamLean/Core/Part04.lean` | 3225–3351 |
| `CobhamLean/Vendor/Complexity/Restricted/ExactReduction.lean` | `CobhamLean/Core/Part04.lean` | 3353–3397 |
| `CobhamLean/Vendor/Complexity/Restricted/LeExtract.lean` | `CobhamLean/Core/Part04.lean` | 3399–4078 |
| `CobhamLean/Vendor/Complexity/Restricted/Counting.lean` | `CobhamLean/Core/Part04.lean` | 4080–4518 |
| `CobhamLean/Vendor/Complexity/Restricted/LeScan.lean` | `CobhamLean/Core/Part04.lean` | 4520–5013 |
| `CobhamLean/Vendor/Complexity/Restricted/LeMembership.lean` | `CobhamLean/Core/Part04.lean` | 5015–5230 |
| `CobhamLean/Vendor/Complexity/Restricted/LeReduction.lean` | `CobhamLean/Core/Part04.lean` | 5232–5297 |
| `CobhamLean/Vendor/Complexity/RestrictedSATComplete.lean` | `CobhamLean/Core/Part04.lean` | 5299–5355 |
| `CobhamLean/Machine/SizeCurve.lean` (core extract) | `CobhamLean/Core/Part04.lean` | 5357–5379 |
| `CobhamLean/Machine/Atom/Gadget.lean` | `CobhamLean/Core/Part04.lean` | 5381–5676 |
| `CobhamLean/Machine/Atom/Membership.lean` | `CobhamLean/Core/Part04.lean` | 5678–6097 |
| `CobhamLean/Machine/Atom/Hardness.lean` | `CobhamLean/Core/Part04.lean` | 6099–6231 |
| `CobhamLean/Machine/AtomOneInThree.lean` (core extract) | `CobhamLean/Core/Part04.lean` | 6233–6274 |
| `CobhamLean/Machine/OneWay.lean` | `CobhamLean/Library/Part01.lean` | 19–217 |
| `CobhamLean/Machine/SubsetSumXor.lean` | `CobhamLean/Library/Part01.lean` | 219–1103 |
| `CobhamLean/Machine/BinAdd.lean` | `CobhamLean/Library/Part01.lean` | 1105–1434 |
| `CobhamLean/Machine/XorF.lean` (rest) | `CobhamLean/Library/Part01.lean` | 1436–1886 |
| `CobhamLean/Machine/PreLang.lean` (rest) | `CobhamLean/Library/Part01.lean` | 1888–2257 |
| `CobhamLean/Machine/Witness.lean` | `CobhamLean/Library/Part01.lean` | 2259–2359 |
| `CobhamLean/Machine/SSRedSpec.lean` | `CobhamLean/Library/Part01.lean` | 2361–2755 |
| `CobhamLean/Machine/SSRedParse.lean` (rest) | `CobhamLean/Library/Part01.lean` | 2757–2800 |
| `CobhamLean/Machine/SSRedBits.lean` (rest) | `CobhamLean/Library/Part01.lean` | 2802–3023 |
| `CobhamLean/Machine/SSRedMachine.lean` (rest) | `CobhamLean/Library/Part01.lean` | 3025–3206 |
| `CobhamLean/Machine/SSRedOut.lean` | `CobhamLean/Library/Part01.lean` | 3208–3415 |
| `CobhamLean/Machine/SubsetSumXorFinal.lean` | `CobhamLean/Library/Part01.lean` | 3417–3485 |
| `CobhamLean/Machine/CobhamPNP.lean` (rest) | `CobhamLean/Library/Part01.lean` | 3487–3553 |
| `CobhamLean/Machine/CobhamLevin.lean` | `CobhamLean/Library/Part01.lean` | 3555–3785 |
| `CobhamLean/Machine/CobhamTerm.lean` | `CobhamLean/Library/Part01.lean` | 3787–4050 |
| `CobhamLean/Machine/CobhamTermClock.lean` | `CobhamLean/Library/Part01.lean` | 4052–4271 |
| `CobhamLean/Machine/CobhamTermStep.lean` | `CobhamLean/Library/Part01.lean` | 4273–4651 |
| `CobhamLean/Machine/SafeRec.lean` | `CobhamLean/Library/Part01.lean` | 4653–5090 |
| `CobhamLean/Machine/Universal/Code.lean` | `CobhamLean/Library/Part01.lean` | 5092–5533 |
| `CobhamLean/Machine/Universal/Stack.lean` | `CobhamLean/Library/Part01.lean` | 5535–6016 |
| `CobhamLean/Machine/Universal/Sim.lean` | `CobhamLean/Library/Part01.lean` | 6018–6312 |
| `CobhamLean/Machine/Universal/Bounds.lean` | `CobhamLean/Library/Part01.lean` | 6314–6535 |
| `CobhamLean/Machine/Universal.lean` | `CobhamLean/Library/Part01.lean` | 6537–6743 |
| `CobhamLean/Machine/CobhamFailure.lean` | `CobhamLean/Library/Part01.lean` | 6745–6956 |
| `CobhamLean/Machine/NormalForm.lean` | `CobhamLean/Library/Part01.lean` | 6958–7050 |
| `CobhamLean/Machine/CobhamLevinT1.lean` | `CobhamLean/Library/Part01.lean` | 7052–7320 |
| `CobhamLean/Machine/SatBit.lean` | `CobhamLean/Library/Part01.lean` | 7322–7339 |
| `CobhamLean/Machine/FailureChain.lean` | `CobhamLean/Library/Part01.lean` | 7341–7811 |
| `CobhamLean/Machine/FailureChainRestricted.lean` | `CobhamLean/Library/Part01.lean` | 7813–7890 |
| `CobhamLean/Machine/SizeCurve.lean` (rest) | `CobhamLean/Library/Part02.lean` | 19–217 |
| `CobhamLean/Machine/AtomOneInThree.lean` (rest) | `CobhamLean/Library/Part02.lean` | 219–292 |
| `CobhamLean/Machine/FailureNoGo.lean` | `CobhamLean/Library/Part02.lean` | 294–761 |
| `CobhamLean/Vendor/NaturalProofs/Defs.lean` | `CobhamLean/Library/Part02.lean` | 763–894 |
| `CobhamLean/Vendor/NaturalProofs/Circuits.lean` | `CobhamLean/Library/Part02.lean` | 896–1214 |
| `CobhamLean/Machine/Circuit/Form.lean` | `CobhamLean/Library/Part02.lean` | 1216–1392 |
| `CobhamLean/Machine/Circuit/Tableau.lean` | `CobhamLean/Library/Part02.lean` | 1394–1738 |
| `CobhamLean/Machine/Circuit/PPoly.lean` | `CobhamLean/Library/Part02.lean` | 1740–1910 |
| `CobhamLean/Vendor/NaturalProofs/Prob.lean` | `CobhamLean/Library/Part02.lean` | 1912–2113 |
| `CobhamLean/Vendor/NaturalProofs/GGM.lean` | `CobhamLean/Library/Part02.lean` | 2115–2473 |
| `CobhamLean/Vendor/NaturalProofs/Main.lean` | `CobhamLean/Library/Part02.lean` | 2475–2714 |
| `CobhamLean/Machine/Circuit/Barrier.lean` | `CobhamLean/Library/Part02.lean` | 2716–2820 |
| `CobhamLean/Machine/AssumePEqNP.lean` | `CobhamLean/Library/Part02.lean` | 2822–2960 |
| `CobhamLean/Machine/Schaefer/Template.lean` | `CobhamLean/Library/Part02.lean` | 2962–3244 |
| `CobhamLean/Machine/Schaefer/CSP.lean` | `CobhamLean/Library/Part02.lean` | 3246–3402 |
| `CobhamLean/Machine/Schaefer.lean` | `CobhamLean/Library/Part02.lean` | 3404–3558 |
| `CobhamLean/Machine/BoolLP/Relaxation.lean` | `CobhamLean/Library/Part02.lean` | 3560–3761 |
| `CobhamLean/Machine/BoolLP/Atom.lean` | `CobhamLean/Library/Part02.lean` | 3763–3939 |
| `CobhamLean/Machine/BoolLP.lean` | `CobhamLean/Library/Part02.lean` | 3941–4053 |
| `CobhamLean/Machine/BoolLP/Controls.lean` | `CobhamLean/Library/Part02.lean` | 4055–4347 |
| `CobhamLean/Machine/BoolLP/Extraction.lean` | `CobhamLean/Library/Part02.lean` | 4349–5055 |
| `CobhamLean/Machine/Minion/Basic.lean` | `CobhamLean/Library/Part02.lean` | 5057–5262 |
| `CobhamLean/Machine/Minion/AtomProj.lean` | `CobhamLean/Library/Part02.lean` | 5264–5395 |
| `CobhamLean/CobhamLeanRoot.lean` | `CobhamLean/Library/Part02.lean` | 5397–5400 |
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

The definitions that the main statements use (the definition closure of the statements of
`CobhamLean/Challenge.lean`: 108 declarations) and the lemma `PNP.Machine.Schaefer.bitsVal_lt`
used inside one of them are not in the parts: they were moved into the module
`CobhamLean.Defs`, which imports only Mathlib and which `CobhamLean.Core.Part01` imports, unchanged except for a
docstring added to `Complexity.StackPair.decodePair`, `set_option linter.dupNamespace false in`
before `Complexity.SAT.SAT`, and the proof of `bitsVal_lt` written with `induction` instead of
structural recursion, and the bound proof `by omega` in `decArg` written as the term
`Nat.lt_of_succ_lt_succ h` (both tactic-free forms avoid auxiliary constants whose names
contain the module name, which Comparator would see as different constants). The line ranges in the provenance table are those of the parts
after this move.

Palomar intake limits files to 10,000 lines, so the single generated file is split, at
source-file boundaries, into parts; each part publicly imports the previous one and wraps its code
in `@[expose] public section`. Apart from the matcher-cache resets (above) no code is changed.

Core split. The parts were afterwards re-cut into the core `CobhamLean.Core` (parts
`CobhamLean.Core.Part01` … `Part04`, the first importing `Mathlib` and `CobhamLean.Defs`) and
the rest (`CobhamLean.Library.Part01` and `Part02`, the first importing `CobhamLean.Core`), so
that the core depends on nothing outside it. No declaration was added, removed, renamed or
changed. The core holds all of `CobhamLean/Vendor/Complexity/` and the files `Bridge`,
`Pairing`, `Arith`, `Loops`, `Cobham`, `CobhamConverse`, `Atom/Gadget`, `Atom/Membership` and
`Atom/Hardness` of `CobhamLean/Machine/`, whole, and core extracts of eight further files: the
declarations that the core files use, and a few reusable ones next to them:

  * `Machine/XorF` (namespace `PNP.Machine.XorF`): `cite`, `cite_pos`, `cite_neg`, `polyTime_cite`;
  * `Machine/PreLang` (namespace `PNP.Machine.PreLang`): `polynomialBound_eval`, `polyTime_unaryPoly`;
  * `Machine/SSRedParse` (namespace `PNP.Machine.SSR`): `rdN`, `rdN_writeNat`, `rdLit`, `rdLit_encode`, `rdLits`, `rdLits_encode`, `length_rdLits`, `rdClause`, `rdClause_encode`, `rdClauses`, `rdClauses_encode`, `three_rdClauses`, `length_rdClauses`, `parse`, `parse_encode`, `three_parse`, `length_parse`, `valid_iff`, `length_writeNat`;
  * `Machine/SSRedBits` (namespace `PNP.Machine.SSR`): `ones`;
  * `Machine/SSRedMachine` (namespace `PNP.Machine.SSR`): `rdN_fst_le`, `rdN_snd_le`, `rdLit_snd_le`, `rdLit_var_le`, `rdLits_snd_le`, `rdLits_var_le`, `rdClause_snd_le`, `rdClause_fst_length`, `rdClause_var_le`, `length_writeValues_le`, `length_encodeClause_rdClause`, `writeNat_eq`, `nOnes`, `polyTime_nOnes`, `polyTime_nRest`, `litSign`, `polyTime_litSign`, `litVar`, `polyTime_litVar`, `polyTime_litRest`, `encodeLiteral_rdLit`, `litE`, `polyTime_litE`, `iterate_litE`, `clauseE`, `clauseE_eq`, `polyTime_clauseE`, `canonStep`, `iterate_canonStep`, `polyTime_canonLoop`, `polyTime_canon`, `inP_valid`, `ones_inj`;
  * `Machine/CobhamPNP` (namespace `PNP.Machine.CobhamFP`): `inP_iff_cobham`, `inP_iff_cobham'`;
  * `Machine/SizeCurve` (namespace `PNP.Machine.CobhamFP`): `bitIndex`, `oneInThree_table`, `oneInThree_bitIndex`;
  * `Machine/AtomOneInThree` (namespace `PNP.Machine.CobhamFP`): `oneInThreeSAT_np_complete` and the two non-vacuity examples.

A core extract copies the declarations verbatim, inside the namespace of its source file, with
the source file's `open` command minus the namespaces that the core does not contain
(`PNP.Machine.SSX`, `PNP.Machine.SSX.Xor`, `PNP.Machine.SSX.Reduction`, `PNP.Machine.SSX.F8`,
`PNP.Machine.BinAdd`, `PNP.Machine.OneWay`); the other declarations of the file stay in its
section outside the core, where a comment marks the moved ones. Both sides keep the old order of
the source files, so a core file sees only core files before it (a subset of what it saw before),
and a file outside the core now also sees the core files that came after it before (the
restricted-SAT files of `CobhamLean/Vendor/Complexity/`, the core extracts and `Atom/*`). A
declaration that reused an auxiliary constant (`match_n`, `_sparseCasesOn_n`) of another file in
the same part now builds its own; this changes auxiliary names only. The line ranges in the
provenance table are those of the parts after the re-cut; rows marked "core extract" and "rest"
are the two halves of a split file.
-/
