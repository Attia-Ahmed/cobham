/-
Copyright (c) 2026 Attia Ahmed.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import CobhamLean.Core.Part01
public import CobhamLean.Core.Part02
public import CobhamLean.Core.Part03
public import CobhamLean.Core.Part04

/-!
# The core of the generated library

The part of the generated library that the machine model, Cobham's theorem and the
NP-completeness results need, and nothing else. Its first part imports `Mathlib` and
`CobhamLean.Defs` only; the rest of the library (`CobhamLean.Library`) builds on it.

* The machine model, polynomial time, P, NP, polynomial-time reductions, NP-hardness and
  NP-completeness (namespace `Complexity`, all files vendored from
  RBarish-UTokyo/NPCompleteness-Lean4): the Cook–Levin theorem `Complexity.sat_np_complete`,
  `Complexity.threeSAT_np_complete`, `Complexity.exactThreeSAT_np_complete`,
  `Complexity.leOneLeTwoSAT_np_complete`, and NP as nondeterministic polynomial time
  (`Complexity.inNP_iff_nondeterministicPolyTime`).
* Cobham's class and Cobham's theorem: `PNP.Machine.CobhamFP.cobham_iff_polyTime`,
  `PNP.Machine.CobhamFP.inP_iff_cobham`.
* Reusable combinators: closure properties of `PolyTime` and `InP` (namespaces `PNP.Machine`,
  `PNP.Machine.Pairing`, `PNP.Machine.Arith`, `PNP.Machine.Loops`, `PNP.Machine.CobhamFP`),
  `PNP.Machine.XorF.polyTime_cite`, `PNP.Machine.PreLang.polyTime_unaryPoly`, and the total
  parser of 3-CNF codes with its polynomial-time syntax check (`PNP.Machine.SSR.parse`,
  `PNP.Machine.SSR.parse_encode`, `PNP.Machine.SSR.inP_valid`).
* Positive 1-in-3-SAT: `PNP.Machine.Atom.inNP_and_comp`, `PNP.Machine.Atom.oneInThreeSAT_inNP`,
  `PNP.Machine.Atom.polyRed_oneInThreeSAT`, `PNP.Machine.Atom.threeSAT_polyRed_oneInThreeSAT`,
  `PNP.Machine.CobhamFP.oneInThreeSAT_np_complete`.

The core contains no declaration of the files on worst-case one-way functions and the subset-sum
XOR map (`OneWay`, `SubsetSumXor`, `SubsetSumXorFinal`, `BinAdd`, `Witness`, `SSRedSpec`,
`SSRedOut`, and all of `XorF` and `PreLang` but the declarations listed below), of the Cobham
terms, the universal interpreter, Levin search, safe recursion and the failure chain, of the
circuit and natural-proofs files, or of the Schaefer, Boolean-LP and minion files.

110 source files are in the core whole. Of eight further source files the core holds
only the declarations below (core extracts, verbatim); the rest of each of these files is in
`CobhamLean.Library`:

  * `Machine/XorF` (namespace `PNP.Machine.XorF`): `cite`, `cite_pos`, `cite_neg`, `polyTime_cite`;
  * `Machine/PreLang` (namespace `PNP.Machine.PreLang`): `polynomialBound_eval`, `polyTime_unaryPoly`;
  * `Machine/SSRedParse` (namespace `PNP.Machine.SSR`): `rdN`, `rdN_writeNat`, `rdLit`, `rdLit_encode`, `rdLits`, `rdLits_encode`, `length_rdLits`, `rdClause`, `rdClause_encode`, `rdClauses`, `rdClauses_encode`, `three_rdClauses`, `length_rdClauses`, `parse`, `parse_encode`, `three_parse`, `length_parse`, `valid_iff`, `length_writeNat`;
  * `Machine/SSRedBits` (namespace `PNP.Machine.SSR`): `ones`;
  * `Machine/SSRedMachine` (namespace `PNP.Machine.SSR`): `rdN_fst_le`, `rdN_snd_le`, `rdLit_snd_le`, `rdLit_var_le`, `rdLits_snd_le`, `rdLits_var_le`, `rdClause_snd_le`, `rdClause_fst_length`, `rdClause_var_le`, `length_writeValues_le`, `length_encodeClause_rdClause`, `writeNat_eq`, `nOnes`, `polyTime_nOnes`, `polyTime_nRest`, `litSign`, `polyTime_litSign`, `litVar`, `polyTime_litVar`, `polyTime_litRest`, `encodeLiteral_rdLit`, `litE`, `polyTime_litE`, `iterate_litE`, `clauseE`, `clauseE_eq`, `polyTime_clauseE`, `canonStep`, `iterate_canonStep`, `polyTime_canonLoop`, `polyTime_canon`, `inP_valid`, `ones_inj`;
  * `Machine/CobhamPNP` (namespace `PNP.Machine.CobhamFP`): `inP_iff_cobham`, `inP_iff_cobham'`;
  * `Machine/SizeCurve` (namespace `PNP.Machine.CobhamFP`): `bitIndex`, `oneInThree_table`, `oneInThree_bitIndex`;
  * `Machine/AtomOneInThree` (namespace `PNP.Machine.CobhamFP`): `oneInThreeSAT_np_complete` and the two non-vacuity examples.

These declarations keep their names, so the parser keeps the namespace `PNP.Machine.SSR`, and
`cite`, `polyTime_cite` and `polyTime_unaryPoly` keep `PNP.Machine.XorF` and
`PNP.Machine.PreLang`. The bundle notes, licences and the provenance of the whole library are in
`CobhamLean.Library`.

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
-/
