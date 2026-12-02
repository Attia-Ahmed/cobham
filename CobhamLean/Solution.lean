/-
Copyright (c) 2026 Attia Ahmed.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import CobhamLean.Library

/-!
# Cobham's theorem in Lean: proofs of the main statements

The statements of the main results, proved from the library. The statements are those of
`CobhamLean/Challenge.lean`, verbatim. The definitions they use are those of
`CobhamLean/Defs.lean` (repeated verbatim in `CobhamLean/Challenge.lean`), on which the
generated, `sorry`-free library `CobhamLean/Library.lean` (split into the core
`CobhamLean/Core/Part*.lean` and `CobhamLean/Library/Part*.lean`) builds; they are listed in
`README.md`.
-/

@[expose] public section

open Complexity PNP.Machine PNP.Machine.CobhamFP

/-! ### Cobham's theorem: Cobham's class is the class of polynomial-time word functions -/

/-- **Cobham's theorem.** A word function is in Cobham's class (`PNP.Machine.CobhamFP.Cobham`:
identity, `[]`, the successors, the pairing projections and `smash`, closed under composition,
pairing and limited recursion on notation) iff it is computed in polynomial time by a machine
of the model `Complexity.Machine` (`Complexity.PolyTime`). -/
theorem CobhamLean.cobham_iff_polyTime : ∀ {f : Word → Word}, Cobham f ↔ PolyTime f := by
  exact @PNP.Machine.CobhamFP.cobham_iff_polyTime

/-- **Languages.** `L ∈ P` iff its one-bit indicator is in Cobham's class. -/
theorem CobhamLean.inP_iff_cobham :
    ∀ L : Language, InP L ↔ Cobham (fun x => [@decide (L x) (Classical.propDecidable _)]) := by
  exact @PNP.Machine.CobhamFP.inP_iff_cobham

/-! ### Programs: Cobham terms and Bellantoni–Cook safe recursion -/

/-- Cobham's class is exactly the class of functions denoted by Cobham terms. -/
theorem CobhamLean.cobham_iff_exists_wterm :
    ∀ {f : Word → Word}, Cobham f ↔ ∃ t : WTerm, t.eval = f := by
  exact @PNP.Machine.CobhamFP.cobham_iff_exists_wterm

/-- **Safe recursion is sound**: every two-tier (Bellantoni–Cook) safe-recursion term denotes a
function in Cobham's class. -/
theorem CobhamLean.safe_to_cobham :
    ∀ {n s : ℕ} (t : SafeRec.SafeTerm n s), Cobham (SafeRec.evalW t) := by
  exact @PNP.Machine.CobhamFP.SafeRec.safe_to_cobham

/-! ### The universal interpreter and the normal form -/

/-- The universal step-clocked interpreter of Cobham terms runs in polynomial time. -/
theorem CobhamLean.polyTime_universalSteps : PolyTime universalSteps := by
  exact @PNP.Machine.CobhamFP.polyTime_universalSteps

/-- **Normal form.** Every function of Cobham's class is the universal interpreter applied to
(code, input, polynomial clock). -/
theorem CobhamLean.cobham_iff_normalForm :
    ∀ {f : Word → Word}, Cobham f ↔ ∃ (c : Word) (a e : ℕ), ∀ x,
      f x = optDecode (universalSteps (pairWords c (pairWords x (clockWord a e x)))) := by
  exact @PNP.Machine.CobhamFP.cobham_iff_normalForm

/-- **Normal form with bounded nesting depth**: one interpreter of fixed recursion depth `K`. -/
theorem CobhamLean.exists_depth_normalForm :
    ∃ K, CobhamDepth K univOut ∧ ∀ f : Word → Word, Cobham f →
      ∃ (c : Word) (a e : ℕ), ∀ x, f x = univOut (pairWords c (pairWords x (clockWord a e x))) := by
  exact @PNP.Machine.CobhamFP.exists_depth_normalForm

/-! ### Levin's universal search over Cobham terms -/

/-- Each clocked Levin search `levinT C K` is in Cobham's class. -/
theorem CobhamLean.cobham_levinT : ∀ C K : ℕ, Cobham (Levin.levinT C K) := by
  exact @PNP.Machine.CobhamFP.Levin.cobham_levinT

/-- **Levin optimality**: if `P = NP`, some clocked Levin search decides SAT. -/
theorem CobhamLean.levinT_optimality :
    PEqNP → ∃ C K, ∀ φ, Levin.levinT C K φ = Levin.satBit φ := by
  exact @PNP.Machine.CobhamFP.Levin.levinT_optimality

/-! ### Positive 1-in-3-SAT: reductions and NP-completeness -/

/-- Every NP language reduces to positive 1-in-3-SAT (Cook–Levin, then a clause gadget). -/
theorem CobhamLean.polyRed_oneInThreeSAT :
    ∀ {L : Language}, InNP L → PolyRed L PNP.Machine.Atom.OneInThreeSAT := by
  exact @PNP.Machine.Atom.polyRed_oneInThreeSAT

/-- 3-SAT reduces to positive 1-in-3-SAT. -/
theorem CobhamLean.threeSAT_polyRed_oneInThreeSAT :
    PolyRed SAT.ThreeSAT PNP.Machine.Atom.OneInThreeSAT := by
  exact @PNP.Machine.Atom.threeSAT_polyRed_oneInThreeSAT

/-- **Positive 1-in-3-SAT is NP-complete.** -/
theorem CobhamLean.oneInThreeSAT_np_complete : NPComplete PNP.Machine.Atom.OneInThreeSAT := by
  exact @PNP.Machine.CobhamFP.oneInThreeSAT_np_complete

/-- If `P = NP`, positive 1-in-3-SAT is decided by a Cobham reduction to SAT followed by Levin search. -/
theorem CobhamLean.pEqNP_oneInThreeSAT_levin :
    PEqNP → ∃ (r : Word → Word) (C K : ℕ), Cobham r ∧
      (∀ x, PNP.Machine.Atom.OneInThreeSAT x ↔ SAT.SAT (r x)) ∧
      Cobham (fun x => Levin.levinT C K (r x)) ∧
      ∀ x, indicator PNP.Machine.Atom.OneInThreeSAT x = Levin.levinT C K (r x) := by
  exact @PNP.Machine.CobhamFP.pEqNP_atom_levin

/-- **The polymorphisms of the 1-in-3 relation are the projections.** -/
theorem CobhamLean.polN_atomΓ_eq_proj :
    ∀ {n : ℕ} {f : (Fin n → Bool) → Bool},
      PNP.Machine.BoolLP.PolN n PNP.Machine.Schaefer.atomΓ f → ∃ i, f = fun x => x i := by
  exact @PNP.Machine.Minions.polN_atomΓ_eq_proj

/-! ### Statements equivalent to `P = NP`, stated in the framework (not results about P vs NP) -/

/-- `P = NP` iff the indicator of SAT is in Cobham's class. -/
theorem CobhamLean.pEqNP_iff_cobham_sat :
    PEqNP ↔ Cobham (fun x => [@decide (SAT.SAT x) (Classical.propDecidable _)]) := by
  exact @PNP.Machine.CobhamFP.pEqNP_iff_cobham_sat

/-- `P = NP` iff some clocked Levin search decides SAT. -/
theorem CobhamLean.pEqNP_iff_exists_levinT :
    PEqNP ↔ ∃ C K, ∀ φ, Levin.levinT C K φ = Levin.satBit φ := by
  exact @PNP.Machine.CobhamFP.Levin.pEqNP_iff_exists_levinT

