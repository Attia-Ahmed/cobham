/-
Copyright (c) 2026 Attia Ahmed.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import CobhamLean.Library.Part01

/-!
# Generated library, part 2 of 2

Source files CobhamLean/Machine/AssumePEqNP.lean and CobhamLean/Machine/Minion/AtomProj.lean of the generated library outside its core (see `CobhamLean.Library` for the bundle notes, licences and the full list), in dependency order; this part imports the previous one, so every source file sees all earlier ones, the core included.
-/

@[expose] public section

/-! ## Source file `CobhamLean/Machine/AssumePEqNP.lean` (module `CobhamLean.Machine.AssumePEqNP`). -/

section
/-!
# Positive 1-in-3-SAT under `P = NP`: a Cobham reduction followed by Levin search

`pEqNP_atom_levin`: if `P = NP`, positive 1-in-3-SAT (`OneInThreeSAT`) is decided by a fixed
polynomial-time Karp reduction `r` to SAT (Cook–Levin, `sat_np_hard`) followed by the clocked
term search `levinT C K` of `Machine/CobhamLevinTerm.lean`, for some constants `C K`. It is an
implication from `PEqNP`; neither `PEqNP` nor its negation is asserted.
-/

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Atom PNP.Machine.CobhamFP.Levin

noncomputable section

/-- **Positive 1-in-3-SAT's decider as a clocked term search.** If `P = NP`, there are a Cobham function
`r` with `x ∈ OneInThreeSAT ↔ r x ∈ SAT` (a Karp reduction, from Cook–Levin) and constants
`C K` such that the indicator of positive 1-in-3-SAT is `levinT C K ∘ r`: run every Cobham term `i < |r x| + C`
on `r x` for `C (|r x| + 1)^K` steps and accept iff one returns an accepted SAT certificate.
`levinT C K ∘ r` is itself a Cobham function (`cobham_levinT`). -/
theorem pEqNP_atom_levin (hP : PEqNP) :
    ∃ (r : Word → Word) (C K : ℕ), Cobham r ∧ (∀ x, OneInThreeSAT x ↔ SAT.SAT (r x)) ∧
      Cobham (fun x => levinT C K (r x)) ∧
      ∀ x, indicator OneInThreeSAT x = levinT C K (r x) := by
  obtain ⟨r, hr, hred⟩ := sat_np_hard OneInThreeSAT oneInThreeSAT_inNP
  obtain ⟨C, K, hCK⟩ := levinT_optimality hP
  have hrc : Cobham r := cobham_of_polyTime hr
  refine ⟨r, C, K, hrc, hred, Cobham.comp (cobham_levinT C K) hrc, fun x => ?_⟩
  rw [hCK, satBit, indicator]
  simp only [List.cons.injEq, and_true, decide_eq_decide]
  exact hred x

end

end PNP.Machine.CobhamFP
end

/-! ## Source file `CobhamLean/Machine/Minion/AtomProj.lean` (module `CobhamLean.Machine.Minion.AtomProj`). -/

section
/-!
# The polymorphisms of positive 1-in-3 are the projections

`polN_atomΓ_eq_proj`: every `n`-ary polymorphism of positive 1-in-3-SAT `{oneInThree}` is a projection
`x ↦ x i`. The proof: for three vectors `x, y, z` that partition the coordinates, exactly one of
`f x, f y, f z` is true; hence `f 0 = false`, `f 1 = true`, and `f` is additive on disjoint
vectors, so `f x` is true iff `x` meets the unique coordinate `i₀` with `f (single i₀)` true.

-/

namespace PNP.Machine.Minions

open PNP.Machine.Schaefer PNP.Machine.BoolLP

/-- Exactly one of three bits is true. -/
def one3 (a b c : Bool) : Bool :=
  (a && !b && !c) || (!a && b && !c) || (!a && !b && c)

theorem atomRel_eval_eq_one3 (a b c : Bool) : atomRel.eval [a, b, c] = one3 a b c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- On three vectors partitioning the coordinates, exactly one value of a polymorphism of positive
1-in-3-SAT is true. -/
theorem one3_of_polN {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : PolN n atomΓ f)
    (x y z : Fin n → Bool) (h : ∀ i, one3 (x i) (y i) (z i) = true) :
    one3 (f x) (f y) (f z) = true := by
  have := hf atomRel (List.mem_singleton_self _) (fun i => [x i, y i, z i])
    (fun i => by rw [atomRel_eval_eq_one3]; exact h i)
  rw [← atomRel_eval_eq_one3]
  exact this

/-- The indicator of the coordinate `i`. -/
def single {n : ℕ} (i : Fin n) : Fin n → Bool := fun k => decide (k = i)

theorem f_zero_one {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : PolN n atomΓ f) :
    f (fun _ => false) = false ∧ f (fun _ => true) = true := by
  have := one3_of_polN hf (fun _ => false) (fun _ => false) (fun _ => true) (fun _ => rfl)
  revert this
  generalize f (fun _ => false) = a
  generalize f (fun _ => true) = b
  revert a b
  decide

theorem f_or_of_disjoint {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : PolN n atomΓ f)
    (x y : Fin n → Bool) (hxy : ∀ i, (x i && y i) = false) :
    f (fun i => x i || y i) = (f x || f y) ∧ (f x && f y) = false := by
  have h₁ := one3_of_polN hf x y (fun i => !(x i || y i)) fun i => by
    have := hxy i; revert this; cases x i <;> cases y i <;> decide
  have h₂ := one3_of_polN hf (fun i => x i || y i) (fun _ => false) (fun i => !(x i || y i))
    fun i => by cases x i <;> cases y i <;> decide
  rw [(f_zero_one hf).1] at h₂
  revert h₁ h₂
  generalize f x = a
  generalize f y = b
  generalize f (fun i => x i || y i) = c
  generalize f (fun i => !(x i || y i)) = d
  revert a b c d
  decide

theorem f_indicator {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : PolN n atomΓ f)
    (s : Finset (Fin n)) :
    f (fun i => decide (i ∈ s)) = decide (∃ i ∈ s, f (single i) = true) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, decide_false]
    simpa using (f_zero_one hf).1
  | insert a s ha ih =>
    have hd : ∀ i, (single a i && decide (i ∈ s)) = false := fun i => by
      by_cases h : i = a
      · subst h; simp [single, ha]
      · simp [single, h]
    have key := (f_or_of_disjoint hf (single a) (fun i => decide (i ∈ s)) hd).1
    have hfun : (fun i => decide (i ∈ insert a s)) =
        fun i => single a i || decide (i ∈ s) := by
      funext i; simp [single, Finset.mem_insert]
    rw [hfun, key, ih]
    simp [Finset.mem_insert]

/-- **Every polymorphism of positive 1-in-3 is a projection.** -/
theorem polN_atomΓ_eq_proj {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : PolN n atomΓ f) :
    ∃ i, f = fun x => x i := by
  have hall := f_indicator hf Finset.univ
  have hone : (fun i : Fin n => decide (i ∈ Finset.univ)) = fun _ => true := by
    funext i; simp
  rw [hone, (f_zero_one hf).2] at hall
  obtain ⟨i₀, -, hi₀⟩ := of_decide_eq_true hall.symm
  have huniq : ∀ j, f (single j) = true → j = i₀ := by
    intro j hj
    by_contra hne
    have := (f_or_of_disjoint hf (single j) (single i₀) fun i => by
      by_cases h : i = j
      · subst h; simp [single, hne]
      · simp [single, h]).2
    rw [hj, hi₀] at this
    exact absurd this (by decide)
  refine ⟨i₀, funext fun x => ?_⟩
  have hx : x = fun i => decide (i ∈ Finset.univ.filter fun k => x k = true) := by
    funext i; simp
  rw [hx, f_indicator hf]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_decide]
  constructor
  · rintro ⟨i, hi, hfi⟩
    rwa [← huniq i hfi]
  · intro h
    exact ⟨i₀, h, hi₀⟩

end PNP.Machine.Minions
end

end
