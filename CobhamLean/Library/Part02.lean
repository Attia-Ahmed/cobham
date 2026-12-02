/-
Copyright (c) 2026 Attia Ahmed.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import CobhamLean.Library.Part01

/-!
# Generated library, part 2 of 2

Source files CobhamLean/Machine/SizeCurve.lean to CobhamLean/CobhamLeanRoot.lean of the generated library outside its core (see `CobhamLean.Library` for the bundle notes, licences and the full list), in dependency order; this part imports the previous one, so every source file sees all earlier ones, the core included.
-/

@[expose] public section

/-! ## Source file `CobhamLean/Machine/SizeCurve.lean` (module `CobhamLean.Machine.SizeCurve`). Declarations `PNP.Machine.CobhamFP.bitIndex`, `PNP.Machine.CobhamFP.oneInThree_table`, `PNP.Machine.CobhamFP.oneInThree_bitIndex` of this file are in `CobhamLean.Core`. -/

section
/-!
# The program-size curve of a word function

For a word function `F` and a length bound `n`, `sizeCurve F n` is the least size of a Cobham
program (`WTerm`) that agrees with `F` on every word of length at most `n`.

* `wordsUpTo n`: an explicit list of all words of length at most `n` (`mem_wordsUpTo`).
* `correctUpTo t F n`: `t` agrees with `F` on all words of length at most `n`; it is decidable
  for each fixed `t`, `F`, `n` (a finite check over `wordsUpTo n`), when equality of the values
  of `F` can be evaluated.
* `exists_correctUpTo`: every `F` and `n` have a correct term, through the finite case table
  `cobham_restrict` (a function that agrees with `F` on finitely many words and is `[]`
  elsewhere is in Cobham's class), so `sizeCurve F n` is defined with `Nat.find`.
* `cobham_iff_sizeCurve_bounded : Cobham F ↔ ∃ B, ∀ n, sizeCurve F n ≤ B`. The converse uses
  that there are finitely many terms of size at most `B` (`finite_setOf_size_le`, through the
  injective encoding of length `4 · size`).
* Corollaries: `¬ PEqNP` iff the size curve of the SAT indicator is unbounded, and the same for
  the exactly-3-SAT and (≤1,≤2)-SAT indicators.
* Positive 1-in-3-SAT: `oneInThree : Fin 8 → Bool`, the positive 1-in-3 relation, and `orThree`, the clause
  relation of exactly-3-SAT; `atom_target` records which of the two the vendored chain uses.

Neither `PEqNP` nor its negation is asserted.
-/

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine

/-! ### Words of bounded length -/

/-- All words of length at most `n`. -/
def wordsUpTo : ℕ → List Word
  | 0 => [[]]
  | n + 1 => [] :: (wordsUpTo n).flatMap fun w => [false :: w, true :: w]

theorem mem_wordsUpTo {n : ℕ} {x : Word} : x ∈ wordsUpTo n ↔ x.length ≤ n := by
  induction n generalizing x with
  | zero => cases x <;> simp [wordsUpTo]
  | succ n ih =>
    rcases x with _ | ⟨b, x⟩
    · simp [wordsUpTo]
    · cases b <;> simp [wordsUpTo, ih]

theorem finite_setOf_length_le (n : ℕ) : {x : Word | x.length ≤ n}.Finite :=
  (wordsUpTo n).finite_toSet.subset fun _ hx => mem_wordsUpTo.2 hx

/-! ### Correctness up to a length -/

/-- `t` agrees with `F` on every word of length at most `n`. -/
def correctUpTo (t : WTerm) (F : Word → Word) (n : ℕ) : Prop :=
  ∀ x : Word, x.length ≤ n → t.eval x = F x

theorem correctUpTo_iff_forall_mem (t : WTerm) (F : Word → Word) (n : ℕ) :
    correctUpTo t F n ↔ ∀ x ∈ wordsUpTo n, t.eval x = F x :=
  forall_congr' fun _ => imp_congr_left mem_wordsUpTo.symm

/-- Correctness up to `n` is a finite check. -/
instance (t : WTerm) (F : Word → Word) (n : ℕ) : Decidable (correctUpTo t F n) :=
  decidable_of_iff _ (correctUpTo_iff_forall_mem t F n).symm

example : correctUpTo .id (fun x => x) 2 := by decide

example : correctUpTo .nil (fun _ => []) 3 := by decide

example : ¬ correctUpTo .nil (fun x => x) 1 := by decide

theorem correctUpTo.mono {t : WTerm} {F : Word → Word} {m n : ℕ} (h : correctUpTo t F n)
    (hmn : m ≤ n) : correctUpTo t F m :=
  fun x hx => h x (hx.trans hmn)

/-- A function that agrees with `F` on the words of a finite list and is `[]` elsewhere is in
Cobham's class. -/
theorem cobham_restrict (F : Word → Word) :
    ∀ L : List Word, Cobham (fun x => if x ∈ L then F x else [])
  | [] => (Cobham.nil).congr fun x => by simp
  | c :: L => (cobham_ite_eq c Cobham.id (cobham_const (F c)) (cobham_restrict F L)).congr
      fun x => by
        by_cases h : x = c
        · subst h; simp
        · simp [h]

/-- Every function is computed correctly up to every length by some term. -/
theorem exists_correctUpTo (F : Word → Word) (n : ℕ) : ∃ t : WTerm, correctUpTo t F n := by
  obtain ⟨t, ht⟩ := exists_wterm_of_cobham (cobham_restrict F (wordsUpTo n))
  refine ⟨t, fun x hx => ?_⟩
  rw [ht]
  simp [mem_wordsUpTo.2 hx]

/-! ### The size curve -/

theorem exists_size_correctUpTo (F : Word → Word) (n : ℕ) :
    ∃ s, ∃ t : WTerm, t.size ≤ s ∧ correctUpTo t F n :=
  let ⟨t, ht⟩ := exists_correctUpTo F n
  ⟨t.size, t, le_rfl, ht⟩

open Classical in
/-- The least size of a term that agrees with `F` on all words of length at most `n`. -/
noncomputable def sizeCurve (F : Word → Word) (n : ℕ) : ℕ :=
  Nat.find (exists_size_correctUpTo F n)

theorem exists_sizeCurve (F : Word → Word) (n : ℕ) :
    ∃ t : WTerm, t.size ≤ sizeCurve F n ∧ correctUpTo t F n := by
  classical
  exact Nat.find_spec (exists_size_correctUpTo F n)

theorem sizeCurve_le {F : Word → Word} {n : ℕ} {t : WTerm} (ht : correctUpTo t F n) :
    sizeCurve F n ≤ t.size := by
  classical
  exact Nat.find_min' (exists_size_correctUpTo F n) ⟨t, le_rfl, ht⟩

/-- There are finitely many terms of size at most `B`. -/
theorem finite_setOf_size_le (B : ℕ) : {t : WTerm | t.size ≤ B}.Finite := by
  refine ((finite_setOf_length_le (4 * B)).preimage
    WTerm.encode_injective.injOn).subset fun t ht => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, WTerm.length_encode] at ht ⊢
  omega

/-- **Cobham's class is the class of bounded size curves.** -/
theorem cobham_iff_sizeCurve_bounded {F : Word → Word} :
    Cobham F ↔ ∃ B, ∀ n, sizeCurve F n ≤ B := by
  constructor
  · intro hF
    obtain ⟨t, rfl⟩ := exists_wterm_of_cobham hF
    exact ⟨t.size, fun n => sizeCurve_le fun _ _ => rfl⟩
  · rintro ⟨B, hB⟩
    rw [cobham_iff_exists_wterm]
    by_contra hne
    have hfail : ∀ t : WTerm, ∃ x, t.eval x ≠ F x := fun t => by
      by_contra h
      push Not at h
      exact hne ⟨t, funext h⟩
    classical
    let len : WTerm → ℕ := fun t => (hfail t).choose.length
    let N := (finite_setOf_size_le B).toFinset.sup len
    obtain ⟨t, hts, htc⟩ := exists_sizeCurve F N
    have hmem : t ∈ (finite_setOf_size_le B).toFinset := by
      simpa using hts.trans (hB N)
    exact (hfail t).choose_spec (htc _ (Finset.le_sup (f := len) hmem))

theorem not_cobham_iff_sizeCurve_unbounded {F : Word → Word} :
    ¬ Cobham F ↔ ∀ B, ∃ n, B < sizeCurve F n := by
  rw [cobham_iff_sizeCurve_bounded]
  push Not
  rfl

/-! ### `¬ PEqNP` as an unbounded size curve -/

theorem not_pEqNP_iff_sizeCurve_unbounded :
    ¬ PEqNP ↔ ∀ B, ∃ n, B < sizeCurve satIndicator n :=
  (not_congr pEqNP_iff_cobham_sat).trans not_cobham_iff_sizeCurve_unbounded

theorem not_pEqNP_iff_sizeCurve_exactThreeSAT_unbounded :
    ¬ PEqNP ↔ ∀ B, ∃ n, B < sizeCurve (indicator SAT.ExactThreeSAT) n :=
  (nonempty_worldInvariant_iff.symm.trans not_cobham_exactThreeSAT_iff.symm).trans
    not_cobham_iff_sizeCurve_unbounded

theorem not_pEqNP_iff_sizeCurve_leOneLeTwoSAT_unbounded :
    ¬ PEqNP ↔ ∀ B, ∃ n, B < sizeCurve (indicator SAT.LeOneLeTwoSAT) n :=
  (nonempty_worldInvariant_iff.symm.trans not_cobham_leOneLeTwoSAT_iff.symm).trans
    not_cobham_iff_sizeCurve_unbounded

/-! ### Positive 1-in-3-SAT -/

/-! `PNP.Machine.CobhamFP.bitIndex`, `PNP.Machine.CobhamFP.oneInThree_table`, `PNP.Machine.CobhamFP.oneInThree_bitIndex`: in `CobhamLean.Core` (core extract of this file). -/

/-- The clause relation of exactly-3-SAT: a three-literal clause is false exactly when all three
literal values are false, i.e. the relation `{0,1}³ \ {000}`. -/
def orThree (i : Fin 8) : Bool :=
  i.val != 0

theorem evalClause_three (v : SAT.Assignment) (l₁ l₂ l₃ : SAT.Literal) :
    SAT.evalClause v [l₁, l₂, l₃] =
      orThree (bitIndex (SAT.evalLiteral v l₁) (SAT.evalLiteral v l₂) (SAT.evalLiteral v l₃)) := by
  simp only [SAT.evalClause, List.any_cons, List.any_nil, Bool.or_false]
  cases SAT.evalLiteral v l₁ <;> cases SAT.evalLiteral v l₂ <;> cases SAT.evalLiteral v l₃ <;>
    decide

theorem oneInThree_ne_orThree : oneInThree ≠ orThree := fun h => by
  have := congrFun h 3
  revert this
  decide

/-- **Atom target.** The vendored `SAT.ExactThreeSAT` is *not* positive 1-in-3-SAT: it is
exactly-3-SAT with negated literals allowed (every clause has three literals on three distinct
variables), and a clause is satisfied under the relation `orThree` (`evalClause_three`), not
`oneInThree` (`oneInThree_ne_orThree`). Positive 1-in-3-SAT is not in the vendored library.
What is linked is the exactly-3-SAT indicator: its size curve is unbounded iff `¬ PEqNP`. -/
theorem atom_target :
    (∀ (v : SAT.Assignment) (l₁ l₂ l₃ : SAT.Literal), SAT.evalClause v [l₁, l₂, l₃] =
      orThree (bitIndex (SAT.evalLiteral v l₁) (SAT.evalLiteral v l₂)
        (SAT.evalLiteral v l₃))) ∧
    (¬ PEqNP ↔ ∀ B, ∃ n, B < sizeCurve (indicator SAT.ExactThreeSAT) n) :=
  ⟨evalClause_three, not_pEqNP_iff_sizeCurve_exactThreeSAT_unbounded⟩

end PNP.Machine.CobhamFP
end

/-! ## Source file `CobhamLean/Machine/AtomOneInThree.lean` (module `CobhamLean.Machine.AtomOneInThree`). Declarations `PNP.Machine.CobhamFP.oneInThreeSAT_np_complete` and the two non-vacuity examples of this file are in `CobhamLean.Core`. -/

section
/-!
# Positive 1-in-3-SAT

`Machine/SizeCurve.lean` defines the 1-in-3 relation `oneInThree`, the ternary relation `{001, 010, 100}`,
and records (`atom_target`) that the NP-complete restricted target of the vendored library is
exactly-3-SAT, whose clause relation is `orThree`, not `oneInThree`. This file closes that gap:
the language of positive 1-in-3-SAT is NP-complete in the vendored machine model, and it is an exact entry
point of the reduction chain.

* `PNP.Machine.Atom.OneInThreeSAT` (`Machine/Atom/Gadget.lean`): positive 1-in-3-SAT, the codes
  `SAT.encode f` of formulas whose clauses have three positive literals on distinct variables,
  with an assignment making exactly one variable true per clause; on a clause `[x, y, z]` this
  is `oneInThree (bitIndex (a x) (a y) (a z))` (`exactlyOne_iff_oneInThree`).
* `oneInThreeSAT_inNP` (`Machine/Atom/Membership.lean`) and `oneInThreeSAT_npHard`
  (`Machine/Atom/Hardness.lean`, through the clause gadget at every clause node of the vendored
  exactly-3 Cook–Levin program; `exactThreeSAT_polyRed_oneInThreeSAT` is an instance).
* `oneInThreeSAT_np_complete`, the hub instance `oneInThreeTarget`, `not_cobham_oneInThree_iff`,
  `refuter_oneInThree_iff_not_pEqNP`, and `not_pEqNP_iff_sizeCurve_oneInThree_unbounded`: the
  size curve of the indicator of positive 1-in-3-SAT is unbounded iff `¬ PEqNP`.

Neither `PEqNP` nor its negation is asserted.
-/

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Atom

noncomputable section

/-! `PNP.Machine.CobhamFP.oneInThreeSAT_np_complete` and the two non-vacuity examples: in `CobhamLean.Core` (core extract of this file). -/

/-- Entry point: the positive 1-in-3-SAT indicator (exact). -/
def oneInThreeTarget : ExactFailureTarget :=
  ExactFailureTarget.ofNPComplete OneInThreeSAT oneInThreeSAT_np_complete

theorem oneInThreeTarget_F : oneInThreeTarget.F = indicator OneInThreeSAT := rfl

/-- The positive 1-in-3-SAT indicator is outside Cobham's class iff there is a closed
invariant. -/
theorem not_cobham_oneInThree_iff :
    ¬ Cobham (indicator OneInThreeSAT) ↔ Nonempty WorldInvariant :=
  ⟨oneInThreeTarget.bridge, oneInThreeTarget.exact⟩

theorem refuter_oneInThree_iff : Refuter (indicator OneInThreeSAT) ↔ Nonempty WorldInvariant :=
  oneInThreeTarget.refuter_iff

theorem refuter_oneInThree_iff_not_pEqNP : Refuter (indicator OneInThreeSAT) ↔ ¬ PEqNP :=
  refuter_oneInThree_iff.trans nonempty_worldInvariant_iff

theorem refuter_oneInThree_iff_refuter_sat :
    Refuter (indicator OneInThreeSAT) ↔ Refuter satIndicator :=
  refuter_oneInThree_iff.trans refuter_sat_iff_nonempty.symm

/-- **`¬ PEqNP` as the size curve of positive 1-in-3-SAT.** -/
theorem not_pEqNP_iff_sizeCurve_oneInThree_unbounded :
    ¬ PEqNP ↔ ∀ B, ∃ n, B < sizeCurve (indicator OneInThreeSAT) n :=
  (nonempty_worldInvariant_iff.symm.trans not_cobham_oneInThree_iff.symm).trans
    not_cobham_iff_sizeCurve_unbounded

/-- **Positive 1-in-3-SAT gap is closed.** The clause relation of `OneInThreeSAT` is positive 1-in-3-SAT
`oneInThree`, and the size curve of its indicator is unbounded iff `¬ PEqNP`. -/
theorem atom_closed :
    (∀ (a : SAT.Assignment) (x y z : ℕ), ExactlyOne a [P x, P y, P z] ↔
      oneInThree (bitIndex (a x) (a y) (a z)) = true) ∧
    (¬ PEqNP ↔ ∀ B, ∃ n, B < sizeCurve (indicator OneInThreeSAT) n) :=
  ⟨exactlyOne_iff_oneInThree, not_pEqNP_iff_sizeCurve_oneInThree_unbounded⟩

end

end PNP.Machine.CobhamFP
end

/-! ## Source file `CobhamLean/Machine/FailureNoGo.lean` (module `CobhamLean.Machine.FailureNoGo`). -/

section
/-!
# No-go lemmas for separating properties of Cobham's class

Each lemma below says that a whole class of candidate separating properties (measures, inverter-side
measures, closure arguments, stage hierarchies) cannot separate the SAT indicator from Cobham's
class. They are checks to run on a candidate before any work is spent on it.

* **NG1, ceiling.** If a Cobham program `f₀` has measure at least that of the SAT indicator at
  every size (or after a reindexing absorbed by the bounds), the measure is no separating property
  (`not_satExceeds_of_dominated`, `BoundedMeasure.not_dominated`,
  `BoundedMeasure.not_dominated_reindex`). In particular, a measure with a pointwise ceiling
  attained by a Cobham program is no bounded measure (`not_boundedMeasure_of_cap_attained`).
* **NG2, involution ceiling.** A measure that is bounded on Cobham's class cannot make every inverter
  of a Cobham map that is its own inverse on its range large: the map inverts itself
  (`not_inverseHard_of_selfInverse`, `not_inverseHard_of_involutive`). The maps
  `T_h ⟨x, b⟩ = ⟨x, b ⊕ [head of h x is true]⟩` (flip the first bit of `b`) are such maps for every
  Cobham `h` (`cobham_condFlipMap`, `invertsOnRange_condFlipMap`).
* **NG8 (a), trivial oracle check.** A closure argument that works for every added base piece
  also works when the added piece is the SAT indicator itself (`no_oracleUniform_invariant`,
  `WorldInvariant.not_closedWith_sat`, `CobhamWith`). `no_oracleUniform_invariant` is a
  tautological record (instantiate `O := satIndicator`); no theorem here relates `CobhamWith O`
  to an oracle P vs NP statement in the sense of Baker–Gill–Solovay.
* **NG6, the recursion field reduces to one function.** A property with the six base fields and
  the composition and pairing fields (no recursion field) that holds at the universal reader
  `univOut` holds on the whole class (`CompPairClosed.cobham_sub`), so a closed invariant is the
  same as such a property that holds at `univOut` and fails at SAT
  (`nonempty_worldInvariant_iff_universal`, a reformulation of `¬ PEqNP`).
* **NG5, stage collapse.** The recursion-nesting hierarchy `LrnStage` exhausts Cobham's class at
  one fixed level `K` (`lrnStage_collapse`); the derivation-depth layers `CobhamDepth k` are
  finite sets of functions (`cobhamDepth_finite`).

Neither `PEqNP` nor its negation is asserted.
-/

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.OneWay PNP.Machine.Arith

noncomputable section

/-! ### NG1. Ceiling lemma -/

/-- **Ceiling lemma, reindexed form.** Let `μ` be bounded on Cobham's class by the family `B`, and let a
Cobham program `f₀` dominate the SAT indicator after a reindexing `q` that the family absorbs
(`B c (q n) ≤ B c' n`). Then `μ` does not exceed every bound on SAT.

Kills: every measure for which some easy program is at least as large as SAT at every size. -/
theorem not_satExceeds_of_dominated_reindex {μ : (Word → Word) → ℕ → ℕ} {B : ℕ → ℕ → ℕ}
    (hworld : ∀ g, Cobham g → ∃ c, ∀ n, μ g n ≤ B c n)
    {f₀ : Word → Word} (h₀ : Cobham f₀) (q : ℕ → ℕ) (hq : ∀ c, ∃ c', ∀ n, B c (q n) ≤ B c' n)
    (hdom : ∀ n, μ satIndicator n ≤ μ f₀ (q n)) :
    ¬ ∀ c, ∃ n, B c n < μ satIndicator n := by
  intro hS
  obtain ⟨c, hc⟩ := hworld f₀ h₀
  obtain ⟨c', hc'⟩ := hq c
  obtain ⟨n, hn⟩ := hS c'
  exact absurd (((hdom n).trans (hc (q n))).trans (hc' n)) (not_le.2 hn)

/-- **Ceiling lemma.** A measure bounded on Cobham's class, and dominated on SAT pointwise by one Cobham
program, does not exceed every bound on SAT. -/
theorem not_satExceeds_of_dominated {μ : (Word → Word) → ℕ → ℕ} {B : ℕ → ℕ → ℕ}
    (hworld : ∀ g, Cobham g → ∃ c, ∀ n, μ g n ≤ B c n)
    {f₀ : Word → Word} (h₀ : Cobham f₀) (hdom : ∀ n, μ satIndicator n ≤ μ f₀ n) :
    ¬ ∀ c, ∃ n, B c n < μ satIndicator n :=
  not_satExceeds_of_dominated_reindex hworld h₀ id (fun c => ⟨c, fun _ => le_rfl⟩) hdom

/-- The closure fields of a bounded measure bound it on every Cobham function. -/
theorem BoundedMeasure.bounded_of_cobham (M : BoundedMeasure) {g : Word → Word} (hg : Cobham g) :
    ∃ c, ∀ n, M.μ g n ≤ M.B c n :=
  cobham_sub_invariant M.toWorldInvariant hg

/-- **NG1 for bounded measures, reindexed.** -/
theorem BoundedMeasure.not_dominated_reindex (M : BoundedMeasure) {f₀ : Word → Word}
    (h₀ : Cobham f₀) (q : ℕ → ℕ) (hq : ∀ c, ∃ c', ∀ n, M.B c (q n) ≤ M.B c' n)
    (hdom : ∀ n, M.μ satIndicator n ≤ M.μ f₀ (q n)) : False :=
  not_satExceeds_of_dominated_reindex (fun _ hg => M.bounded_of_cobham hg) h₀ q hq hdom
    M.sat_exceeds

/-- **NG1 for bounded measures.** A bounded measure cannot be dominated on SAT by a Cobham
program. -/
theorem BoundedMeasure.not_dominated (M : BoundedMeasure) {f₀ : Word → Word} (h₀ : Cobham f₀)
    (hdom : ∀ n, M.μ satIndicator n ≤ M.μ f₀ n) : False :=
  M.not_dominated_reindex h₀ id (fun c => ⟨c, fun _ => le_rfl⟩) hdom

/-- **Cap form.** If `μ` never exceeds `cap` and a Cobham program attains `cap` at every size, then
no bound family makes `μ` a bounded measure.

Kills: truth-table style measures whose maximum is reached by an easy function (parity, AND,
palindrome, sorting the bits). -/
theorem not_boundedMeasure_of_cap_attained (μ : (Word → Word) → ℕ → ℕ) (cap : ℕ → ℕ)
    (hcap : ∀ f n, μ f n ≤ cap n) {f₀ : Word → Word} (h₀ : Cobham f₀)
    (hatt : ∀ n, μ f₀ n = cap n) : ¬ ∃ M : BoundedMeasure, M.μ = μ := by
  rintro ⟨M, rfl⟩
  exact M.not_dominated h₀ fun n => (hatt n).symm ▸ hcap _ n

/-- The truncated output length on the all-ones input, `min n |f 1ⁿ|`. -/
def truncOutLength (f : Word → Word) (n : ℕ) : ℕ := min n (f (List.replicate n true)).length

/-- An instance of the cap form: the identity attains the cap `n` of `truncOutLength`, so it is
no bounded measure, whatever the bound family. -/
example : ¬ ∃ M : BoundedMeasure, M.μ = truncOutLength :=
  not_boundedMeasure_of_cap_attained truncOutLength id (fun _ _ => min_le_left _ _) Cobham.id
    fun n => by simp [truncOutLength]

/-- The hypotheses of `not_satExceeds_of_dominated` are satisfiable: `truncOutLength` is bounded
on Cobham's class by `B c n = n`, and the identity dominates every function. -/
example : ¬ ∀ _c : ℕ, ∃ n, n < truncOutLength satIndicator n :=
  not_satExceeds_of_dominated (B := fun _ n => n) (fun _ _ => ⟨0, fun _ => min_le_left _ _⟩)
    Cobham.id fun n => by simp [truncOutLength]

/-! ### NG2. Involution ceiling -/

/-- **Involution ceiling.** Let `μ` be bounded on Cobham's class by `B`. If a Cobham program `f` is its own
inverse on its range, then not every inverter of `f` has `μ` above every bound: `f` itself is a
Cobham inverter.

Kills: every inverse-side measure that a self-inverse easy map saturates. -/
theorem not_inverseHard_of_selfInverse {μ : (Word → Word) → ℕ → ℕ} {B : ℕ → ℕ → ℕ}
    (hworld : ∀ g, Cobham g → ∃ c, ∀ n, μ g n ≤ B c n)
    {f : Word → Word} (hf : Cobham f) (hinv : InvertsOnRange f f) :
    ¬ ∀ g, InvertsOnRange f g → ∀ c, ∃ n, B c n < μ g n := by
  intro h
  obtain ⟨c, hc⟩ := hworld f hf
  obtain ⟨n, hn⟩ := h f hinv c
  exact absurd (hc n) (not_le.2 hn)

theorem invertsOnRange_self_of_involutive {f : Word → Word} (h : Function.Involutive f) :
    InvertsOnRange f f := fun y _ => h y

/-- **Involution ceiling, involutive form.** -/
theorem not_inverseHard_of_involutive {μ : (Word → Word) → ℕ → ℕ} {B : ℕ → ℕ → ℕ}
    (hworld : ∀ g, Cobham g → ∃ c, ∀ n, μ g n ≤ B c n)
    {f : Word → Word} (hf : Cobham f) (hinv : Function.Involutive f) :
    ¬ ∀ g, InvertsOnRange f g → ∀ c, ∃ n, B c n < μ g n :=
  not_inverseHard_of_selfInverse hworld hf (invertsOnRange_self_of_involutive hinv)

/-- Flip the first bit of a word (`[] ↦ []`). -/
def flipHead (w : Word) : Word := headCase w [] (true :: w.tail) (false :: w.tail)

theorem flipHead_flipHead (w : Word) : flipHead (flipHead w) = w := by
  rcases w with _ | ⟨_ | _, w⟩ <;> rfl

theorem cobham_flipHead : Cobham flipHead :=
  cobham_headCase Cobham.id Cobham.nil (Cobham.comp (Cobham.cons true) cobham_tail)
    (Cobham.comp (Cobham.cons false) cobham_tail)

/-- `b ⊕ [head of a is true]`: flip the first bit of `b` when `a` starts with `true`. -/
def condFlip (a b : Word) : Word := headCase a b b (flipHead b)

theorem condFlip_condFlip (a b : Word) : condFlip a (condFlip a b) = b := by
  rcases a with _ | ⟨_ | _, a⟩ <;> simp [condFlip, headCase, flipHead_flipHead]

/-- The map `T_h ⟨x, b⟩ = ⟨x, b ⊕ [head of h x is true]⟩`. -/
def condFlipMap (h : Word → Word) (w : Word) : Word :=
  pairWords (pairFst w) (condFlip (h (pairFst w)) (pairSnd w))

theorem cobham_condFlipMap {h : Word → Word} (hh : Cobham h) : Cobham (condFlipMap h) :=
  Cobham.pair Cobham.fst (cobham_headCase (Cobham.comp hh Cobham.fst) Cobham.snd Cobham.snd
    (Cobham.comp cobham_flipHead Cobham.snd))

/-- `T_h` is its own inverse on its range (it is involutive on pair words). -/
theorem invertsOnRange_condFlipMap (h : Word → Word) :
    InvertsOnRange (condFlipMap h) (condFlipMap h) := by
  rintro _ ⟨w, rfl⟩
  simp [condFlipMap, condFlip_condFlip]

/-- An instance of NG2 with satisfiable hypotheses: for `T_h`, with `h` the identity, and any
measure bounded on Cobham's class (here `μ = 0`), not every inverter is above every bound. -/
example : ¬ ∀ g, InvertsOnRange (condFlipMap id) g → ∀ c : ℕ, ∃ n : ℕ, c < (fun _ _ => 0) g n :=
  not_inverseHard_of_selfInverse (μ := fun _ _ => 0) (B := fun c _ => c)
    (fun _ _ => ⟨0, fun _ => le_rfl⟩) (cobham_condFlipMap Cobham.id) (invertsOnRange_condFlipMap id)

/-! ### NG8 (a). Relativization for Cobham's class -/

/-- `P` is closed under the closure rules of Cobham's class and contains the added base piece `O`. -/
def WorldClosedWith (O : Word → Word) (P : (Word → Word) → Prop) : Prop :=
  (∃ W : WorldClosed, W.P = P) ∧ P O

/-- **Closure-only arguments are useless** (a tautological record; the name is kept). If for every
added base piece `O` the property `Φ O` is closed under the closure rules of Cobham's class and contains `O`, then
not every `Φ O` excludes the SAT indicator: take `O` to be the SAT indicator. The proof is the
instantiation `O := satIndicator` of `hΦ`; the closure part of `WorldClosedWith` is not used,
and nothing here is a relativization theorem (no oracle P vs NP statement is involved).

Records: a candidate invariant whose definition is uniform in an arbitrary extra base piece
cannot exclude that piece when it is the SAT indicator. -/
theorem no_oracleUniform_invariant (Φ : (Word → Word) → (Word → Word) → Prop)
    (hΦ : ∀ O, WorldClosedWith O (Φ O)) : ¬ ∀ O, ¬ Φ O satIndicator :=
  fun h => h satIndicator (hΦ satIndicator).2

/-- No closed invariant is closed with the SAT indicator as an added piece. -/
theorem WorldInvariant.not_closedWith_sat (I : WorldInvariant) :
    ¬ WorldClosedWith satIndicator I.P :=
  fun h => I.sat_fails h.2

/-- The hypothesis of `no_oracleUniform_invariant` is satisfiable: the trivial property. -/
example : ∀ O, WorldClosedWith O (fun _ => True) := fun _ =>
  ⟨⟨{ P := fun _ => True, base_id := trivial, base_nil := trivial, base_cons := fun _ => trivial,
      base_fst := trivial, base_snd := trivial, base_smash := trivial,
      comp := fun _ _ => trivial, pair := fun _ _ => trivial,
      lrn := fun _ _ _ _ _ => trivial }, rfl⟩, trivial⟩

/-- Cobham's class with one added base function `O` (the relativized class). -/
inductive CobhamWith (O : Word → Word) : (Word → Word) → Prop
  | oracle : CobhamWith O O
  | id : CobhamWith O fun x => x
  | nil : CobhamWith O fun _ => []
  | cons (b : Bool) : CobhamWith O fun x => b :: x
  | fst : CobhamWith O pairFst
  | snd : CobhamWith O pairSnd
  | smash : CobhamWith O smash
  | comp {f g : Word → Word} : CobhamWith O f → CobhamWith O g → CobhamWith O fun x => f (g x)
  | pair {f g : Word → Word} : CobhamWith O f → CobhamWith O g →
      CobhamWith O fun x => pairWords (f x) (g x)
  | lrn {g h₀ h₁ k : Word → Word} : CobhamWith O g → CobhamWith O h₀ → CobhamWith O h₁ →
      CobhamWith O k → (∀ x y, (recNotation g h₀ h₁ y x).length ≤ (k (pairWords x y)).length) →
      CobhamWith O fun w => recNotation g h₀ h₁ (pairSnd w) (pairFst w)

/-- A property closed with the added piece `O` holds on the whole relativized class. -/
theorem WorldClosedWith.sub {O : Word → Word} {P : (Word → Word) → Prop}
    (hP : WorldClosedWith O P) {f : Word → Word} (hf : CobhamWith O f) : P f := by
  obtain ⟨⟨W, rfl⟩, hO⟩ := hP
  induction hf with
  | oracle => exact hO
  | id => exact W.base_id
  | nil => exact W.base_nil
  | cons b => exact W.base_cons b
  | fst => exact W.base_fst
  | snd => exact W.base_snd
  | smash => exact W.base_smash
  | comp _ _ hf hg => exact W.comp hf hg
  | pair _ _ hf hg => exact W.pair hf hg
  | lrn _ _ _ _ hb hg hh₀ hh₁ hk => exact W.lrn hg hh₀ hh₁ hk hb

/-- **Relativized form.** A closure argument that works with the SAT indicator as an added piece
puts every function of the SAT-relativized class into the property. -/
theorem WorldClosedWith.sat_sub {P : (Word → Word) → Prop} (hP : WorldClosedWith satIndicator P)
    {f : Word → Word} (hf : CobhamWith satIndicator f) : P f :=
  hP.sub hf

/-! ### NG6. The recursion field reduces to one function -/

/-- The closure pattern of Cobham's class without the recursion field. -/
structure CompPairClosed (P : (Word → Word) → Prop) : Prop where
  base_id : P fun x => x
  base_nil : P fun _ => []
  base_cons (b : Bool) : P fun x => b :: x
  base_fst : P pairFst
  base_snd : P pairSnd
  base_smash : P smash
  comp {f g : Word → Word} : P f → P g → P fun x => f (g x)
  pair {f g : Word → Word} : P f → P g → P fun x => pairWords (f x) (g x)

namespace CompPairClosed

variable {P : (Word → Word) → Prop}

theorem congr (_hP : CompPairClosed P) {f g : Word → Word} (hf : P f) (h : ∀ x, f x = g x) : P g :=
  (funext h : f = g) ▸ hf

theorem const (hP : CompPairClosed P) : ∀ c : Word, P fun _ => c
  | [] => hP.base_nil
  | b :: c => hP.comp (hP.base_cons b) (hP.const c)

theorem pw (hP : CompPairClosed P) : ∀ e, P (pw e)
  | 0 => hP.const [true]
  | e + 1 => hP.congr (hP.comp hP.base_smash (hP.pair (hP.pw e) (hP.base_cons true))) fun _ => rfl

end CompPairClosed

/-- A clock built without recursion: `smash ⟨pw e x, 1^a⟩`, of length `(|x| + 1)^e · a`. -/
def lrnFreeClock (a e : ℕ) (x : Word) : Word :=
  smash (pairWords (pw e x) (List.replicate a true))

theorem length_lrnFreeClock (a e : ℕ) (x : Word) :
    (lrnFreeClock a e x).length = (x.length + 1) ^ e * a := by
  simp [lrnFreeClock, smash, length_pw]

theorem powerBound_le_length_lrnFreeClock (a e : ℕ) (x : Word) :
    powerBound a e x.length ≤ (lrnFreeClock a e x).length := by
  rw [length_lrnFreeClock, powerBound_eq, mul_comm]

theorem CompPairClosed.lrnFreeClock {P : (Word → Word) → Prop} (hP : CompPairClosed P)
    (a e : ℕ) : P (CobhamFP.lrnFreeClock a e) :=
  hP.congr (hP.comp hP.base_smash (hP.pair (hP.pw e) (hP.const _))) fun _ => rfl

/-- **Normal form with a recursion-free clock.** -/
theorem normalForm_lrnFree {f : Word → Word} (hf : Cobham f) :
    ∃ (c : Word) (a e : ℕ), ∀ x,
      f x = univOut (pairWords c (pairWords x (lrnFreeClock a e x))) := by
  obtain ⟨t, rfl⟩ := exists_wterm_of_cobham hf
  obtain ⟨a, e, h⟩ := WTerm.exists_stepCost_le_powerBound t
  refine ⟨t.encode, a, e, fun x => ?_⟩
  simp only [univOut]
  rw [universalSteps_encode t x _ ((h x).trans (powerBound_le_length_lrnFreeClock a e x))]
  rfl

/-- **NG6.** A property with the base, composition and pairing fields that holds at the universal
reader `univOut` holds on the whole class. All recursion of Cobham's class sits in `univOut`.

Kills (diagnostic): any candidate closed under composition and pairing must say why it holds at
the one explicit function `univOut` and fails at SAT; its recursion field adds nothing else. -/
theorem CompPairClosed.cobham_sub {P : (Word → Word) → Prop} (hP : CompPairClosed P)
    (hU : P univOut) {f : Word → Word} (hf : Cobham f) : P f := by
  obtain ⟨c, a, e, h⟩ := normalForm_lrnFree hf
  exact hP.congr (hP.comp hU (hP.pair (hP.const c) (hP.pair hP.base_id (hP.lrnFreeClock a e))))
    fun x => (h x).symm

theorem WorldClosed.compPairClosed (W : WorldClosed) : CompPairClosed W.P where
  base_id := W.base_id
  base_nil := W.base_nil
  base_cons := W.base_cons
  base_fst := W.base_fst
  base_snd := W.base_snd
  base_smash := W.base_smash
  comp := W.comp
  pair := W.pair

/-- **NG6, reformulation of `¬ PEqNP`.** A closed invariant exists iff some property closed under
the base, composition and pairing fields holds at `univOut` and fails at SAT. -/
theorem nonempty_worldInvariant_iff_universal : Nonempty WorldInvariant ↔
    ∃ P : (Word → Word) → Prop, CompPairClosed P ∧ P univOut ∧ ¬ P satIndicator := by
  refine ⟨fun ⟨I⟩ => ⟨I.P, I.toWorldClosed.compPairClosed, cobham_sub_invariant I cobham_univOut,
    I.sat_fails⟩, fun ⟨P, hP, hU, hS⟩ => ?_⟩
  exact not_pEqNP_iff_nonempty_worldInvariant.1 fun h =>
    hS (hP.cobham_sub hU (pEqNP_iff_cobham_sat.1 h))

/-! ### NG5. Stage collapse -/

/-- `LrnStage k f`: `f` has a Cobham derivation with recursion nested at most `k` deep
(composition and pairing do not count). -/
inductive LrnStage : ℕ → (Word → Word) → Prop
  | id (k : ℕ) : LrnStage k fun x => x
  | nil (k : ℕ) : LrnStage k fun _ => []
  | cons (k : ℕ) (b : Bool) : LrnStage k fun x => b :: x
  | fst (k : ℕ) : LrnStage k pairFst
  | snd (k : ℕ) : LrnStage k pairSnd
  | smash (k : ℕ) : LrnStage k smash
  | comp {k : ℕ} {f g : Word → Word} : LrnStage k f → LrnStage k g → LrnStage k fun x => f (g x)
  | pair {k : ℕ} {f g : Word → Word} : LrnStage k f → LrnStage k g →
      LrnStage k fun x => pairWords (f x) (g x)
  | lrn {k : ℕ} {g h₀ h₁ b : Word → Word} : LrnStage k g → LrnStage k h₀ →
      LrnStage k h₁ → LrnStage k b →
      (∀ x y, (recNotation g h₀ h₁ y x).length ≤ (b (pairWords x y)).length) →
      LrnStage (k + 1) fun w => recNotation g h₀ h₁ (pairSnd w) (pairFst w)

theorem LrnStage.succ {k : ℕ} {f : Word → Word} (h : LrnStage k f) : LrnStage (k + 1) f := by
  induction h with
  | id => exact .id _
  | nil => exact .nil _
  | cons _ b => exact .cons _ b
  | fst => exact .fst _
  | snd => exact .snd _
  | smash => exact .smash _
  | comp _ _ hf hg => exact .comp hf hg
  | pair _ _ hf hg => exact .pair hf hg
  | lrn _ _ _ _ hb hg hh₀ hh₁ hk => exact .lrn hg hh₀ hh₁ hk hb

theorem LrnStage.mono {k m : ℕ} {f : Word → Word} (h : LrnStage k f) (hkm : k ≤ m) :
    LrnStage m f := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem LrnStage.cobham {k : ℕ} {f : Word → Word} (h : LrnStage k f) : Cobham f := by
  induction h with
  | id => exact .id
  | nil => exact .nil
  | cons _ b => exact .cons b
  | fst => exact .fst
  | snd => exact .snd
  | smash => exact .smash
  | comp _ _ hf hg => exact .comp hf hg
  | pair _ _ hf hg => exact .pair hf hg
  | lrn _ _ _ _ hb hg hh₀ hh₁ hk => exact .lrn hg hh₀ hh₁ hk hb

theorem cobham_iff_exists_lrnStage {f : Word → Word} : Cobham f ↔ ∃ k, LrnStage k f := by
  refine ⟨fun hf => ?_, fun ⟨_, h⟩ => h.cobham⟩
  induction hf with
  | id => exact ⟨0, .id 0⟩
  | nil => exact ⟨0, .nil 0⟩
  | cons b => exact ⟨0, .cons 0 b⟩
  | fst => exact ⟨0, .fst 0⟩
  | snd => exact ⟨0, .snd 0⟩
  | smash => exact ⟨0, .smash 0⟩
  | comp _ _ hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨max a b, .comp (ha.mono (le_max_left _ _)) (hb.mono (le_max_right _ _))⟩
  | pair _ _ hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨max a b, .pair (ha.mono (le_max_left _ _)) (hb.mono (le_max_right _ _))⟩
  | lrn _ _ _ _ hb hg hh₀ hh₁ hk =>
    obtain ⟨a, ha⟩ := hg
    obtain ⟨b, hb'⟩ := hh₀
    obtain ⟨c, hc⟩ := hh₁
    obtain ⟨d, hd⟩ := hk
    let m := max (max a b) (max c d)
    exact ⟨m + 1, .lrn (ha.mono (by omega)) (hb'.mono (by omega)) (hc.mono (by omega))
      (hd.mono (by omega)) hb⟩

theorem compPairClosed_lrnStage (k : ℕ) : CompPairClosed (LrnStage k) where
  base_id := .id k
  base_nil := .nil k
  base_cons := .cons k
  base_fst := .fst k
  base_snd := .snd k
  base_smash := .smash k
  comp := .comp
  pair := .pair

/-- **NG5, stage collapse.** One recursion-nesting level `K` (that of `univOut`) contains the whole
class.

Kills: every recursion-stage lift "SAT is not at stage `k` ⇒ SAT is not at stage `k + 1`": above
`K` it is trivially true, so its content sits at finitely many levels. -/
theorem lrnStage_collapse : ∃ K, ∀ f : Word → Word, Cobham f → LrnStage K f := by
  obtain ⟨K, hK⟩ := cobham_iff_exists_lrnStage.1 cobham_univOut
  exact ⟨K, fun _ hf => (compPairClosed_lrnStage K).cobham_sub hK hf⟩

/-- Above the collapse level, membership in a recursion stage is membership in Cobham's class. -/
theorem exists_lrnStage_iff_cobham :
    ∃ K, ∀ k, K ≤ k → ∀ f : Word → Word, LrnStage k f ↔ Cobham f := by
  obtain ⟨K, hK⟩ := lrnStage_collapse
  exact ⟨K, fun k hk f => ⟨LrnStage.cobham, fun hf => (hK f hf).mono hk⟩⟩

/-- **The derivation-depth layers are finite.** `CobhamDepth k` counts every constructor, so it is
an enumeration of Cobham's class by finite layers; for each fixed `k`, `¬ CobhamDepth k satIndicator`
is a statement about finitely many functions, and all the content of a depth-lift argument is its
uniformity in `k`. -/
theorem cobhamDepth_finite (k : ℕ) : {f | CobhamDepth k f}.Finite := by
  induction k with
  | zero =>
    refine (Set.toFinite ({fun x => x, fun _ => [], fun x => true :: x, fun x => false :: x,
      pairFst, pairSnd, smash} : Set (Word → Word))).subset ?_
    intro f hf
    cases hf with
    | id => simp
    | nil => simp
    | cons _ b => cases b <;> simp
    | fst => simp
    | snd => simp
    | smash => simp
  | succ k ih =>
    set S := {f | CobhamDepth k f}
    refine (((ih.union (ih.image2 (fun f g : Word → Word => fun x => f (g x)) ih)).union
      (ih.image2 (fun f g : Word → Word => fun x => pairWords (f x) (g x)) ih)).union
      ((ih.prod (ih.prod ih)).image fun p => lrnFun p.1 p.2.1 p.2.2)).subset ?_
    intro f hf
    cases hf with
    | id => exact Or.inl (Or.inl (Or.inl (.id k)))
    | nil => exact Or.inl (Or.inl (Or.inl (.nil k)))
    | cons _ b => exact Or.inl (Or.inl (Or.inl (.cons k b)))
    | fst => exact Or.inl (Or.inl (Or.inl (.fst k)))
    | snd => exact Or.inl (Or.inl (Or.inl (.snd k)))
    | smash => exact Or.inl (Or.inl (Or.inl (.smash k)))
    | comp hf hg => exact Or.inl (Or.inl (Or.inr ⟨_, hf, _, hg, rfl⟩))
    | pair hf hg => exact Or.inl (Or.inr ⟨_, hf, _, hg, rfl⟩)
    | lrn hg h₀ h₁ _ _ => exact Or.inr ⟨(_, _, _), ⟨hg, h₀, h₁⟩, rfl⟩

end

end PNP.Machine.CobhamFP
end

/-! ## Source file `CobhamLean/Vendor/NaturalProofs/Defs.lean` (module `CobhamLean.Vendor.NaturalProofs.Defs`). -/

/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal; see LICENSE.
Copied from zzyzek/NaturalProof-Lean, commit 8c1df29730a2f34d3513b693a5bac5d33abe1520,
file NaturalProofs/Defs.lean, released under CC0 1.0 Universal; see
licenses/LICENSE-NaturalProof-Lean-CC0. Changes: import paths renamed from
`NaturalProofs.*` to `CobhamLean.Vendor.NaturalProofs.*`.
-/


section
@[expose] public section

/-!
# Definitions of the statement

Every definition that the statement of `NaturalProofs.natural_proofs_barrier` uses, in one
module: Boolean circuits (`Wire` to `Circuit.eval`), natural and useful properties of Boolean
functions (`Property` to `UsefulAgainstPPoly`), and pseudorandom generators (`GenInPPoly`,
`HardnessAtLeast`). The other files prove things about them. The Palomar Challenge
(`Challenge.lean`) is a verbatim copy of this module followed by the statement.

The definitions follow A. A. Razborov and S. Rudich, *Natural proofs*, J. Comput. System Sci.
55 (1997), 24–35, Sections 2 and 4.
-/

namespace NaturalProofs

/-! ### Boolean circuits -/

/-- A wire of a circuit with inputs indexed by `α`: an input variable, a constant, or the output
of gate number `i` (gates are numbered from `0` in the order they are listed). -/
inductive Wire (α : Type) where
  | input (a : α)
  | const (b : Bool)
  | gate (i : ℕ)

/-- A gate with fan-in at most two over the basis `{¬, ∧, ∨}`. -/
inductive Gate (α : Type) where
  | not (w : Wire α)
  | and (w₁ w₂ : Wire α)
  | or (w₁ w₂ : Wire α)

/-- The value of a wire, given the input `x` and the values `vals` of the gates computed so far.
A wire that names a gate not yet computed reads `false`, so every list of gates is a circuit:
such a wire behaves as the constant `false`. -/
def Wire.eval {α : Type} (x : α → Bool) (vals : List Bool) : Wire α → Bool
  | .input a => x a
  | .const b => b
  | .gate i => vals.getD i false

/-- The value of a gate, given the input `x` and the values `vals` of the earlier gates. -/
def Gate.eval {α : Type} (x : α → Bool) (vals : List Bool) : Gate α → Bool
  | .not w => !(w.eval x vals)
  | .and w₁ w₂ => w₁.eval x vals && w₂.eval x vals
  | .or w₁ w₂ => w₁.eval x vals || w₂.eval x vals

/-- The values of all gates of a list, computed in order: gate `i` sees the values of gates
`0, …, i - 1`. -/
def evalGates {α : Type} (x : α → Bool) (gs : List (Gate α)) : List Bool :=
  gs.foldl (fun vals g => vals ++ [g.eval x vals]) []

/-- A single-output Boolean circuit with inputs indexed by `α`: a list of gates and an output
wire. -/
structure Circuit (α : Type) where
  gates : List (Gate α)
  output : Wire α

/-- The size of a circuit is its number of gates. -/
def Circuit.size {α : Type} (C : Circuit α) : ℕ := C.gates.length

/-- The Boolean function computed by a circuit. -/
def Circuit.eval {α : Type} (C : Circuit α) (x : α → Bool) : Bool :=
  C.output.eval x (evalGates x C.gates)

/-! ### Natural properties -/

/-- Boolean functions of `n` variables. A function is its own truth table: a circuit whose
inputs are indexed by `Fin n → Bool` reads a truth table of `2 ^ n` bits. -/
abbrev BoolFn (n : ℕ) := (Fin n → Bool) → Bool

/-- A combinatorial property of Boolean functions: a set `C n` of functions for each `n`. -/
abbrev Property := (n : ℕ) → Set (BoolFn n)

/-- `P/poly`-constructivity: membership `f ∈ C n` is computed from the truth table of `f` by a
circuit of size `2 ^ O(n)`, polynomial in the truth table length `2 ^ n`. -/
def Constructive (C : Property) : Prop :=
  ∃ c n₀ : ℕ, ∀ n ≥ n₀, ∃ D : Circuit (Fin n → Bool),
    D.size ≤ 2 ^ (c * n) ∧ ∀ f : BoolFn n, D.eval f = true ↔ f ∈ C n

open Classical in
/-- Largeness: `C n` contains at least a `2 ^ (-O(n))` fraction of all `2 ^ (2 ^ n)` Boolean
functions of `n` variables. -/
def Large (C : Property) : Prop :=
  ∃ c n₀ : ℕ, ∀ n ≥ n₀,
    2 ^ (2 ^ n) ≤ (Finset.univ.filter (fun f : BoolFn n => f ∈ C n)).card * 2 ^ (c * n)

/-- A `P/poly`-natural property: `C` contains a property `C'` that is constructive and large. -/
def IsNatural (C : Property) : Prop :=
  ∃ C' : Property, (∀ n, C' n ⊆ C n) ∧ Constructive C' ∧ Large C'

/-- Usefulness against `P/poly`: functions in `C` have super-polynomial circuit size. For every
`d`, for all large `n`, every circuit computing a function in `C n` has more than `n ^ d`
gates. -/
def UsefulAgainstPPoly (C : Property) : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ f ∈ C n, ∀ D : Circuit (Fin n), D.eval = f → n ^ d < D.size

/-! ### Pseudorandom generators -/

/-- A generator `G k : {0,1}^k → {0,1}^(2k)` in `P/poly`: every output bit of `G k` is computed
by a circuit of size polynomial in `k`. -/
def GenInPPoly (G : (k : ℕ) → (Fin k → Bool) → Fin (2 * k) → Bool) : Prop :=
  ∃ c : ℕ, ∀ k (j : Fin (2 * k)), ∃ D : Circuit (Fin k),
    D.size ≤ k ^ c + c ∧ ∀ x, D.eval x = G k x j

/-- The hardness of `G k` is at least `T`. The hardness is the least `S` such that some circuit
`D` of size at most `S` distinguishes the output of `G k` on a uniformly random seed from a
uniformly random string of `2k` bits with advantage at least `1 / S`. -/
def HardnessAtLeast (G : (k : ℕ) → (Fin k → Bool) → Fin (2 * k) → Bool) (k : ℕ) (T : ℝ) :
    Prop :=
  ∀ (S : ℕ) (D : Circuit (Fin (2 * k))), 0 < S → D.size ≤ S →
    (1 : ℝ) / S ≤
      |((Finset.univ.filter (fun x : Fin k → Bool => D.eval (G k x) = true)).card : ℝ) / 2 ^ k -
        ((Finset.univ.filter (fun y : Fin (2 * k) → Bool => D.eval y = true)).card : ℝ) /
          2 ^ (2 * k)| →
    T ≤ S

end NaturalProofs
end
end

/-! ## Source file `CobhamLean/Vendor/NaturalProofs/Circuits.lean` (module `CobhamLean.Vendor.NaturalProofs.Circuits`). -/

/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal; see LICENSE.
Copied from zzyzek/NaturalProof-Lean, commit 8c1df29730a2f34d3513b693a5bac5d33abe1520,
file NaturalProofs/Circuits.lean, released under CC0 1.0 Universal; see
licenses/LICENSE-NaturalProof-Lean-CC0. Changes: import paths renamed from
`NaturalProofs.*` to `CobhamLean.Vendor.NaturalProofs.*`.
-/


section
@[expose] public section

/-!
# Circuit constructions

Multi-output circuits (`MCircuit`) and the operations the proof uses to build circuits: placing
one circuit after another (`extend`, `comp`), running circuits side by side (`par`), renaming
inputs and outputs (`mapIn`, `mapOut`), and circuits without gates (`wires`). Each operation
comes with its value and its size.

All operations rest on one fact (`evalFrom_rw`): appending a renumbered copy of a gate list after
gates whose values are `acc` computes `acc` followed by the values of the original list.
-/

namespace NaturalProofs

variable {α β γ δ : Type}

/-- The gate values of `gs` computed after gates whose values are `acc`. -/
def evalFrom (x : α → Bool) (acc : List Bool) (gs : List (Gate α)) : List Bool :=
  gs.foldl (fun vals g => vals ++ [g.eval x vals]) acc

theorem evalGates_eq (x : α → Bool) (gs : List (Gate α)) :
    evalGates x gs = evalFrom x [] gs := rfl

theorem evalFrom_append (x : α → Bool) (acc : List Bool) (gs₁ gs₂ : List (Gate α)) :
    evalFrom x acc (gs₁ ++ gs₂) = evalFrom x (evalFrom x acc gs₁) gs₂ := by
  simp [evalFrom, List.foldl_append]

theorem length_evalFrom (x : α → Bool) (acc : List Bool) (gs : List (Gate α)) :
    (evalFrom x acc gs).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [evalFrom]
  | cons g gs ih =>
    simp only [evalFrom, List.foldl_cons] at ih ⊢
    rw [ih]
    simp
    omega

theorem length_evalGates (x : α → Bool) (gs : List (Gate α)) :
    (evalGates x gs).length = gs.length := by
  simp [evalGates_eq, length_evalFrom]

/-! ### Renumbering wires -/

/-- Renumber a wire: inputs become the wires `σ a`, gate `i` becomes gate `i + off`. -/
def Wire.rw (off : ℕ) (σ : α → Wire β) : Wire α → Wire β
  | .input a => σ a
  | .const b => .const b
  | .gate i => .gate (i + off)

/-- Renumber the wires of a gate. -/
def Gate.rw (off : ℕ) (σ : α → Wire β) : Gate α → Gate β
  | .not w => .not (w.rw off σ)
  | .and w₁ w₂ => .and (w₁.rw off σ) (w₂.rw off σ)
  | .or w₁ w₂ => .or (w₁.rw off σ) (w₂.rw off σ)

/-- A wire is local to the first `n` gates if it names none of the later gates. -/
def Wire.Local (n : ℕ) : Wire β → Prop
  | .gate j => j < n
  | _ => True

/-- Replace a wire that names a gate beyond the first `n` by the constant `false`, which is the
value it reads after `n` gates. -/
def Wire.san (n : ℕ) : Wire β → Wire β
  | .gate j => if j < n then .gate j else .const false
  | w => w

theorem Wire.local_san (n : ℕ) (w : Wire β) : (w.san n).Local n := by
  cases w with
  | gate j => by_cases h : j < n <;> simp [Wire.san, Wire.Local, h]
  | _ => simp [Wire.san, Wire.Local]

theorem Wire.eval_san (x : β → Bool) (acc : List Bool) (w : Wire β) :
    (w.san acc.length).eval x acc = w.eval x acc := by
  cases w with
  | gate j =>
    by_cases h : j < acc.length
    · simp [Wire.san, h]
    · simp [Wire.san, h, Wire.eval]
  | _ => simp [Wire.san]

theorem Wire.eval_local (x : β → Bool) (acc W : List Bool) (w : Wire β)
    (h : w.Local acc.length) : w.eval x (acc ++ W) = w.eval x acc := by
  cases w with
  | gate j =>
    show (acc ++ W).getD j false = acc.getD j false
    exact List.getD_append _ _ _ _ h
  | _ => simp [Wire.eval]

theorem Wire.eval_rw (x : β → Bool) (acc W : List Bool) (σ : α → Wire β)
    (hσ : ∀ a, (σ a).Local acc.length) (w : Wire α) :
    (w.rw acc.length σ).eval x (acc ++ W) = w.eval (fun a => (σ a).eval x acc) W := by
  cases w with
  | input a =>
    simp only [Wire.rw]
    exact Wire.eval_local _ _ _ _ (hσ a)
  | const b => simp [Wire.rw, Wire.eval]
  | gate i =>
    simp only [Wire.rw, Wire.eval]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp

theorem Gate.eval_rw (x : β → Bool) (acc W : List Bool) (σ : α → Wire β)
    (hσ : ∀ a, (σ a).Local acc.length) (g : Gate α) :
    (g.rw acc.length σ).eval x (acc ++ W) = g.eval (fun a => (σ a).eval x acc) W := by
  cases g <;> simp [Gate.rw, Gate.eval, Wire.eval_rw x acc W σ hσ]

theorem evalFrom_rw (x : β → Bool) (acc W : List Bool) (σ : α → Wire β)
    (hσ : ∀ a, (σ a).Local acc.length) (gs : List (Gate α)) :
    evalFrom x (acc ++ W) (gs.map (Gate.rw acc.length σ)) =
      acc ++ evalFrom (fun a => (σ a).eval x acc) W gs := by
  induction gs generalizing W with
  | nil => simp [evalFrom]
  | cons g gs ih =>
    simp only [List.map_cons, evalFrom, List.foldl_cons] at ih ⊢
    rw [Gate.eval_rw x acc W σ hσ, List.append_assoc, ih]

/-! ### Multi-output circuits -/

/-- A Boolean circuit with inputs indexed by `α` and outputs indexed by `γ`. -/
structure MCircuit (α γ : Type) where
  gates : List (Gate α)
  out : γ → Wire α

namespace MCircuit

/-- The number of gates. -/
def size (C : MCircuit α γ) : ℕ := C.gates.length

/-- The value of output `c` on input `x`. -/
def eval (C : MCircuit α γ) (x : α → Bool) (c : γ) : Bool :=
  (C.out c).eval x (evalGates x C.gates)

/-- The single-output circuit of output `c`. -/
def toCircuit (C : MCircuit α γ) (c : γ) : Circuit α := ⟨C.gates, C.out c⟩

theorem toCircuit_eval (C : MCircuit α γ) (c : γ) (x : α → Bool) :
    (C.toCircuit c).eval x = C.eval x c := rfl

theorem toCircuit_size (C : MCircuit α γ) (c : γ) : (C.toCircuit c).size = C.size := rfl

/-- A single-output circuit as a circuit with one output. -/
def ofCircuit (C : Circuit α) : MCircuit α Unit := ⟨C.gates, fun _ => C.output⟩

theorem ofCircuit_eval (C : Circuit α) (x : α → Bool) (u : Unit) :
    (ofCircuit C).eval x u = C.eval x := rfl

theorem ofCircuit_size (C : Circuit α) : (ofCircuit C).size = C.size := rfl

/-- A circuit without gates whose outputs are the wires `w`: inputs and constants. -/
def wires (w : γ → Wire α) : MCircuit α γ := ⟨[], w⟩

theorem wires_eval (w : γ → Wire α) (x : α → Bool) (c : γ) :
    (wires w).eval x c = (w c).eval x [] := rfl

theorem wires_size (w : γ → Wire α) : (wires w).size = 0 := rfl

/-- A circuit with the single gate `g`. -/
def gate1 (g : Gate α) : MCircuit α Unit := ⟨[g], fun _ => .gate 0⟩

theorem gate1_eval (g : Gate α) (x : α → Bool) (u : Unit) :
    (gate1 g).eval x u = g.eval x [] := by
  simp [gate1, eval, evalGates, Wire.eval]

theorem gate1_size (g : Gate α) : (gate1 g).size = 1 := rfl

/-- Rename the outputs: output `c'` of the new circuit is output `g c'` of `C`. -/
def mapOut (g : δ → γ) (C : MCircuit α γ) : MCircuit α δ := ⟨C.gates, C.out ∘ g⟩

theorem mapOut_eval (g : δ → γ) (C : MCircuit α γ) (x : α → Bool) (c : δ) :
    (C.mapOut g).eval x c = C.eval x (g c) := rfl

theorem mapOut_size (g : δ → γ) (C : MCircuit α γ) : (C.mapOut g).size = C.size := rfl

/-- Rename the inputs: input `a` of `C` reads input `f a` of the new circuit. -/
def mapIn (f : α → β) (C : MCircuit α γ) : MCircuit β γ :=
  ⟨C.gates.map (Gate.rw 0 (fun a => .input (f a))), fun c => (C.out c).rw 0 (fun a => .input (f a))⟩

theorem mapIn_eval (f : α → β) (C : MCircuit α γ) (x : β → Bool) (c : γ) :
    (C.mapIn f).eval x c = C.eval (x ∘ f) c := by
  have hσ : ∀ a, (Wire.input (f a) : Wire β).Local ([] : List Bool).length :=
    fun _ => trivial
  have h := evalFrom_rw x [] [] (fun a => .input (f a)) hσ C.gates
  simp only [List.nil_append, List.length_nil] at h
  simp only [eval, mapIn, evalGates_eq]
  rw [h]
  have := Wire.eval_rw x [] (evalFrom (fun a => (Wire.input (f a) : Wire β).eval x []) [] C.gates)
    (fun a => .input (f a)) hσ (C.out c)
  simp only [List.nil_append, List.length_nil] at this
  rw [this]
  rfl

theorem mapIn_size (f : α → β) (C : MCircuit α γ) : (C.mapIn f).size = C.size := by
  simp [mapIn, size]

/-- The input renaming used by `extend`: `C` reads the inputs of `E` and the outputs of `E`. -/
def extendσ (E : MCircuit β α) : β ⊕ α → Wire β :=
  Sum.elim Wire.input (fun a => (E.out a).san E.gates.length)

/-- Place `C` after `E`. The inputs of `C` are the inputs of `E` (`Sum.inl`) and the outputs of
`E` (`Sum.inr`). The outputs are those of `E` (`Sum.inl`) and those of `C` (`Sum.inr`). -/
def extend (E : MCircuit β α) (C : MCircuit (β ⊕ α) γ) : MCircuit β (α ⊕ γ) where
  gates := E.gates ++ C.gates.map (Gate.rw E.gates.length (extendσ E))
  out := Sum.elim (fun a => (E.out a).san E.gates.length)
    (fun c => (C.out c).rw E.gates.length (extendσ E))

theorem extend_size (E : MCircuit β α) (C : MCircuit (β ⊕ α) γ) :
    (extend E C).size = E.size + C.size := by
  simp [extend, size]

theorem extend_eval (E : MCircuit β α) (C : MCircuit (β ⊕ α) γ) (x : β → Bool) :
    (extend E C).eval x =
      Sum.elim (E.eval x) (C.eval (Sum.elim x (E.eval x))) := by
  set V := evalGates x E.gates with hV
  have hlen : V.length = E.gates.length := length_evalGates x E.gates
  have hσ : ∀ s, (extendσ E s).Local V.length := by
    intro s
    cases s with
    | inl b => trivial
    | inr a => rw [hlen]; exact Wire.local_san _ _
  have hx : (fun s => (extendσ E s).eval x V) = Sum.elim x (E.eval x) := by
    funext s
    cases s with
    | inl b => rfl
    | inr a =>
      simp only [extendσ, Sum.elim_inr]
      rw [← hlen, Wire.eval_san]
      rfl
  have hgates : evalGates x (extend E C).gates = V ++ evalGates (Sum.elim x (E.eval x)) C.gates := by
    have key := evalFrom_rw x V [] _ hσ C.gates
    simp only [List.append_nil] at key
    simp only [extend, evalGates_eq, evalFrom_append]
    rw [← evalGates_eq, ← hV, ← hlen, key, hx]
  funext s
  cases s with
  | inl a =>
    simp only [eval, hgates, Sum.elim_inl]
    simp only [extend, Sum.elim_inl]
    rw [← hlen, Wire.eval_local _ _ _ _ (Wire.local_san _ _), Wire.eval_san]
  | inr c =>
    simp only [eval, hgates, Sum.elim_inr]
    simp only [extend, Sum.elim_inr]
    rw [← hlen, Wire.eval_rw x V _ _ hσ, hx]

/-- Composition: `C` reads the outputs of `E`. -/
def comp (C : MCircuit α γ) (E : MCircuit β α) : MCircuit β γ :=
  (extend E (C.mapIn Sum.inr)).mapOut Sum.inr

theorem comp_eval (C : MCircuit α γ) (E : MCircuit β α) (x : β → Bool) (c : γ) :
    (C.comp E).eval x c = C.eval (E.eval x) c := by
  simp only [comp, mapOut_eval, extend_eval, Sum.elim_inr, mapIn_eval]
  rfl

theorem comp_size (C : MCircuit α γ) (E : MCircuit β α) :
    (C.comp E).size = E.size + C.size := by
  simp [comp, mapOut_size, extend_size, mapIn_size]

/-- Single-output circuits `E a`, one for each `a` in the list `l`, side by side. Output `a` is
the output of `E a` (and `false` for `a` not in `l`). -/
def par [DecidableEq α] (E : α → MCircuit β Unit) : List α → MCircuit β α
  | [] => wires (fun _ => .const false)
  | a :: l =>
    (extend (E a) ((par E l).mapIn Sum.inl)).mapOut
      (fun b => if b = a then Sum.inl () else Sum.inr b)

theorem par_eval [DecidableEq α] (E : α → MCircuit β Unit) (l : List α) (x : β → Bool)
    (b : α) (hb : b ∈ l) : (par E l).eval x b = (E b).eval x () := by
  induction l with
  | nil => simp at hb
  | cons a l ih =>
    simp only [par, mapOut_eval, extend_eval]
    by_cases h : b = a
    · subst h
      simp
    · simp only [h, ite_false, Sum.elim_inr, mapIn_eval]
      exact ih (by simpa [h] using hb)

theorem par_size_le [DecidableEq α] (E : α → MCircuit β Unit) (l : List α) (B : ℕ)
    (hE : ∀ a, (E a).size ≤ B) : (par E l).size ≤ l.length * B := by
  induction l with
  | nil => simp [par, wires_size]
  | cons a l ih =>
    simp only [par, mapOut_size, extend_size, mapIn_size, List.length_cons]
    have := hE a
    nlinarith

/-- `par` over all elements of a finite type. -/
noncomputable def parAll [Fintype α] [DecidableEq α] (E : α → MCircuit β Unit) : MCircuit β α :=
  par E (Finset.univ : Finset α).toList

theorem parAll_eval [Fintype α] [DecidableEq α] (E : α → MCircuit β Unit) (x : β → Bool)
    (b : α) : (parAll E).eval x b = (E b).eval x () :=
  par_eval E _ x b (by simp)

theorem parAll_size_le [Fintype α] [DecidableEq α] (E : α → MCircuit β Unit) (B : ℕ)
    (hE : ∀ a, (E a).size ≤ B) : (parAll E).size ≤ Fintype.card α * B := by
  have := par_size_le E (Finset.univ : Finset α).toList B hE
  rw [Finset.length_toList, Finset.card_univ] at this
  exact this

end MCircuit

end NaturalProofs
end
end

/-! ## Source file `CobhamLean/Machine/Circuit/Form.lean` (module `CobhamLean.Machine.Circuit.Form`). -/

section
/-!
# Formulas and iterated circuits in the natural-proofs circuit model

Two combinators on top of the vendored multi-output circuits `NaturalProofs.MCircuit`:

* `BForm`: Boolean formulas over `{¬, ∧, ∨}` with their compilation `BForm.toMC` into a
  single-output circuit with exactly `BForm.size` gates (`toMC_eval`, `toMC_size`), finite
  disjunctions and conjunctions (`bigOr`, `bigAnd`), and families of formulas side by side
  (`formsMC`, through the vendored `MCircuit.parAll`);
* `iterMC`: `n` copies of a circuit from `α` to `α` placed one after another, computing
  the `n`-th iterate (`iterMC_eval`) with `n` times as many gates (`iterMC_size`).
-/

namespace PNP.Machine.Circuit

open NaturalProofs NaturalProofs.MCircuit

variable {α β : Type}

/-! ### Formulas -/

/-- Boolean formulas with variables indexed by `α`. -/
inductive BForm (α : Type) where
  | var (a : α)
  | const (b : Bool)
  | not (φ : BForm α)
  | and (φ ψ : BForm α)
  | or (φ ψ : BForm α)

namespace BForm

/-- The value of a formula. -/
def eval (x : α → Bool) : BForm α → Bool
  | var a => x a
  | const b => b
  | not φ => !(φ.eval x)
  | and φ ψ => φ.eval x && ψ.eval x
  | or φ ψ => φ.eval x || ψ.eval x

/-- The number of connectives. -/
def size : BForm α → ℕ
  | var _ => 0
  | const _ => 0
  | not φ => φ.size + 1
  | and φ ψ => φ.size + ψ.size + 1
  | or φ ψ => φ.size + ψ.size + 1

/-- Two single-output circuits side by side. -/
def pairMC (E F : MCircuit α Unit) : MCircuit α (Unit ⊕ Unit) := extend E (F.mapIn Sum.inl)

theorem pairMC_eval (E F : MCircuit α Unit) (x : α → Bool) :
    (pairMC E F).eval x = Sum.elim (E.eval x) (F.eval x) := by
  rw [pairMC, extend_eval]
  funext s
  cases s <;> simp [mapIn_eval]

theorem pairMC_size (E F : MCircuit α Unit) : (pairMC E F).size = E.size + F.size := by
  simp [pairMC, extend_size, mapIn_size]

/-- Compilation of a formula into a single-output circuit, one gate per connective. -/
def toMC : BForm α → MCircuit α Unit
  | var a => wires fun _ => .input a
  | const b => wires fun _ => .const b
  | not φ => (gate1 (.not (.input ()))).comp φ.toMC
  | and φ ψ => (gate1 (.and (.input (.inl ())) (.input (.inr ())))).comp (pairMC φ.toMC ψ.toMC)
  | or φ ψ => (gate1 (.or (.input (.inl ())) (.input (.inr ())))).comp (pairMC φ.toMC ψ.toMC)

@[simp] theorem toMC_eval (φ : BForm α) (x : α → Bool) (u : Unit) :
    φ.toMC.eval x u = φ.eval x := by
  induction φ with
  | var a => rfl
  | const b => rfl
  | not φ ih => simp [toMC, comp_eval, gate1_eval, Gate.eval, Wire.eval, ih, eval]
  | and φ ψ ihφ ihψ =>
    simp [toMC, comp_eval, gate1_eval, Gate.eval, Wire.eval, pairMC_eval, ihφ, ihψ, eval]
  | or φ ψ ihφ ihψ =>
    simp [toMC, comp_eval, gate1_eval, Gate.eval, Wire.eval, pairMC_eval, ihφ, ihψ, eval]

@[simp] theorem toMC_size (φ : BForm α) : φ.toMC.size = φ.size := by
  induction φ with
  | var a => rfl
  | const b => rfl
  | not φ ih => simp [toMC, comp_size, gate1_size, ih, size]
  | and φ ψ ihφ ihψ => simp [toMC, comp_size, gate1_size, pairMC_size, ihφ, ihψ, size]
  | or φ ψ ihφ ihψ => simp [toMC, comp_size, gate1_size, pairMC_size, ihφ, ihψ, size]

/-- The single-output circuit of a formula. -/
def toCircuit (φ : BForm α) : Circuit α := φ.toMC.toCircuit ()

@[simp] theorem toCircuit_eval (φ : BForm α) (x : α → Bool) : φ.toCircuit.eval x = φ.eval x :=
  toMC_eval φ x ()

@[simp] theorem toCircuit_size (φ : BForm α) : φ.toCircuit.size = φ.size := toMC_size φ

/-- The disjunction of a list of formulas. -/
def bigOr : List (BForm α) → BForm α
  | [] => const false
  | φ :: l => or φ (bigOr l)

/-- The conjunction of a list of formulas. -/
def bigAnd : List (BForm α) → BForm α
  | [] => const true
  | φ :: l => and φ (bigAnd l)

@[simp] theorem eval_bigOr (x : α → Bool) (l : List (BForm α)) :
    (bigOr l).eval x = l.any (eval x) := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp [bigOr, eval, ih]

@[simp] theorem eval_bigAnd (x : α → Bool) (l : List (BForm α)) :
    (bigAnd l).eval x = l.all (eval x) := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp [bigAnd, eval, ih]

theorem size_bigOr_le (l : List (BForm α)) (B : ℕ) (h : ∀ φ ∈ l, φ.size ≤ B) :
    (bigOr l).size ≤ l.length * (B + 1) := by
  induction l with
  | nil => simp [bigOr, size]
  | cons φ l ih =>
    have h1 := h φ List.mem_cons_self
    have h2 := ih fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ)
    simp only [bigOr, size, List.length_cons]
    nlinarith

theorem size_bigAnd_le (l : List (BForm α)) (B : ℕ) (h : ∀ φ ∈ l, φ.size ≤ B) :
    (bigAnd l).size ≤ l.length * (B + 1) := by
  induction l with
  | nil => simp [bigAnd, size]
  | cons φ l ih =>
    have h1 := h φ List.mem_cons_self
    have h2 := ih fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ)
    simp only [bigAnd, size, List.length_cons]
    nlinarith

end BForm

/-! ### Families of formulas -/

/-- The formulas `φ b`, one per element `b` of a finite type, side by side. -/
noncomputable def formsMC [Fintype β] [DecidableEq β] (φ : β → BForm α) : MCircuit α β :=
  parAll fun b => (φ b).toMC

@[simp] theorem formsMC_eval [Fintype β] [DecidableEq β] (φ : β → BForm α) (x : α → Bool)
    (b : β) : (formsMC φ).eval x b = (φ b).eval x := by
  simp [formsMC, parAll_eval]

theorem formsMC_size_le [Fintype β] [DecidableEq β] (φ : β → BForm α) (B : ℕ)
    (h : ∀ b, (φ b).size ≤ B) : (formsMC φ).size ≤ Fintype.card β * B :=
  parAll_size_le _ B fun b => by simpa using h b

/-! ### Iterated circuits -/

/-- `n` copies of `C` one after another. -/
def iterMC (C : MCircuit α α) : ℕ → MCircuit α α
  | 0 => wires Wire.input
  | n + 1 => (iterMC C n).comp C

theorem iterMC_eval (C : MCircuit α α) (n : ℕ) (x : α → Bool) :
    (iterMC C n).eval x = (C.eval)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    funext a
    simp only [iterMC, comp_eval, ih, Function.iterate_succ_apply]

theorem iterMC_size (C : MCircuit α α) (n : ℕ) : (iterMC C n).size = n * C.size := by
  induction n with
  | zero => simp [iterMC, wires_size]
  | succ n ih => simp only [iterMC, comp_size, ih]; ring

end PNP.Machine.Circuit
end

/-! ## Source file `CobhamLean/Machine/Circuit/Tableau.lean` (module `CobhamLean.Machine.Circuit.Tableau`). -/

section
/-!
# Polynomial-time machines have polynomial-size circuits

For the vendored single-tape machines (`Complexity.Machine`), a polynomial-time map
`f` (`Complexity.PolyTime f`) restricted to inputs of length `n` has, for each output position
`j`, a circuit in the natural-proofs model (`NaturalProofs.Circuit (Fin n)`) with at most
`n ^ c + c` gates computing the bit `(f x).getD j false` (`polyTime_in_ppoly`); the same holds
for the output-length bits `j < |f x|` (`polyTime_length_in_ppoly`).

The circuit is the tableau of the computation, built on the vendored Cook–Levin rows:

* a row (`FiniteRows.encode`) is fed to circuits in one-hot form (`oneHot`);
* each cell of the successor row is a decision tree over the row
  (`FiniteRows.eval_transitionTree`, at most three queries), compiled to a formula
  (`treeForm`, `treeForm_eval`, `treeForm_size_le`); all cells side by side form the step
  circuit `stepMC`;
* `T` step circuits one after another (`iterMC`) compute the windowed run
  `boundedRun`, which agrees with the machine (`evolveWindow_start_equivalent`);
* the input row (`initForm`) and the output bit (`outForm`, through `bits_getD`) are
  formulas of size at most one gate per cell and two gates per output position.
-/

namespace PNP.Machine.Circuit

open NaturalProofs NaturalProofs.MCircuit Complexity Complexity.FiniteRows
  Complexity.LocalConstraint

/-! ### One-hot rows and decision trees -/

/-- The one-hot bits of a valuation: bit `(s, v)` says that slot `s` has value `v`. -/
def oneHot {m d : ℕ} (r : Fin m → Fin (d + 1)) : Fin m × Fin (d + 1) → Bool :=
  fun p => decide (r p.1 = p.2)

/-- The formula "the tree `t` evaluates to `u`" over one-hot inputs. -/
def treeForm {m d : ℕ} : Tree m d → Fin (d + 1) → BForm (Fin m × Fin (d + 1))
  | .value v, u => .const (decide (v = u))
  | .query s br, u => BForm.bigOr ((List.finRange (d + 1)).map fun v =>
      BForm.and (.var (s, v)) (treeForm (br v) u))

theorem treeForm_eval {m d : ℕ} (r : Fin m → Fin (d + 1)) (t : Tree m d) (u : Fin (d + 1)) :
    (treeForm t u).eval (oneHot r) = decide (t.eval r = u) := by
  induction t with
  | value v => rfl
  | query s br ih =>
    simp only [treeForm, BForm.eval_bigOr, Tree.eval]
    rw [Bool.eq_iff_iff]
    simp only [List.any_map, List.any_eq_true, List.mem_finRange, true_and, Function.comp,
      BForm.eval, ih, oneHot, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨v, rfl, h⟩
      exact decide_eq_true h
    · intro h
      exact ⟨r s, rfl, of_decide_eq_true h⟩

/-- The size bound of `treeForm` for trees with at most `q` queries on every branch. -/
def treeBound (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => (d + 1) * (treeBound d q + 2)

theorem treeForm_size_le {m d : ℕ} : ∀ (q : ℕ) (t : Tree m d) (u : Fin (d + 1)),
    QueriesAtMost q t → (treeForm t u).size ≤ treeBound d q
  | _, .value v, u, _ => by simp [treeForm, BForm.size]
  | 0, .query _ _, _, h => False.elim h
  | q + 1, .query s br, u, h => by
    have hb := BForm.size_bigOr_le ((List.finRange (d + 1)).map fun v =>
      BForm.and (.var (s, v)) (treeForm (br v) u)) (treeBound d q + 1) (by
        intro φ hφ
        simp only [List.mem_map, List.mem_finRange, true_and] at hφ
        obtain ⟨v, rfl⟩ := hφ
        have := treeForm_size_le q (br v) u (h v)
        simp only [BForm.size]
        omega)
    simp only [List.length_map, List.length_finRange] at hb
    simp only [treeForm, treeBound]
    exact hb

/-! ### The step circuit -/

variable (M : Machine)

/-- The circuit of one tableau step: every cell of the successor row from its tree. -/
noncomputable def stepMC (w : ℕ) (hw : 0 < w) :
    MCircuit (Slot w × Value M) (Slot w × Value M) :=
  formsMC fun p => treeForm (transitionTree M w hw p.1) p.2

theorem stepMC_eval (w : ℕ) (hw : 0 < w) (s : Status M)
    (hl : s.tape.left.length ≤ w) (hr : s.tape.right.length ≤ w) :
    (stepMC M w hw).eval (oneHot (encode M w s)) = oneHot (encode M w (tickWindow M w s)) := by
  funext p
  simp only [stepMC, formsMC_eval, treeForm_eval]
  rw [eval_transitionTree M w hw s p.1 hl hr]
  rfl

theorem stepMC_size_le (w : ℕ) (hw : 0 < w) :
    (stepMC M w hw).size ≤ (2 * w + 1) * (M.states + 4) * treeBound (M.states + 3) 3 := by
  have h := formsMC_size_le (fun p : Slot w × Value M => treeForm (transitionTree M w hw p.1) p.2)
    (treeBound (M.states + 3) 3)
    (fun p => treeForm_size_le 3 _ _ (transitionTree_queries M w hw p.1))
  unfold stepMC
  simpa [Fintype.card_prod, Fintype.card_fin] using h

theorem evolveWindow_eq_iterate (w n : ℕ) (s : Status M) :
    evolveWindow M w n s = (tickWindow M w)^[n] s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (tickWindow M w s)

theorem tickWindow_lengths (w : ℕ) (s : Status M) :
    (tickWindow M w s).tape.left.length = w ∧ (tickWindow M w s).tape.right.length = w := by
  simp [tickWindow]

/-- `n` step circuits compute `n` rounds of the windowed run. -/
theorem iterMC_stepMC_eval (w : ℕ) (hw : 0 < w) (n : ℕ) (s : Status M)
    (hl : s.tape.left.length ≤ w) (hr : s.tape.right.length ≤ w) :
    (iterMC (stepMC M w hw) n).eval (oneHot (encode M w s)) =
      oneHot (encode M w (evolveWindow M w n s)) := by
  rw [iterMC_eval, evolveWindow_eq_iterate]
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h1, h2⟩ := tickWindow_lengths M w s
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, stepMC_eval M w hw s hl hr,
      ih _ h1.le h2.le]

/-! ### The input row -/

/-- The formula of input-row bit `p` on the input bits `x : Fin n → Bool`. -/
def initForm (n w : ℕ) (p : Slot w × Value M) : BForm (Fin n) :=
  match coordinate w p.1 with
  | .state => .const (decide (controlValue M (.running M.start) = p.2))
  | .left _ => .const (decide (symbolValue M .blank = p.2))
  | .right i =>
    if h : i.val < n then
      (if symbolValue M (.bit true) = p.2 then .var ⟨i.val, h⟩
        else if symbolValue M (.bit false) = p.2 then .not (.var ⟨i.val, h⟩)
        else .const false)
    else .const (decide (symbolValue M .blank = p.2))

theorem initForm_size_le (n w : ℕ) (p : Slot w × Value M) : (initForm M n w p).size ≤ 1 := by
  unfold initForm
  split
  · simp [BForm.size]
  · simp [BForm.size]
  · split
    · split
      · simp [BForm.size]
      · split <;> simp [BForm.size]
    · simp [BForm.size]

theorem symbolValue_bit_ne (b : Bool) : symbolValue M (.bit b) ≠ symbolValue M (.bit !b) := by
  intro h
  have := symbolValue_injective M h
  cases b <;> simp_all

theorem initForm_eval (n w : ℕ) (x : Fin n → Bool) :
    (fun p => (initForm M n w p).eval x) =
      oneHot (encode M w ((Status.running (initial M (List.ofFn x))).window w)) := by
  funext p
  obtain ⟨sl, v⟩ := p
  rw [encode_window]
  simp only [oneHot, encode]
  rcases slot_cases sl with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have hc : coordinate w (stateSlot w) = .state := coordinate_slot (width := w) .state
    simp [initForm, hc, encodeCell, FiniteRows.control, BForm.eval, initial]
  · have hc : coordinate w (leftSlot w i) = .left i := coordinate_slot (width := w) (.left i)
    simp [initForm, hc, encodeCell, BForm.eval, Status.tape, initial, Tape.ofInput]
  · have hc : coordinate w (rightSlot w i) = .right i := coordinate_slot (width := w) (.right i)
    simp only [initForm, hc, encodeCell, Status.tape, initial, Tape.ofInput]
    by_cases hi : i.val < n
    · have hg : ((List.ofFn x).map Symbol.bit).getD i.val .blank = .bit (x ⟨i.val, hi⟩) := by
        simp [List.getD, hi]
      simp only [hg, hi, ↓reduceDIte]
      cases hx : x ⟨i.val, hi⟩
      · have hne := symbolValue_bit_ne M false
        by_cases h1 : symbolValue M (.bit true) = v
        · subst h1; simp_all [BForm.eval]
        · by_cases h2 : symbolValue M (.bit false) = v
          · subst h2; simp_all [BForm.eval]
          · simp_all [BForm.eval]
      · by_cases h1 : symbolValue M (.bit true) = v
        · subst h1; simp_all [BForm.eval]
        · by_cases h2 : symbolValue M (.bit false) = v
          · subst h2
            have hne := symbolValue_bit_ne M false
            simp_all [BForm.eval]
          · simp_all [BForm.eval]
    · have hg : ((List.ofFn x).map Symbol.bit).getD i.val .blank = .blank := by
        simp [List.getD, hi]
      simp only [hg, hi, ↓reduceDIte]
      simp [BForm.eval]

/-! ### The output bits -/

/-- Whether a symbol is a bit. -/
def isBitSym : Symbol → Bool
  | .bit _ => true
  | _ => false

theorem bits_getD (xs : List Symbol) (j : ℕ) :
    (Tape.bits xs).getD j false =
      ((List.range j).all (fun i => isBitSym (xs.getD i .blank)) &&
        decide (xs.getD j .blank = .bit true)) := by
  induction xs generalizing j with
  | nil => simp [Tape.bits]
  | cons a xs ih =>
    cases a with
    | blank => cases j <;> simp [Tape.bits, List.range_succ_eq_map, isBitSym]
    | sep => cases j <;> simp [Tape.bits, List.range_succ_eq_map, isBitSym]
    | bit b =>
      cases j with
      | zero => cases b <;> simp [Tape.bits]
      | succ j =>
        simp only [Tape.bits, List.getD_cons_succ, ih, List.range_succ_eq_map, List.all_cons,
          List.all_map, Function.comp_def, List.getD_cons_zero, isBitSym, Bool.true_and,
          List.getD_cons_succ]

theorem bits_length_lt_iff (xs : List Symbol) (j : ℕ) :
    j < (Tape.bits xs).length ↔
      ((List.range (j + 1)).all (fun i => isBitSym (xs.getD i .blank))) = true := by
  induction xs generalizing j with
  | nil => simp [Tape.bits, List.range_succ_eq_map, isBitSym]
  | cons a xs ih =>
    cases a with
    | blank => simp [Tape.bits, List.range_succ_eq_map, isBitSym]
    | sep => simp [Tape.bits, List.range_succ_eq_map, isBitSym]
    | bit b =>
      cases j with
      | zero => simp [Tape.bits, List.range_succ_eq_map, isBitSym]
      | succ j =>
        rw [List.range_succ_eq_map]
        simp only [Tape.bits, List.length_cons, List.all_cons, List.all_map, Function.comp_def,
          List.getD_cons_zero, List.getD_cons_succ]
        rw [show isBitSym (.bit b) = true from rfl, Bool.true_and, ← ih j]
        omega

/-- The one-hot test "right cell `i` holds a bit". -/
def isBitForm (w : ℕ) (i : Fin w) : BForm (Slot w × Value M) :=
  .or (.var (rightSlot w i, symbolValue M (.bit false)))
    (.var (rightSlot w i, symbolValue M (.bit true)))

theorem isBitForm_eval (w : ℕ) (s : Status M) (i : Fin w) :
    (isBitForm M w i).eval (oneHot (encode M w s)) = isBitSym (s.tape.right.getD i.val .blank) := by
  simp only [isBitForm, BForm.eval, oneHot, encode_right]
  cases h : s.tape.right.getD i.val .blank with
  | blank => simp [symbolValue, isBitSym]
  | sep => simp [symbolValue, isBitSym]
  | bit b => cases b <;> simp [symbolValue, isBitSym]

/-- The formula of output bit `j` on the final row. -/
def outForm (w j : ℕ) : BForm (Slot w × Value M) :=
  if h : j < w then
    .and (BForm.bigAnd ((List.finRange j).map fun i => isBitForm M w ⟨i.val, by omega⟩))
      (.var (rightSlot w ⟨j, h⟩, symbolValue M (.bit true)))
  else .const false

/-- The formula of output-length bit `j` (`j < |output|`) on the final row. -/
def lenForm (w j : ℕ) : BForm (Slot w × Value M) :=
  if h : j < w then
    BForm.bigAnd ((List.finRange (j + 1)).map fun i => isBitForm M w ⟨i.val, by omega⟩)
  else .const false

theorem outForm_size_le (w j : ℕ) : (outForm M w j).size ≤ 2 * w + 1 := by
  unfold outForm
  split
  · rename_i h
    have hb := BForm.size_bigAnd_le ((List.finRange j).map fun i => isBitForm M w ⟨i.val, by omega⟩)
      1 (by
        intro φ hφ
        simp only [List.mem_map, List.mem_finRange, true_and] at hφ
        obtain ⟨i, rfl⟩ := hφ
        simp [isBitForm, BForm.size])
    simp only [List.length_map, List.length_finRange] at hb
    simp only [BForm.size]
    omega
  · simp [BForm.size]

theorem lenForm_size_le (w j : ℕ) : (lenForm M w j).size ≤ 2 * w + 1 := by
  unfold lenForm
  split
  · rename_i h
    have hb := BForm.size_bigAnd_le
      ((List.finRange (j + 1)).map fun i => isBitForm M w ⟨i.val, by omega⟩) 1 (by
        intro φ hφ
        simp only [List.mem_map, List.mem_finRange, true_and] at hφ
        obtain ⟨i, rfl⟩ := hφ
        simp [isBitForm, BForm.size])
    simp only [List.length_map, List.length_finRange] at hb
    omega
  · simp [BForm.size]

theorem all_finRange_eq_all_range (j w : ℕ) (hj : j ≤ w) (p : ℕ → Bool) :
    ((List.finRange j).map fun i : Fin j => (⟨i.val, by omega⟩ : Fin w)).all (fun i => p i.val) =
      (List.range j).all p := by
  rw [List.all_map]
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true, List.mem_range]
  constructor
  · intro h i hi
    exact h ⟨i, hi⟩
  · intro h i
    exact h i.val i.isLt

theorem outForm_eval (w j : ℕ) (s : Status M) (hr : s.tape.right.length = w) :
    (outForm M w j).eval (oneHot (encode M w s)) = (s.tape.output).getD j false := by
  unfold outForm
  split
  · rename_i h
    simp only [BForm.eval, BForm.eval_bigAnd, Tape.output, bits_getD]
    congr 1
    · have := all_finRange_eq_all_range j w h.le (fun i => isBitSym (s.tape.right.getD i .blank))
      rw [List.all_map] at this ⊢
      rw [← this]
      simp only [Function.comp_def, isBitForm_eval]
    · simp only [oneHot, encode_right]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      exact ⟨fun h => symbolValue_injective M h, fun h => by rw [h]⟩
  · rename_i h
    have hl := Tape.bits_length_le s.tape.right
    simp only [BForm.eval, Tape.output]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

theorem lenForm_eval (w j : ℕ) (s : Status M) (hr : s.tape.right.length = w) :
    (lenForm M w j).eval (oneHot (encode M w s)) = decide (j < (s.tape.output).length) := by
  unfold lenForm
  split
  · rename_i h
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Tape.output, bits_length_lt_iff]
    simp only [BForm.eval_bigAnd]
    have := all_finRange_eq_all_range (j + 1) w h (fun i => isBitSym (s.tape.right.getD i .blank))
    rw [List.all_map] at this
    rw [← this]
    simp only [List.all_map, Function.comp_def, isBitForm_eval]
  · rename_i h
    have hl := Tape.bits_length_le s.tape.right
    have hn : ¬ j < (s.tape.output).length := by simp only [Tape.output]; omega
    simp only [BForm.eval]
    exact (decide_eq_false hn).symm

end PNP.Machine.Circuit
end

/-! ## Source file `CobhamLean/Machine/Circuit/PPoly.lean` (module `CobhamLean.Machine.Circuit.PPoly`). -/

section
/-!
# `PolyTime ⊆ P/poly` in the natural-proofs circuit model

The tableau circuit `tableauMC M n T` (input row, then `T` step circuits) computes the
windowed run `boundedRun M w T x` of width `w = n + 2 T + 1` on every input `x` of length
`n` (`tableauMC_eval`). When the machine accepts within `T` steps, the output of the windowed
run is the output of the machine (`output_boundedRun`). Reading one output bit (`outForm`)
or one output-length bit (`lenForm`) gives the main results:

* `polyTime_in_ppoly`: for `PolyTime f` there is `c` with, for every `n` and `j`, a circuit
  `D : NaturalProofs.Circuit (Fin n)` of size `≤ n ^ c + c` computing
  `x ↦ (f (List.ofFn x)).getD j false`; this is the shape of `NaturalProofs.GenInPPoly`;
* `polyTime_length_in_ppoly`: the same for `x ↦ decide (j < (f (List.ofFn x)).length)`.
-/

namespace PNP.Machine.Circuit

open NaturalProofs NaturalProofs.MCircuit Complexity Complexity.FiniteRows

variable (M : Machine)

/-- The tableau circuit on inputs of length `n` with `T` rows after the input row. -/
noncomputable def tableauMC (n T : ℕ) : MCircuit (Fin n) (Slot (n + 2 * T + 1) × Value M) :=
  (iterMC (stepMC M (n + 2 * T + 1) (by omega)) T).comp (formsMC (initForm M n (n + 2 * T + 1)))

theorem tableauMC_eval (n T : ℕ) (x : Fin n → Bool) :
    (tableauMC M n T).eval x =
      oneHot (encode M (n + 2 * T + 1) (boundedRun M (n + 2 * T + 1) T (List.ofFn x))) := by
  have hin : (formsMC (initForm M n (n + 2 * T + 1))).eval x =
      oneHot (encode M (n + 2 * T + 1)
        ((Status.running (initial M (List.ofFn x))).window (n + 2 * T + 1))) := by
    rw [← initForm_eval]
    funext p
    exact formsMC_eval _ x p
  funext p
  rw [tableauMC, comp_eval, hin, iterMC_stepMC_eval]
  · rfl
  · simp
  · simp

theorem tableauMC_size_le (n T : ℕ) :
    (tableauMC M n T).size ≤ (2 * (n + 2 * T + 1) + 1) * (M.states + 4) +
      T * ((2 * (n + 2 * T + 1) + 1) * (M.states + 4) * treeBound (M.states + 3) 3) := by
  have h1 := formsMC_size_le (initForm M n (n + 2 * T + 1)) 1 (initForm_size_le M n _)
  have h2 := stepMC_size_le M (n + 2 * T + 1) (by omega)
  simp only [Fintype.card_prod, Fintype.card_fin, mul_one] at h1
  rw [tableauMC, comp_size, iterMC_size]
  have := Nat.mul_le_mul_left T h2
  omega

/-- When `M` halts within `T` steps, the windowed run has the machine's output. -/
theorem output_boundedRun {T time w : ℕ} {input : List Bool} {b : Bool} {tape : Tape}
    (htime : time ≤ T) (hrun : runInput M time input = some (b, tape))
    (hw : input.length + 2 * T ≤ w) :
    (boundedRun M w T input).tape.output = tape.output := by
  have h1 : evolve M time (.running (initial M input)) = .halted b tape :=
    (evolve_running_halted_iff M time _ b tape).mpr hrun
  have h2 : evolve M T (.running (initial M input)) = .halted b tape := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htime
    rw [evolve_add, h1, evolve_halted]
  have h := evolveWindow_start_equivalent M w T (.running (initial M input))
    (by simpa only [Status.tape, initial, Tape.size_ofInput] using hw)
  rw [h2] at h
  exact h.tape.output

/-! ### Polynomial bounds -/

theorem exists_pow_bound (A E : ℕ) : ∃ c, ∀ n, A * (n + 1) ^ E ≤ n ^ c + c := by
  refine ⟨A * 2 ^ E + A + 2 * E, fun n => ?_⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : (n + 1) ^ E ≤ 2 ^ E := Nat.pow_le_pow_left (by omega) E
    have := Nat.mul_le_mul_left A this
    omega
  · have hA : A * 2 ^ E ≤ n ^ (A + E) :=
      calc A * 2 ^ E ≤ 2 ^ A * 2 ^ E := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
        _ = 2 ^ (A + E) := (pow_add 2 A E).symm
        _ ≤ n ^ (A + E) := Nat.pow_le_pow_left hn _
    calc A * (n + 1) ^ E ≤ A * (2 * n) ^ E := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) E)
      _ = (A * 2 ^ E) * n ^ E := by rw [mul_pow]; ring
      _ ≤ n ^ (A + E) * n ^ E := Nat.mul_le_mul_right _ hA
      _ = n ^ (A + 2 * E) := by rw [← pow_add]; ring_nf
      _ ≤ n ^ (A * 2 ^ E + A + 2 * E) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := Nat.le_add_right _ _

/-- A circuit on the final row of size at most `2 w + 1`, composed with the tableau, has
polynomial size. -/
theorem exists_size_bound (a e : ℕ) : ∃ c, ∀ n, ∀ R : ℕ, R ≤ 2 * (n + 2 * powerBound a e n + 1) + 1 →
    R + ((2 * (n + 2 * powerBound a e n + 1) + 1) * (M.states + 4) +
      powerBound a e n * ((2 * (n + 2 * powerBound a e n + 1) + 1) * (M.states + 4) *
        treeBound (M.states + 3) 3)) ≤ n ^ c + c := by
  set K := M.states + 4
  set S := treeBound (M.states + 3) 3
  obtain ⟨c, hc⟩ := exists_pow_bound ((4 * a + 3) * (1 + K + a * K * S)) (2 * (e + 1))
  refine ⟨c, fun n R hR => le_trans ?_ (hc n)⟩
  set P := (n + 1) ^ (e + 1)
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hnP : n + 1 ≤ P := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  have hT : powerBound a e n ≤ a * P := by
    rw [powerBound_eq]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by omega) (by omega))
  set T := powerBound a e n
  set Q := 2 * (n + 2 * T + 1) + 1
  have hQ : Q ≤ (4 * a + 3) * P := by
    simp only [Q]
    nlinarith
  have hPP : (n + 1) ^ (2 * (e + 1)) = P * P := by rw [← pow_add]; ring_nf
  rw [hPP]
  calc R + (Q * K + T * (Q * K * S)) ≤ Q * (1 + K + T * K * S) := by nlinarith
    _ ≤ ((4 * a + 3) * P) * (1 + K + (a * P) * K * S) := by gcongr
    _ ≤ ((4 * a + 3) * P) * ((1 + K + a * K * S) * P) := by
        gcongr
        nlinarith [Nat.zero_le (a * K * S)]
    _ = (4 * a + 3) * (1 + K + a * K * S) * (P * P) := by ring

/-! ### Main results -/

/-- **Polynomial-time maps are in `P/poly`**, bit by bit: for every output position `j`, the
`j`-th output bit on inputs of length `n` has a circuit with at most `n ^ c + c` gates. -/
theorem polyTime_in_ppoly {f : Word → Word} (hf : PolyTime f) :
    ∃ c : ℕ, ∀ (n j : ℕ), ∃ D : Circuit (Fin n),
      D.size ≤ n ^ c + c ∧ ∀ x, D.eval x = (f (List.ofFn x)).getD j false := by
  obtain ⟨M, a, e, hM⟩ := hf
  obtain ⟨c, hc⟩ := exists_size_bound M a e
  refine ⟨c, fun n j => ?_⟩
  have hcn := hc n
  set T := powerBound a e n
  set w := n + 2 * T + 1
  refine ⟨((outForm M w j).toMC.comp (tableauMC M n T)).toCircuit (), ?_, fun x => ?_⟩
  · rw [toCircuit_size, comp_size, BForm.toMC_size]
    have : (tableauMC M n T).size ≤ (2 * w + 1) * (M.states + 4) +
        T * ((2 * w + 1) * (M.states + 4) * treeBound (M.states + 3) 3) :=
      tableauMC_size_le M n T
    have := hcn _ (outForm_size_le M w j)
    omega
  · rw [toCircuit_eval, comp_eval, tableauMC_eval, BForm.toMC_eval,
      outForm_eval M w j _ (boundedRun_lengths M w T _).2]
    obtain ⟨time, tape, htime, hrun, hout⟩ := hM (List.ofFn x)
    rw [List.length_ofFn] at htime
    rw [output_boundedRun M htime hrun (by simp only [List.length_ofFn, w, T]; omega), hout]

/-- **Output lengths of polynomial-time maps are in `P/poly`**: for every `j`, the bit
`j < |f x|` on inputs of length `n` has a circuit with at most `n ^ c + c` gates. -/
theorem polyTime_length_in_ppoly {f : Word → Word} (hf : PolyTime f) :
    ∃ c : ℕ, ∀ (n j : ℕ), ∃ D : Circuit (Fin n),
      D.size ≤ n ^ c + c ∧ ∀ x, D.eval x = decide (j < (f (List.ofFn x)).length) := by
  obtain ⟨M, a, e, hM⟩ := hf
  obtain ⟨c, hc⟩ := exists_size_bound M a e
  refine ⟨c, fun n j => ?_⟩
  have hcn := hc n
  set T := powerBound a e n
  set w := n + 2 * T + 1
  refine ⟨((lenForm M w j).toMC.comp (tableauMC M n T)).toCircuit (), ?_, fun x => ?_⟩
  · rw [toCircuit_size, comp_size, BForm.toMC_size]
    have : (tableauMC M n T).size ≤ (2 * w + 1) * (M.states + 4) +
        T * ((2 * w + 1) * (M.states + 4) * treeBound (M.states + 3) 3) :=
      tableauMC_size_le M n T
    have := hcn _ (lenForm_size_le M w j)
    omega
  · rw [toCircuit_eval, comp_eval, tableauMC_eval, BForm.toMC_eval,
      lenForm_eval M w j _ (boundedRun_lengths M w T _).2]
    obtain ⟨time, tape, htime, hrun, hout⟩ := hM (List.ofFn x)
    rw [List.length_ofFn] at htime
    rw [output_boundedRun M htime hrun (by simp only [List.length_ofFn, w, T]; omega), hout]

end PNP.Machine.Circuit
end

/-! ## Source file `CobhamLean/Vendor/NaturalProofs/Prob.lean` (module `CobhamLean.Vendor.NaturalProofs.Prob`). -/

/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal; see LICENSE.
Copied from zzyzek/NaturalProof-Lean, commit 8c1df29730a2f34d3513b693a5bac5d33abe1520,
file NaturalProofs/Prob.lean, released under CC0 1.0 Universal; see
licenses/LICENSE-NaturalProof-Lean-CC0. Changes: import paths renamed from
`NaturalProofs.*` to `CobhamLean.Vendor.NaturalProofs.*`.
-/


section
@[expose] public section

/-!
# Probabilities over finite uniform spaces

`prob p` is the probability that the predicate `p` holds at a uniformly random point of a finite
type. The file proves the two averaging steps of a hybrid argument: a telescoping sum has a term
at least its average (`telescope`), and an average is at most some term (`exists_abs_ge_avg`).
They give the step from many independent samples to one (`multi_sample`): if a test tells `N`
samples of `g` apart from `N` uniform samples with advantage `δ`, then fixing all but one sample
tells one sample of `g` apart from one uniform sample with advantage at least `δ / N`.
-/

namespace NaturalProofs

open Finset

/-- `1` for `true`, `0` for `false`. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- The probability that `p` holds at a uniformly random point of `Ω`. -/
noncomputable def prob {Ω : Type} [Fintype Ω] (p : Ω → Bool) : ℝ :=
  (∑ ω, ind (p ω)) / Fintype.card Ω

variable {Ω Ω' A B I X : Type} [Fintype Ω] [Fintype Ω'] [Fintype A] [Fintype B] [Fintype I]
  [Fintype X]

theorem prob_eq_card_filter (p : Ω → Bool) :
    prob p = ((univ.filter (fun ω => p ω = true)).card : ℝ) / Fintype.card Ω := by
  simp only [prob, ind]
  rw [Finset.sum_boole]

theorem prob_equiv (e : Ω ≃ Ω') (p : Ω' → Bool) : prob (fun ω => p (e ω)) = prob p := by
  simp only [prob]
  rw [Equiv.sum_comp e (fun ω' => ind (p ω')), Fintype.card_congr e]

theorem prob_fst [Nonempty B] (p : A → Bool) : prob (fun ω : A × B => p ω.1) = prob p := by
  have hB : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [prob, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul]
  rw [← Finset.mul_sum]
  field_simp

theorem prob_snd [Nonempty A] (p : B → Bool) : prob (fun ω : A × B => p ω.2) = prob p := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [prob, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Some step of a telescoping sum is at least the average step. -/
theorem telescope (q : ℕ → ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ t < N, |q 0 - q N| / N ≤ |q t - q (t + 1)| := by
  by_contra h
  push Not at h
  have hsum : q 0 - q N = ∑ t ∈ range N, (q t - q (t + 1)) := (Finset.sum_range_sub' q N).symm
  have h1 : |q 0 - q N| ≤ ∑ t ∈ range N, |q t - q (t + 1)| :=
    hsum ▸ Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ t ∈ range N, |q t - q (t + 1)| < ∑ _t ∈ range N, |q 0 - q N| / N :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hN.ne')
      (fun t ht => h t (Finset.mem_range.mp ht))
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hN'] at h2
  linarith

/-- Some term is at least the average in absolute value. -/
theorem exists_abs_ge_avg [Nonempty Ω] (u : Ω → ℝ) :
    ∃ ω, |∑ ω, u ω| / Fintype.card Ω ≤ |u ω| := by
  by_contra h
  push Not at h
  have h1 : |∑ ω, u ω| ≤ ∑ ω, |u ω| := Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ ω, |u ω| < ∑ _ω : Ω, |∑ ω, u ω| / Fintype.card Ω :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun ω _ => h ω)
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc] at h2
  linarith

/-- Resampling one coordinate of a uniformly random function keeps it uniform. -/
theorem sum_resample [DecidableEq I] (e : I) (h : (I → X) → ℝ) :
    ∑ ω : I → X, ∑ z : X, h (Function.update ω e z) = Fintype.card X * ∑ ω, h ω := by
  set φ := Equiv.funSplitAt e X
  have hupd : ∀ (x z : X) (r : {j // j ≠ e} → X),
      Function.update (φ.symm (x, r)) e z = φ.symm (z, r) := by
    intro x z r
    funext j
    by_cases hj : j = e
    · subst hj
      simp [φ, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [φ, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  rw [← Equiv.sum_comp φ.symm (fun ω => ∑ z : X, h (Function.update ω e z)),
    ← Equiv.sum_comp φ.symm h]
  simp only [Fintype.sum_prod_type, hupd]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm]

/-- From many samples to one (the hybrid argument). If a test `F` of `N = |I|` values tells
`N` independent samples of `g` apart from `N` uniform values with advantage `δ`, then for some
position `e` and some fixed values `c` at the other positions, the test with one free value at
`e` tells one sample of `g` apart from one uniform value with advantage at least `δ / N`. -/
theorem multi_sample [DecidableEq I] [Nonempty I] [Nonempty A] [Nonempty B] (g : A → B)
    (F : (I → B) → Bool) :
    ∃ (e : I) (c : I → B),
      |prob (fun L : I → A => F (fun i => g (L i))) - prob F| / Fintype.card I ≤
        |prob (fun u : A => F (Function.update c e (g u))) -
          prob (fun y : B => F (Function.update c e y))| := by
  set σ := Fintype.equivFin I
  set N := Fintype.card I
  let hyb : ℕ → (I → A × B) → I → B :=
    fun t ω i => if (σ i : ℕ) < t then (ω i).2 else g (ω i).1
  let q : ℕ → ℝ := fun t => prob (fun ω => F (hyb t ω))
  let ψ := Equiv.arrowProdEquivProdArrow I (fun _ => A) (fun _ => B)
  have hq0 : q 0 = prob (fun L : I → A => F (fun i => g (L i))) := by
    have : (fun ω => F (hyb 0 ω)) =
        fun ω => (fun p : (I → A) × (I → B) => F (fun i => g (p.1 i))) (ψ ω) := by
      funext ω
      simp [hyb, ψ]
    simp only [q]
    rw [this, prob_equiv ψ (fun p : (I → A) × (I → B) => F (fun i => g (p.1 i))),
      prob_fst (fun L : I → A => F (fun i => g (L i)))]
  have hqN : q N = prob F := by
    have : (fun ω => F (hyb N ω)) =
        fun ω => (fun p : (I → A) × (I → B) => F p.2) (ψ ω) := by
      funext ω
      simp only [hyb, ψ, Equiv.arrowProdEquivProdArrow_apply]
      congr 1
      funext i
      simp [(σ i).isLt]
    simp only [q]
    rw [this, prob_equiv ψ (fun p : (I → A) × (I → B) => F p.2), prob_snd F]
  obtain ⟨t, ht, hstep⟩ := telescope q N Fintype.card_pos
  set e := σ.symm ⟨t, ht⟩
  have hσe : (σ e : ℕ) = t := by simp [e]
  let P1 : (I → B) → ℝ := fun c => prob (fun u : A => F (Function.update c e (g u)))
  let P2 : (I → B) → ℝ := fun c => prob (fun y : B => F (Function.update c e y))
  have hupd1 : ∀ ω (z : A × B), hyb t (Function.update ω e z) =
      Function.update (hyb t ω) e (g z.1) := by
    intro ω z
    funext i
    by_cases hi : i = e
    · subst hi
      simp [hyb, hσe]
    · simp [hyb, Function.update_of_ne hi]
  have hupd2 : ∀ ω (z : A × B), hyb (t + 1) (Function.update ω e z) =
      Function.update (hyb t ω) e z.2 := by
    intro ω z
    funext i
    by_cases hi : i = e
    · subst hi
      simp [hyb, hσe]
    · have hne : (σ i : ℕ) ≠ t := by
        intro h'
        apply hi
        apply σ.injective
        exact Fin.ext (h'.trans hσe.symm)
      have : ((σ i : ℕ) < t + 1) ↔ ((σ i : ℕ) < t) := by omega
      simp [hyb, Function.update_of_ne hi, this]
  have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hB : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hinner : ∀ ω : I → A × B,
      ∑ z : A × B, (ind (F (hyb t (Function.update ω e z))) -
        ind (F (hyb (t + 1) (Function.update ω e z)))) =
      Fintype.card A * Fintype.card B * (P1 (hyb t ω) - P2 (hyb t ω)) := by
    intro ω
    simp only [hupd1, hupd2, Fintype.sum_prod_type, Finset.sum_sub_distrib, P1, P2, prob]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    field_simp
  have hdiff : q t - q (t + 1) =
      (∑ ω : I → A × B, (P1 (hyb t ω) - P2 (hyb t ω))) / Fintype.card (I → A × B) := by
    have hres := sum_resample e (fun ω : I → A × B =>
      ind (F (hyb t ω)) - ind (F (hyb (t + 1) ω)))
    simp only [hinner, Fintype.card_prod] at hres
    rw [← Finset.mul_sum, Nat.cast_mul] at hres
    have hsum : ∑ ω, (P1 (hyb t ω) - P2 (hyb t ω)) =
        ∑ ω : I → A × B, (ind (F (hyb t ω)) - ind (F (hyb (t + 1) ω))) := by
      have hAB : (Fintype.card A : ℝ) * Fintype.card B ≠ 0 := mul_ne_zero hA hB
      exact mul_left_cancel₀ hAB hres
    simp only [q, prob]
    rw [hsum, Finset.sum_sub_distrib, sub_div]
  obtain ⟨ω, hω⟩ := exists_abs_ge_avg (fun ω : I → A × B => P1 (hyb t ω) - P2 (hyb t ω))
  refine ⟨e, hyb t ω, ?_⟩
  have hc : (0 : ℝ) < Fintype.card (I → A × B) := by exact_mod_cast Fintype.card_pos
  rw [hq0, hqN] at hstep
  calc _ ≤ |q t - q (t + 1)| := hstep
    _ = |∑ ω : I → A × B, (P1 (hyb t ω) - P2 (hyb t ω))| / Fintype.card (I → A × B) := by
        rw [hdiff, abs_div, abs_of_pos hc]
    _ ≤ _ := hω

end NaturalProofs
end
end

/-! ## Source file `CobhamLean/Vendor/NaturalProofs/GGM.lean` (module `CobhamLean.Vendor.NaturalProofs.GGM`). -/

/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal; see LICENSE.
Copied from zzyzek/NaturalProof-Lean, commit 8c1df29730a2f34d3513b693a5bac5d33abe1520,
file NaturalProofs/GGM.lean, released under CC0 1.0 Universal; see
licenses/LICENSE-NaturalProof-Lean-CC0. Changes: import paths renamed from
`NaturalProofs.*` to `CobhamLean.Vendor.NaturalProofs.*`.
-/


section
@[expose] public section

/-!
# The Goldreich–Goldwasser–Micali functions

From a generator `G k : {0,1}^k → {0,1}^(2k)` and a seed `s`, the function `prf G k n s` of `n`
variables walks down a binary tree of depth `n`: the root is labelled `s`, and the children of a
node labelled `v` are labelled with the two halves of `G k v`. The value at `x` is the first bit
of the label of the leaf reached by following the bits of `x`.

The proof that these functions look random to circuits that read the whole truth table goes
through the hybrids `hybF i`. Hybrid `i` labels the nodes at depth `i` independently at random
and labels the deeper nodes by `G` as above. Hybrid `0` is `prf` on a random seed, and hybrid
`n` is a uniformly random function. The step from hybrid `i` to hybrid `i + 1` replaces `2 ^ i`
samples of `G` by uniform strings, and `multi_sample` reduces it to a single sample.
`level_hybrid` combines these steps, and `distC` is the resulting circuit that tells one output
of `G` apart from a uniform string.
-/

namespace NaturalProofs

open MCircuit

/-- Bit strings of length `k`. -/
abbrev Bits (k : ℕ) := Fin k → Bool

/-- The left (`b = false`) or right (`b = true`) half of a string of length `2k`. -/
def half {k : ℕ} (b : Bool) (y : Fin (2 * k) → Bool) : Bits k :=
  fun j => y ⟨(if b then k else 0) + j, by have := j.isLt; split <;> omega⟩

/-- The first bit of a string (`false` for the empty string). -/
def firstBit {k : ℕ} (v : Bits k) : Bool := if h : 0 < k then v ⟨0, h⟩ else false

variable (G : (k : ℕ) → (Fin k → Bool) → Fin (2 * k) → Bool)

/-- The label reached from a node labelled `v` by following the bits `bs`. -/
def walk {k : ℕ} (v : Bits k) (bs : List Bool) : Bits k :=
  bs.foldl (fun v b => half b (G k v)) v

/-- The function of `n` variables with seed `s`. -/
def prf (k n : ℕ) (s : Bits k) : BoolFn n := fun x => firstBit (walk G s (List.ofFn x))

/-- The first `i` bits of `x` (padded with `false` past `n`). -/
def pre {n : ℕ} (i : ℕ) (x : Fin n → Bool) : Fin i → Bool := fun j => (List.ofFn x).getD j false

/-- Hybrid `i`: the nodes at depth `i` carry the labels `L`. -/
def hybF {k n : ℕ} (i : ℕ) (L : (Fin i → Bool) → Bits k) : BoolFn n :=
  fun x => firstBit (walk G (L (pre i x)) ((List.ofFn x).drop i))

/-- Labels at depth `i + 1` from pairs of labels at depth `i`. -/
def expand {k i : ℕ} (M : (Fin i → Bool) → Fin (2 * k) → Bool) : (Fin (i + 1) → Bool) → Bits k :=
  fun q => half (q (Fin.last i)) (M (Fin.init q))

/-! ### Hybrids -/

theorem init_pre {n : ℕ} (i : ℕ) (x : Fin n → Bool) : Fin.init (pre (i + 1) x) = pre i x := by
  funext j
  simp [Fin.init, pre]

theorem pre_last {n : ℕ} (i : ℕ) (x : Fin n → Bool) :
    pre (i + 1) x (Fin.last i) = (List.ofFn x).getD i false := by
  simp [pre]

theorem expand_pre {k n : ℕ} (i : ℕ) (M : (Fin i → Bool) → Fin (2 * k) → Bool)
    (x : Fin n → Bool) :
    expand M (pre (i + 1) x) = half ((List.ofFn x).getD i false) (M (pre i x)) := by
  simp [expand, init_pre, pre_last]

theorem hybF_succ {k n : ℕ} (i : ℕ) (hi : i < n) (L : (Fin i → Bool) → Bits k) :
    (hybF G i L : BoolFn n) = hybF G (i + 1) (expand (fun p => G k (L p))) := by
  funext x
  simp only [hybF, expand_pre]
  have hlen : i < (List.ofFn x).length := by simpa using hi
  rw [List.drop_eq_getElem_cons hlen, List.getD_eq_getElem _ _ hlen]
  simp [walk]

theorem expand_injective (k i : ℕ) :
    Function.Injective (expand : ((Fin i → Bool) → Fin (2 * k) → Bool) → _ → Bits k) := by
  intro M M' h
  funext p j
  by_cases hj : k ≤ (j : ℕ)
  · have := congrFun (congrFun h (Fin.snoc p true)) ⟨j - k, by omega⟩
    simp only [expand, Fin.init_snoc, Fin.snoc_last, half] at this
    convert this using 2 <;> exact Fin.ext (by simp; omega)
  · have := congrFun (congrFun h (Fin.snoc p false)) ⟨j, by omega⟩
    simp only [expand, Fin.init_snoc, Fin.snoc_last, half] at this
    convert this using 2 <;> exact Fin.ext (by simp)

theorem expand_bijective (k i : ℕ) :
    Function.Bijective (expand : ((Fin i → Bool) → Fin (2 * k) → Bool) → _ → Bits k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨expand_injective k i, ?_⟩
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← pow_mul, ← pow_mul, pow_succ]
  ring_nf

theorem hybF_zero {k n : ℕ} (L : (Fin 0 → Bool) → Bits k) (p : Fin 0 → Bool) :
    (hybF G 0 L : BoolFn n) = prf G k n (L p) := by
  funext x
  simp only [hybF, prf, List.drop_zero]
  congr 2
  exact congrArg L (Subsingleton.elim _ _)

theorem hybF_top {k n : ℕ} (L : (Fin n → Bool) → Bits k) :
    (hybF G n L : BoolFn n) = fun x => firstBit (L x) := by
  funext x
  have hpre : pre n x = x := by
    funext j
    simp [pre]
  simp [hybF, hpre, walk, List.drop_eq_nil_of_le (by simp : (List.ofFn x).length ≤ n)]

/-- The hybrid argument over the levels of the tree. A test `T` of truth tables that tells the
functions `prf G k n s` (random seed `s`) apart from random functions with advantage `δ` tells
apart, for some depth `i < n` and some fixed labels, one output of `G k` from a uniform string
with advantage at least `δ / (n 2 ^ i)`. -/
theorem level_hybrid {k : ℕ} (hk : 0 < k) (n : ℕ) (hn : 0 < n) (T : BoolFn n → Bool) :
    ∃ i < n, ∃ (e : Fin i → Bool) (c : (Fin i → Bool) → Fin (2 * k) → Bool),
      |prob (fun s => T (prf G k n s)) - prob T| / (n * 2 ^ i) ≤
        |prob (fun u : Bits k => T (hybF G (i + 1) (expand (Function.update c e (G k u))))) -
          prob (fun y : Fin (2 * k) → Bool => T (hybF G (i + 1) (expand (Function.update c e y))))| := by
  let Q : ℕ → ℝ := fun i => prob (fun L : (Fin i → Bool) → Bits k => T (hybF G i L))
  have hQ0 : Q 0 = prob (fun s => T (prf G k n s)) := by
    have key : (fun L : (Fin 0 → Bool) → Bits k => T (hybF G 0 L)) =
        fun L => T (prf G k n (Equiv.funUnique (Fin 0 → Bool) (Bits k) L)) := by
      funext L
      rw [hybF_zero G L (fun j => j.elim0)]
      congr 2
    simp only [Q]
    rw [key]
    exact prob_equiv (Equiv.funUnique (Fin 0 → Bool) (Bits k)) (fun s => T (prf G k n s))
  have hQn : Q n = prob T := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    let φ := (Equiv.arrowCongr (Equiv.refl (Fin n → Bool))
        (Fin.consEquiv (fun _ : Fin (k' + 1) => Bool)).symm).trans
      (Equiv.arrowProdEquivProdArrow (Fin n → Bool) (fun _ => Bool) (fun _ => Fin k' → Bool))
    have : (fun L : (Fin n → Bool) → Bits (k' + 1) => T (hybF G n L)) =
        fun L => (fun p : BoolFn n × ((Fin n → Bool) → Fin k' → Bool) => T p.1) (φ L) := by
      funext L
      simp [hybF_top, φ, firstBit]
    simp only [Q]
    rw [this, prob_equiv φ (fun p : BoolFn n × ((Fin n → Bool) → Fin k' → Bool) => T p.1),
      prob_fst T]
  obtain ⟨i, hi, hstep⟩ := telescope Q n hn
  let F : ((Fin i → Bool) → Fin (2 * k) → Bool) → Bool := fun M => T (hybF G (i + 1) (expand M))
  have hQi : Q i = prob (fun L : (Fin i → Bool) → Bits k => F (fun p => G k (L p))) := by
    simp only [Q, F, ← hybF_succ G i hi]
  have hQi1 : Q (i + 1) = prob F := by
    simp only [Q, F]
    exact (prob_equiv (Equiv.ofBijective _ (expand_bijective k i))
      (fun L : (Fin (i + 1) → Bool) → Bits k => T (hybF G (i + 1) L))).symm
  obtain ⟨e, c, hms⟩ := multi_sample (G k) F
  refine ⟨i, hi, e, c, ?_⟩
  rw [hQ0, hQn, hQi, hQi1] at hstep
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at hms
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  calc _ = |prob (fun s => T (prf G k n s)) - prob T| / n / 2 ^ i := by rw [div_div]
    _ ≤ |prob (fun L : (Fin i → Bool) → Bits k => F (fun p => G k (L p))) - prob F| / 2 ^ i :=
        div_le_div_of_nonneg_right hstep h2.le
    _ ≤ _ := hms

/-! ### Circuits -/

section Circuits

variable {β : Type} (gc : (k : ℕ) → Fin (2 * k) → Circuit (Fin k))

/-- A circuit for `G k` from circuits `gc k j` for its output bits. -/
noncomputable def genC (k : ℕ) : MCircuit (Fin k) (Fin (2 * k)) :=
  parAll (fun j => ofCircuit (gc k j))

theorem genC_eval (hgc : ∀ k j x, (gc k j).eval x = G k x j) (k : ℕ) (x : Fin k → Bool) :
    (genC gc k).eval x = G k x := by
  funext j
  simp [genC, parAll_eval, ofCircuit_eval, hgc]

theorem genC_size (k B : ℕ) (hB : ∀ j, (gc k j).size ≤ B) : (genC gc k).size ≤ 2 * k * B := by
  have := parAll_size_le (fun j => ofCircuit (gc k j)) B (fun j => hB j)
  simpa [genC] using this

/-- The value of a bit source: an input bit (`Sum.inl`) or a constant (`Sum.inr`). -/
def bitval (x : β → Bool) (s : β ⊕ Bool) : Bool := Sum.elim x id s

/-- `if s then y (k + j) else y j`, with four gates. -/
def muxC (k : ℕ) (s : β ⊕ Bool) (j : Fin k) : MCircuit (β ⊕ (Fin k ⊕ Fin (2 * k))) Unit :=
  let bw : Wire (β ⊕ (Fin k ⊕ Fin (2 * k))) :=
    match s with
    | .inl b => .input (.inl b)
    | .inr c => .const c
  let hi : Wire (β ⊕ (Fin k ⊕ Fin (2 * k))) := .input (.inr (.inr ⟨k + j, by omega⟩))
  let lo : Wire (β ⊕ (Fin k ⊕ Fin (2 * k))) := .input (.inr (.inr ⟨j, by omega⟩))
  ⟨[.not bw, .and bw hi, .and (.gate 0) lo, .or (.gate 1) (.gate 2)], fun _ => .gate 3⟩

theorem muxC_eval (k : ℕ) (s : β ⊕ Bool) (j : Fin k) (z : β ⊕ (Fin k ⊕ Fin (2 * k)) → Bool) :
    (muxC k s j).eval z () =
      if bitval (fun b => z (.inl b)) s then z (.inr (.inr ⟨k + j, by omega⟩))
      else z (.inr (.inr ⟨j, by omega⟩)) := by
  cases s with
  | inl b =>
    cases h : z (.inl b) <;>
      simp [muxC, MCircuit.eval, evalGates, Gate.eval, Wire.eval, bitval, h]
  | inr c =>
    cases c <;> simp [muxC, MCircuit.eval, evalGates, Gate.eval, Wire.eval, bitval]

/-- One step down the tree: from a circuit for a label `v`, a circuit for `half b (G k v)`,
where the bit `b` comes from the source `s`. -/
noncomputable def stepC {k : ℕ} (s : β ⊕ Bool) (Cv : MCircuit β (Fin k)) : MCircuit β (Fin k) :=
  ((Cv.extend ((genC gc k).mapIn Sum.inr)).extend (parAll (muxC k s))).mapOut Sum.inr

theorem stepC_eval (hgc : ∀ k j x, (gc k j).eval x = G k x j) {k : ℕ} (s : β ⊕ Bool)
    (Cv : MCircuit β (Fin k)) (x : β → Bool) :
    (stepC gc s Cv).eval x = half (bitval x s) (G k (Cv.eval x)) := by
  funext j
  simp only [stepC, mapOut_eval, extend_eval, Sum.elim_inr, Sum.elim_inl, parAll_eval,
    muxC_eval, mapIn_eval, Sum.elim_comp_inr, genC_eval G gc hgc, half]
  rcases s with b | b
  · cases h : x b <;> simp [bitval, h]
  · cases b <;> simp [bitval]

theorem stepC_size {k B : ℕ} (hB : ∀ j, (gc k j).size ≤ B) (s : β ⊕ Bool)
    (Cv : MCircuit β (Fin k)) : (stepC gc s Cv).size ≤ Cv.size + (2 * k * B + 4 * k) := by
  have h1 := genC_size gc k B hB
  have h2 := parAll_size_le (muxC k s) 4 (fun j => le_refl _)
  simp only [stepC, mapOut_size, extend_size, mapIn_size, Fintype.card_fin] at h2 ⊢
  omega

/-- A walk down the tree along the bit sources `ss`, from a circuit for the start label. -/
noncomputable def walkC {k : ℕ} (Cv : MCircuit β (Fin k)) (ss : List (β ⊕ Bool)) :
    MCircuit β (Fin k) :=
  ss.foldl (fun C s => stepC gc s C) Cv

theorem walkC_eval (hgc : ∀ k j x, (gc k j).eval x = G k x j) {k : ℕ} (Cv : MCircuit β (Fin k))
    (ss : List (β ⊕ Bool)) (x : β → Bool) :
    (walkC gc Cv ss).eval x = walk G (Cv.eval x) (ss.map (bitval x)) := by
  induction ss generalizing Cv with
  | nil => rfl
  | cons s ss ih =>
    simp only [walkC, List.foldl_cons] at ih ⊢
    rw [ih, stepC_eval G gc hgc]
    rfl

theorem walkC_size {k B : ℕ} (hB : ∀ j, (gc k j).size ≤ B) (Cv : MCircuit β (Fin k))
    (ss : List (β ⊕ Bool)) :
    (walkC gc Cv ss).size ≤ Cv.size + ss.length * (2 * k * B + 4 * k) := by
  induction ss generalizing Cv with
  | nil => simp [walkC]
  | cons s ss ih =>
    simp only [walkC, List.foldl_cons, List.length_cons] at ih ⊢
    have := ih (stepC gc s Cv)
    have := stepC_size gc hB s Cv
    nlinarith

/-- A circuit for `prf G k n s`: the seed is wired in as constants. -/
noncomputable def prfC {k : ℕ} (hk : 0 < k) (n : ℕ) (s : Bits k) : Circuit (Fin n) :=
  ((walkC gc (wires (fun j => .const (s j))) ((List.finRange n).map Sum.inl)).mapOut
    (fun _ : Unit => (⟨0, hk⟩ : Fin k))).toCircuit ()

theorem prfC_eval (hgc : ∀ k j x, (gc k j).eval x = G k x j) {k : ℕ} (hk : 0 < k) (n : ℕ)
    (s : Bits k) : (prfC gc hk n s).eval = prf G k n s := by
  funext x
  simp only [prfC, toCircuit_eval, mapOut_eval, walkC_eval G gc hgc, prf, firstBit, hk,
    dite_true, List.map_map]
  congr 2
  rw [List.ofFn_eq_map]
  rfl

theorem prfC_size {k B : ℕ} (hB : ∀ j, (gc k j).size ≤ B) (hk : 0 < k) (n : ℕ) (s : Bits k) :
    (prfC gc hk n s).size ≤ n * (2 * k * B + 4 * k) := by
  have := walkC_size gc hB (wires (fun j => .const (s j))) ((List.finRange n).map Sum.inl)
  simpa [prfC, toCircuit_size, mapOut_size, wires_size] using this

/-- The start label for the leaf `x` in the distinguisher: half of the free input `y` if the
depth-`i` ancestor of `x` is `e`, and a constant otherwise. -/
noncomputable def startC {k n : ℕ} (i : ℕ) (e : Fin i → Bool)
    (c : (Fin i → Bool) → Fin (2 * k) → Bool) (x : Fin n → Bool) :
    MCircuit (Fin (2 * k)) (Fin k) :=
  let b := (List.ofFn x).getD i false
  if pre i x = e then
    wires (fun j => .input ⟨(if b then k else 0) + j, by have := j.isLt; split <;> omega⟩)
  else wires (fun j => .const (half b (c (pre i x)) j))

theorem startC_eval {k n : ℕ} (i : ℕ) (e : Fin i → Bool) (c : (Fin i → Bool) → Fin (2 * k) → Bool)
    (x : Fin n → Bool) (y : Fin (2 * k) → Bool) :
    (startC i e c x).eval y =
      half ((List.ofFn x).getD i false) (Function.update c e y (pre i x)) := by
  funext j
  by_cases h : pre i x = e
  · simp [startC, h, wires_eval, Wire.eval, half]
  · simp [startC, h, wires_eval, Wire.eval]

/-- The circuit for leaf `x` of hybrid `i + 1` with labels `expand (update c e y)`. -/
noncomputable def leafC {k n : ℕ} (hk : 0 < k) (i : ℕ) (e : Fin i → Bool)
    (c : (Fin i → Bool) → Fin (2 * k) → Bool) (x : Fin n → Bool) : MCircuit (Fin (2 * k)) Unit :=
  (walkC gc (startC i e c x) (((List.ofFn x).drop (i + 1)).map Sum.inr)).mapOut
    (fun _ => (⟨0, hk⟩ : Fin k))

theorem leafC_eval (hgc : ∀ k j x, (gc k j).eval x = G k x j) {k n : ℕ} (hk : 0 < k) (i : ℕ)
    (e : Fin i → Bool) (c : (Fin i → Bool) → Fin (2 * k) → Bool) (x : Fin n → Bool)
    (y : Fin (2 * k) → Bool) :
    (leafC gc hk i e c x).eval y () = hybF G (i + 1) (expand (Function.update c e y)) x := by
  simp only [leafC, mapOut_eval, walkC_eval G gc hgc, startC_eval, hybF, expand_pre,
    List.map_map, firstBit, hk, dite_true]
  congr 3
  conv_rhs => rw [← List.map_id ((List.ofFn x).drop (i + 1))]
  rfl

/-- The distinguisher: the test `D` applied to the truth table of hybrid `i + 1` with labels
`expand (update c e y)`, as a circuit of the free input `y`. -/
noncomputable def distC {k n : ℕ} (hk : 0 < k) (i : ℕ) (e : Fin i → Bool)
    (c : (Fin i → Bool) → Fin (2 * k) → Bool) (D : Circuit (Fin n → Bool)) :
    Circuit (Fin (2 * k)) :=
  ((ofCircuit D).comp (parAll (leafC gc hk i e c))).toCircuit ()

theorem distC_eval (hgc : ∀ k j x, (gc k j).eval x = G k x j) {k n : ℕ} (hk : 0 < k) (i : ℕ)
    (e : Fin i → Bool) (c : (Fin i → Bool) → Fin (2 * k) → Bool) (D : Circuit (Fin n → Bool))
    (y : Fin (2 * k) → Bool) :
    (distC gc hk i e c D).eval y = D.eval (hybF G (i + 1) (expand (Function.update c e y))) := by
  simp only [distC, toCircuit_eval, comp_eval, ofCircuit_eval]
  congr 1
  funext x
  rw [parAll_eval, leafC_eval G gc hgc]

theorem distC_size {k n B : ℕ} (hB : ∀ j, (gc k j).size ≤ B) (hk : 0 < k) (i : ℕ)
    (e : Fin i → Bool) (c : (Fin i → Bool) → Fin (2 * k) → Bool) (D : Circuit (Fin n → Bool)) :
    (distC gc hk i e c D).size ≤ 2 ^ n * (n * (2 * k * B + 4 * k)) + D.size := by
  have hleaf : ∀ x : Fin n → Bool, (leafC gc hk i e c x).size ≤ n * (2 * k * B + 4 * k) := by
    intro x
    have := walkC_size gc hB (startC i e c x) (((List.ofFn x).drop (i + 1)).map Sum.inr)
    have h0 : (startC (k := k) i e c x).size = 0 := by
      unfold startC
      dsimp only
      split <;> rfl
    have hl : (((List.ofFn x).drop (i + 1)).map (Sum.inr : Bool → Fin (2 * k) ⊕ Bool)).length ≤ n := by
      simp
    simp only [leafC, mapOut_size, h0, zero_add] at this ⊢
    exact this.trans (Nat.mul_le_mul_right _ hl)
  have := parAll_size_le (leafC gc hk i e c) _ hleaf
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  simp only [distC, toCircuit_size, comp_size, ofCircuit_size]
  omega

end Circuits

end NaturalProofs
end
end

/-! ## Source file `CobhamLean/Vendor/NaturalProofs/Main.lean` (module `CobhamLean.Vendor.NaturalProofs.Main`). -/

/-
SPDX-License-Identifier: CC0-1.0
Dedicated to the public domain under CC0 1.0 Universal; see LICENSE.
Copied from zzyzek/NaturalProof-Lean, commit 8c1df29730a2f34d3513b693a5bac5d33abe1520,
file NaturalProofs/Main.lean, released under CC0 1.0 Universal; see
licenses/LICENSE-NaturalProof-Lean-CC0. Changes: import paths renamed from
`NaturalProofs.*` to `CobhamLean.Vendor.NaturalProofs.*`.
-/


section
@[expose] public section

/-!
# The natural proofs barrier

Theorem 4.1 of Razborov and Rudich: if a generator in `P/poly` has hardness `2 ^ (k ^ ε)`, then
no `P/poly`-natural property is useful against `P/poly`.

Proof. Let `C' ⊆ C` be constructive (circuits `D` of size `2 ^ (a n)`) and large (a fraction
`2 ^ (-b n)`). Take `m` with `m ε ≥ 2`, a large seed length `k` at which `G` is hard, and the
largest `n` with `n ^ m ≤ k`. The functions `prf G k n s` have circuits of size `n ^ (d + 1)`,
so usefulness puts them outside `C`, and `D`
rejects all of them while accepting a fraction `2 ^ (-b n)` of all functions. The hybrid argument
(`level_hybrid`) turns `D` into the circuit `distC` of size at most `2 ^ (K n)` that tells one
output of `G k` apart from a uniform string with advantage at least `2 ^ (-K n)`. The hardness
of `G k` then gives `2 ^ (k ^ ε) ≤ 2 ^ (K n)`, while `k ^ ε ≥ n ^ 2 > K n`.
-/

namespace NaturalProofs

open Finset

/-- **The natural proofs barrier** (Razborov–Rudich 1997, Theorem 4.1). If there is a generator
`G k : {0,1}^k → {0,1}^(2k)` in `P/poly` whose hardness is at least `2 ^ (k ^ ε)` for some
`ε > 0` and infinitely many `k`, then no `P/poly`-natural property is useful against `P/poly`. -/
theorem natural_proofs_barrier (G : (k : ℕ) → (Fin k → Bool) → Fin (2 * k) → Bool)
    (hG : GenInPPoly G) (ε : ℝ) (hε : 0 < ε)
    (hH : ∀ k₀ : ℕ, ∃ k ≥ k₀, HardnessAtLeast G k (2 ^ ((k : ℝ) ^ ε))) :
    ¬ ∃ C : Property, IsNatural C ∧ UsefulAgainstPPoly C := by
  rintro ⟨C, ⟨C', hsub, ⟨a, n₁, hcons⟩, ⟨b, n₂, hlarge⟩⟩, huse⟩
  obtain ⟨cG, hgc⟩ := hG
  choose gc hgcs hgce using hgc
  -- Parameters: `m` with `m ε ≥ 2`, a hard seed length `k`, and `n` the largest number with
  -- `n ^ m ≤ k`, so that `n ^ m ≤ k ≤ (2 n) ^ m`.
  --
  set m := ⌈2 / ε⌉₊ with hm_def
  have hm2 : (2 : ℝ) ≤ m * ε := by
    have := Nat.le_ceil (2 / ε)
    rw [div_le_iff₀ hε] at this
    linarith
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm2
      simp at hm2
      linarith
    · exact h
  set d := 2 + m + m * cG with hd
  obtain ⟨N, hN⟩ := huse (d + 1)
  set K := a + d + b + 4 with hK
  obtain ⟨D2, hD2⟩ : ∃ D2 : ℕ, 2 ^ d = D2 := ⟨_, rfl⟩
  set L := n₁ + n₂ + N + (2 * cG + 6) + D2 + K + 1 with hL
  obtain ⟨k, hkL, hH⟩ := hH (L ^ m)
  set n := Nat.findGreatest (fun n => n ^ m ≤ k) k with hn_def
  have hLk : L ≤ k := (Nat.le_self_pow (by omega) L).trans hkL
  have hLn : L ≤ n := Nat.le_findGreatest hLk hkL
  have hnm : n ^ m ≤ k := Nat.findGreatest_spec (P := fun n => n ^ m ≤ k) hLk hkL
  have hkn : k ≤ (2 * n) ^ m := by
    have h1 : k < (n + 1) ^ m := by
      by_cases h : n + 1 ≤ k
      · exact Nat.lt_of_not_le
          (Nat.findGreatest_is_greatest (P := fun n => n ^ m ≤ k) (Nat.lt_succ_self n) h)
      · have : n + 1 ≤ (n + 1) ^ m := Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hm1) _
        omega
    have h2 : (n + 1) ^ m ≤ (2 * n) ^ m := Nat.pow_le_pow_left (by omega) m
    omega
  have hnpos : 0 < n := by omega
  have hk : 0 < k := by omega
  set B := k ^ cG + cG with hB_def
  have hB : ∀ j, (gc k j).size ≤ B := hgcs k
  -- The functions `prf G k n s` have circuits of size `n ^ (d + 1)`.
  --
  have hQ : n * (2 * k * B + 4 * k) ≤ n ^ (d + 1) := by
    set w := 2 * n with hw_def
    have hw : 2 * cG + 6 ≤ w := by omega
    have hP : 1 ≤ w ^ (m * cG) := Nat.one_le_pow _ _ (by omega)
    have hB' : B ≤ w ^ (m * cG) + cG := by
      rw [hB_def, pow_mul]
      exact Nat.add_le_add_right (Nat.pow_le_pow_left hkn cG) _
    have hnw : n ≤ w := by omega
    have h2d : 2 ^ d ≤ n := by
      rw [hD2]
      omega
    calc n * (2 * k * B + 4 * k) ≤ w * (2 * w ^ m * (w ^ (m * cG) + cG) + 4 * w ^ m) :=
          Nat.mul_le_mul hnw (Nat.add_le_add
            (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hkn) hB') (Nat.mul_le_mul_left 4 hkn))
      _ = w * w ^ m * (2 * w ^ (m * cG) + 2 * cG + 4) := by ring
      _ ≤ w * w ^ m * (w ^ (m * cG) * (2 * cG + 6)) := by
          gcongr
          nlinarith
      _ ≤ w * w ^ m * (w ^ (m * cG) * w) := by gcongr
      _ = 2 ^ d * n ^ d := by
          rw [hd, hw_def, mul_pow]
          ring
      _ ≤ n * n ^ d := Nat.mul_le_mul_right _ h2d
      _ = n ^ (d + 1) := by ring
  have hprf : ∀ s, prf G k n s ∉ C' n := by
    intro s hs
    have h1 := hN n (by omega) (prf G k n s) (hsub n hs) (prfC gc hk n s)
      (prfC_eval G gc hgce hk n s)
    have h2 := prfC_size gc hB hk n s
    omega
  -- The test `D` from constructivity.
  --
  obtain ⟨D, hDsize, hD⟩ := hcons n (by omega)
  let T : BoolFn n → Bool := fun f => D.eval f
  have hTprf : ∀ s, T (prf G k n s) = false := by
    intro s
    cases h : D.eval (prf G k n s)
    · exact h
    · exact absurd ((hD _).mp h) (hprf s)
  have hT0 : prob (fun s => T (prf G k n s)) = 0 := by
    simp [prob, hTprf, ind]
  have hT1 : (1 : ℝ) / 2 ^ (b * n) ≤ prob T := by
    classical
    rw [prob_eq_card_filter]
    have hfilt : univ.filter (fun f => T f = true) = univ.filter (fun f => f ∈ C' n) := by
      ext f
      simp [T, hD f]
    rw [hfilt]
    have hl := hlarge n (by omega)
    have hcard : Fintype.card (BoolFn n) = 2 ^ (2 ^ n) := by simp
    rw [hcard, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : 2 ^ (2 ^ n) ≤ (univ.filter (fun f : BoolFn n => f ∈ C' n)).card * 2 ^ (b * n) := by
      convert hl
    exact_mod_cast this
  -- The hybrid argument.
  --
  obtain ⟨i, hi, e, c, hlev⟩ := level_hybrid G hk n hnpos T
  set Dc := distC gc hk i e c D
  have hu : prob (fun u : Bits k => T (hybF G (i + 1) (expand (Function.update c e (G k u))))) =
      prob (fun u : Fin k → Bool => Dc.eval (G k u)) := by
    congr 1
    funext u
    rw [distC_eval G gc hgce]
  have hy : prob (fun y : Fin (2 * k) → Bool => T (hybF G (i + 1) (expand (Function.update c e y)))) =
      prob (fun y : Fin (2 * k) → Bool => Dc.eval y) := by
    congr 1
    funext y
    rw [distC_eval G gc hgce]
  rw [hu, hy, hT0, zero_sub, abs_neg, abs_of_nonneg (by simp only [prob, ind]; positivity)]
    at hlev
  -- Size of the distinguisher.
  --
  have hsize : Dc.size ≤ 2 ^ (K * n) := by
    have h0 := distC_size gc hB hk i e c D
    have x1 : n + n * (d + 1) ≤ (a + d + 2) * n :=
      calc n + n * (d + 1) = (d + 2) * n := by ring
        _ ≤ (a + d + 2) * n := Nat.mul_le_mul_right n (by omega)
    have x2 : a * n ≤ (a + d + 2) * n := Nat.mul_le_mul_right n (by omega)
    have x3 : (a + d + 2) * n + 1 ≤ K * n :=
      calc (a + d + 2) * n + 1 ≤ (a + d + 2) * n + n := by omega
        _ = (a + d + 3) * n := by ring
        _ ≤ K * n := Nat.mul_le_mul_right n (by omega)
    have e1 : 2 ^ n * n ^ (d + 1) ≤ 2 ^ ((a + d + 2) * n) :=
      calc 2 ^ n * n ^ (d + 1) ≤ 2 ^ n * (2 ^ n) ^ (d + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le (d + 1))
        _ = 2 ^ (n + n * (d + 1)) := by rw [← pow_mul, ← pow_add]
        _ ≤ 2 ^ ((a + d + 2) * n) := Nat.pow_le_pow_right (by norm_num) x1
    have e2 : 2 ^ (a * n) ≤ 2 ^ ((a + d + 2) * n) := Nat.pow_le_pow_right (by norm_num) x2
    have e3 : 2 ^ ((a + d + 2) * n) * 2 ≤ 2 ^ (K * n) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) x3
    have e4 : 2 ^ n * (n * (2 * k * B + 4 * k)) ≤ 2 ^ n * n ^ (d + 1) :=
      Nat.mul_le_mul_left _ hQ
    calc Dc.size ≤ 2 ^ n * (n * (2 * k * B + 4 * k)) + D.size := h0
      _ ≤ 2 ^ n * n ^ (d + 1) + 2 ^ (a * n) := Nat.add_le_add e4 hDsize
      _ ≤ 2 ^ ((a + d + 2) * n) + 2 ^ ((a + d + 2) * n) := Nat.add_le_add e1 e2
      _ = 2 ^ ((a + d + 2) * n) * 2 := by ring
      _ ≤ 2 ^ (K * n) := e3
  -- Advantage of the distinguisher.
  --
  have hadv : (1 : ℝ) / 2 ^ (K * n) ≤
      |prob (fun u : Fin k → Bool => Dc.eval (G k u)) - prob (fun y => Dc.eval y)| := by
    have hden : (n : ℝ) * 2 ^ i ≤ 2 ^ (2 * n) := by
      have h1 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
      have h2 : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi.le
      calc (n : ℝ) * 2 ^ i ≤ 2 ^ n * 2 ^ n := by gcongr
        _ = 2 ^ (2 * n) := by ring
    have hpos : (0 : ℝ) < n * 2 ^ i := by positivity
    have hTb : 1 ≤ prob T * 2 ^ (b * n) := by
      rw [div_le_iff₀ (by positivity)] at hT1
      exact hT1
    calc (1 : ℝ) / 2 ^ (K * n) ≤ 1 / (2 ^ (b * n) * 2 ^ (2 * n)) := by
          apply one_div_le_one_div_of_le (by positivity)
          rw [← pow_add]
          have hbK : b * n + 2 * n ≤ K * n :=
            calc b * n + 2 * n = (b + 2) * n := by ring
              _ ≤ K * n := Nat.mul_le_mul_right n (by omega)
          exact pow_le_pow_right₀ (by norm_num) hbK
      _ ≤ prob T / (n * 2 ^ i) := by
          rw [div_le_div_iff₀ (by positivity) hpos, one_mul]
          calc (n : ℝ) * 2 ^ i ≤ 2 ^ (2 * n) := hden
            _ = 1 * 2 ^ (2 * n) := (one_mul _).symm
            _ ≤ (prob T * 2 ^ (b * n)) * 2 ^ (2 * n) :=
                mul_le_mul_of_nonneg_right hTb (by positivity)
            _ = prob T * (2 ^ (b * n) * 2 ^ (2 * n)) := by ring
      _ ≤ _ := hlev
  -- Hardness.
  --
  have hard := hH (2 ^ (K * n)) Dc (by positivity) hsize (by
    have := hadv
    simp only [prob_eq_card_filter, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat] at this
    simpa using this)
  have hexp : (k : ℝ) ^ ε ≤ ((K * n : ℕ) : ℝ) := by
    have hard' : (2 : ℝ) ^ ((k : ℝ) ^ ε) ≤ (2 : ℝ) ^ (((K * n : ℕ)) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hard
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hard'
  have hkε : (n : ℝ) ^ 2 ≤ (k : ℝ) ^ ε := by
    calc (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) := by norm_cast
      _ ≤ (n : ℝ) ^ ((m : ℝ) * ε) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hnpos) hm2
      _ = ((n : ℝ) ^ m) ^ ε := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ ≤ (k : ℝ) ^ ε :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnm) hε.le
  have hfin : (n : ℝ) * n ≤ K * n := by
    have := hkε.trans hexp
    push_cast at this
    nlinarith
  have hnK : (n : ℝ) ≤ K := le_of_mul_le_mul_right hfin (by exact_mod_cast hnpos)
  have : n ≤ K := by exact_mod_cast hnK
  omega

end NaturalProofs
end
end

/-! ## Source file `CobhamLean/Machine/Circuit/Barrier.lean` (module `CobhamLean.Machine.Circuit.Barrier`). -/

section
/-!
# Cobham's class inside `P/poly`, and the natural proofs barrier for Cobham-computed generators

* `cobham_in_ppoly`, `wterm_in_ppoly`: every function of Cobham's class (`Cobham f`, or the
  value `t.eval` of a term `t : WTerm`), restricted to inputs of length `n`, has for each output
  position `j` a circuit (`NaturalProofs.Circuit (Fin n)`) of size `≤ n ^ c + c` computing
  the bit `(f x).getD j false`; `cobham_length_in_ppoly` does the same for the output-length
  bits. The route is `cobham_iff_polyTime` and the tableau of `polyTime_in_ppoly`.
* `GenInWorld G`: every output bit of the generator `G` is read off one Cobham function;
  `genInPPoly_of_genInWorld : GenInWorld G → NaturalProofs.GenInPPoly G`.
* `natural_proofs_barrier_world`: the vendored barrier `NaturalProofs.natural_proofs_barrier`
  with the generator taken in Cobham's class. Conditional on the hardness hypothesis `hH`, exactly
  as the vendored theorem.
* `UsefulAgainstPPoly.eventually_not_mem_world`: a property useful against `P/poly` excludes,
  for all large `n`, the length-`n` slices of every Cobham function: usefulness against
  `P/poly` implies usefulness against Cobham's class.
-/

namespace PNP.Machine.Circuit

open Complexity PNP.Machine.CobhamFP

/-- **Cobham's class is in `P/poly`**, bit by bit. -/
theorem cobham_in_ppoly {f : Word → Word} (hf : Cobham f) :
    ∃ c : ℕ, ∀ (n j : ℕ), ∃ D : NaturalProofs.Circuit (Fin n),
      D.size ≤ n ^ c + c ∧ ∀ x, D.eval x = (f (List.ofFn x)).getD j false :=
  polyTime_in_ppoly (cobham_iff_polyTime.mp hf)

/-- The output lengths of Cobham functions are in `P/poly`. -/
theorem cobham_length_in_ppoly {f : Word → Word} (hf : Cobham f) :
    ∃ c : ℕ, ∀ (n j : ℕ), ∃ D : NaturalProofs.Circuit (Fin n),
      D.size ≤ n ^ c + c ∧ ∀ x, D.eval x = decide (j < (f (List.ofFn x)).length) :=
  polyTime_length_in_ppoly (cobham_iff_polyTime.mp hf)

/-- Every Cobham term evaluates to a function in `P/poly`. -/
theorem wterm_in_ppoly (t : WTerm) :
    ∃ c : ℕ, ∀ (n j : ℕ), ∃ D : NaturalProofs.Circuit (Fin n),
      D.size ≤ n ^ c + c ∧ ∀ x, D.eval x = (t.eval (List.ofFn x)).getD j false :=
  cobham_in_ppoly (cobham_eval t)

/-- A generator `G k : {0,1}^k → {0,1}^(2k)` computed in Cobham's class: some Cobham function `g`
gives every output bit, `G k x j = (g x).getD j false`. -/
def GenInWorld (G : (k : ℕ) → (Fin k → Bool) → Fin (2 * k) → Bool) : Prop :=
  ∃ g : Word → Word, Cobham g ∧ ∀ k (x : Fin k → Bool) (j : Fin (2 * k)),
    G k x j = (g (List.ofFn x)).getD j.val false

/-- A generator in Cobham's class is in `P/poly` in the sense of the vendored barrier. -/
theorem genInPPoly_of_genInWorld {G : (k : ℕ) → (Fin k → Bool) → Fin (2 * k) → Bool}
    (hG : GenInWorld G) : NaturalProofs.GenInPPoly G := by
  obtain ⟨g, hg, hGg⟩ := hG
  obtain ⟨c, hc⟩ := cobham_in_ppoly hg
  refine ⟨c, fun k j => ?_⟩
  obtain ⟨D, hD, hDe⟩ := hc k j.val
  exact ⟨D, hD, fun x => (hDe x).trans (hGg k x j).symm⟩

/-- The generator read off a word function `g`: `x ↦ (g x).getD j false` for `j < 2k`. -/
def worldGen (g : Word → Word) (k : ℕ) (x : Fin k → Bool) (j : Fin (2 * k)) : Bool :=
  (g (List.ofFn x)).getD j.val false

theorem genInWorld_worldGen {g : Word → Word} (hg : Cobham g) : GenInWorld (worldGen g) :=
  ⟨g, hg, fun _ _ _ => rfl⟩

/-- **The natural proofs barrier for Cobham-computed generators.** If a generator computed in Cobham's class
has hardness at least `2 ^ (k ^ ε)` for some `ε > 0` and infinitely many `k`, then no
`P/poly`-natural property is useful against `P/poly`. Conditional on the hardness hypothesis
`hH`, as `NaturalProofs.natural_proofs_barrier` (Razborov–Rudich 1997, Theorem 4.1). -/
theorem natural_proofs_barrier_world (G : (k : ℕ) → (Fin k → Bool) → Fin (2 * k) → Bool)
    (hG : GenInWorld G) (ε : ℝ) (hε : 0 < ε)
    (hH : ∀ k₀ : ℕ, ∃ k ≥ k₀, NaturalProofs.HardnessAtLeast G k (2 ^ ((k : ℝ) ^ ε))) :
    ¬ ∃ C : NaturalProofs.Property, NaturalProofs.IsNatural C ∧
      NaturalProofs.UsefulAgainstPPoly C :=
  NaturalProofs.natural_proofs_barrier G (genInPPoly_of_genInWorld hG) ε hε hH

/-- The barrier for the generator `worldGen g` of a Cobham function `g`. -/
theorem natural_proofs_barrier_cobham {g : Word → Word} (hg : Cobham g) (ε : ℝ) (hε : 0 < ε)
    (hH : ∀ k₀ : ℕ, ∃ k ≥ k₀, NaturalProofs.HardnessAtLeast (worldGen g) k (2 ^ ((k : ℝ) ^ ε))) :
    ¬ ∃ C : NaturalProofs.Property, NaturalProofs.IsNatural C ∧
      NaturalProofs.UsefulAgainstPPoly C :=
  natural_proofs_barrier_world _ (genInWorld_worldGen hg) ε hε hH

theorem pow_add_lt_pow_succ {n c : ℕ} (hn : c + 2 ≤ n) : n ^ c + c < n ^ (c + 1) := by
  have h1 : 1 ≤ n ^ c := Nat.one_le_pow _ _ (by omega)
  have h2 : n ^ (c + 1) = n * n ^ c := by ring
  rw [h2]
  nlinarith

/-- **Usefulness against `P/poly` implies usefulness against Cobham's class**: for a Cobham
function `g` and an output position `j`, a property useful against `P/poly` contains no
length-`n` slice `x ↦ (g x).getD j false` for large `n`. -/
theorem UsefulAgainstPPoly.eventually_not_mem_world {C : NaturalProofs.Property}
    (hC : NaturalProofs.UsefulAgainstPPoly C) {g : Word → Word} (hg : Cobham g) (j : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (fun x : Fin n → Bool => (g (List.ofFn x)).getD j false) ∉ C n := by
  obtain ⟨c, hc⟩ := cobham_in_ppoly hg
  obtain ⟨N, hN⟩ := hC (c + 1)
  refine ⟨N + c + 2, fun n hn hmem => ?_⟩
  obtain ⟨D, hD, hDe⟩ := hc n j
  have h := hN n (by omega) _ hmem D (funext hDe)
  have := pow_add_lt_pow_succ (n := n) (c := c) (by omega)
  omega

end PNP.Machine.Circuit
end

/-! ## Source file `CobhamLean/Machine/AssumePEqNP.lean` (module `CobhamLean.Machine.AssumePEqNP`). -/

section
/-!
# Assume `P = NP`: what the hypothetical decider of positive 1-in-3-SAT looks like

The following facts concern positive 1-in-3-SAT (`OneInThreeSAT`). Each of the
first three is an implication *from* `PEqNP`; none asserts `PEqNP` or its negation.

* `pEqNP_atom_levin`: under `PEqNP` positive 1-in-3-SAT is decided by a fixed polynomial-time Karp
  reduction `r` to SAT (Cook–Levin, `sat_np_hard`) followed by the clocked term search
  `levinT C K` of `Machine/CobhamLevinT1.lean`, for some constants `C K`.
* `pEqNP_atom_normalForm`: under `PEqNP` the indicator of positive 1-in-3-SAT is one normal form
  `optDecode (universalSteps ⟨c, ⟨x, clockWord a e x⟩⟩)` (`Machine/NormalForm.lean`).
* `pEqNP_atom_ppoly`: under `PEqNP` positive 1-in-3-SAT has polynomial-size circuits
  (`Circuit.cobham_in_ppoly`); contrapositive `not_pEqNP_of_atom_not_ppoly`: a superpolynomial
  circuit lower bound for positive 1-in-3-SAT would refute `PEqNP`.
* `relativized_consistency` (record): in the relativized class `CobhamWith O` with
  `O := indicator OneInThreeSAT`, positive 1-in-3-SAT is a Cobham program (`cobhamWith_atom`), so a property
  obtained only from the closure fields of `WorldClosedWith O` for every oracle `O` contains positive
  1-in-3-SAT there and cannot exclude it. This is the instantiation `O := indicator OneInThreeSAT`,
  in the same tautological sense as `no_oracleUniform_invariant`; it is not a relativization
  theorem in the sense of Baker–Gill–Solovay. Under `PEqNP` the relativized class equals the
  unrelativized class (`cobham_of_cobhamWith_atom`).
-/

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Atom PNP.Machine.CobhamFP.Levin

noncomputable section

/-- Positive 1-in-3-SAT's language is in `P` under `PEqNP`. -/
theorem inP_oneInThreeSAT_of_pEqNP (hP : PEqNP) : InP OneInThreeSAT :=
  pEqNP_iff.1 hP _ oneInThreeSAT_inNP

/-- Positive 1-in-3-SAT's indicator is a Cobham function under `PEqNP`. -/
theorem cobham_atom_of_pEqNP (hP : PEqNP) : Cobham (indicator OneInThreeSAT) :=
  (cobham_indicator_iff _).2 (inP_oneInThreeSAT_of_pEqNP hP)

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

/-- **The hypothetical decider in normal form.** If `P = NP`, there are a code word `c` and
constants `a e` with `indicator OneInThreeSAT x = optDecode (universalSteps ⟨c, ⟨x, 1^{a (|x| +
1)^e}⟩⟩)` for every `x`: positive 1-in-3-SAT's decider is the fixed universal interpreter on one constant
code and a polynomial clock. -/
theorem pEqNP_atom_normalForm (hP : PEqNP) :
    ∃ (c : Word) (a e : ℕ), ∀ x, indicator OneInThreeSAT x =
      optDecode (universalSteps (pairWords c (pairWords x (clockWord a e x)))) :=
  normalForm (cobham_atom_of_pEqNP hP)

/-- Positive 1-in-3-SAT has polynomial-size circuits: for some `c` and every input length `n` a circuit
of size `≤ n ^ c + c` decides `OneInThreeSAT` on words of length `n`. -/
def AtomInPPoly : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, ∃ D : NaturalProofs.Circuit (Fin n),
    D.size ≤ n ^ c + c ∧ ∀ x, (D.eval x = true ↔ OneInThreeSAT (List.ofFn x))

/-- **Under `P = NP` positive 1-in-3-SAT is in `P/poly`.** Cobham's class is in `P/poly`
(`Circuit.cobham_in_ppoly`), applied to bit `0` of the indicator of positive 1-in-3-SAT. Its contrapositive
`not_pEqNP_of_atom_not_ppoly` says a (non-uniform) superpolynomial circuit lower bound for positive
1-in-3-SAT would refute `P = NP`. It does not say that every refutation of `P = NP` yields such a
bound: a refutation gives only `¬ Cobham (indicator OneInThreeSAT)`, a uniform lower bound. -/
theorem pEqNP_atom_ppoly (hP : PEqNP) : AtomInPPoly := by
  obtain ⟨c, hc⟩ := Circuit.cobham_in_ppoly (cobham_atom_of_pEqNP hP)
  refine ⟨c, fun n => ?_⟩
  obtain ⟨D, hD, hDe⟩ := hc n 0
  refine ⟨D, hD, fun x => ?_⟩
  rw [hDe x]
  simp [indicator]

/-- **Contrapositive**: if positive 1-in-3-SAT has no polynomial-size circuits, then `P ≠ NP`. -/
theorem not_pEqNP_of_atom_not_ppoly (h : ¬ AtomInPPoly) : ¬ PEqNP :=
  fun hP => h (pEqNP_atom_ppoly hP)

/-- Positive 1-in-3-SAT is a program of Cobham's class relativized to its own indicator. -/
theorem cobhamWith_atom : CobhamWith (indicator OneInThreeSAT) (indicator OneInThreeSAT) :=
  .oracle

/-- Under `PEqNP` Cobham's class relativized to positive 1-in-3-SAT is Cobham's class itself. -/
theorem cobham_of_cobhamWith_atom (hP : PEqNP) {f : Word → Word}
    (hf : CobhamWith (indicator OneInThreeSAT) f) : Cobham f := by
  induction hf with
  | oracle => exact cobham_atom_of_pEqNP hP
  | id => exact .id
  | nil => exact .nil
  | cons b => exact .cons b
  | fst => exact .fst
  | snd => exact .snd
  | smash => exact .smash
  | comp _ _ hf hg => exact .comp hf hg
  | pair _ _ hf hg => exact .pair hf hg
  | lrn _ _ _ _ hb hg hh₀ hh₁ hk => exact .lrn hg hh₀ hh₁ hk hb

/-- **Relativized consistency (a record, not a relativization theorem).** Let `Φ O` be a
property that, for every added base piece `O`, is closed under the closure rules of Cobham's class and contains
`O` (`WorldClosedWith O (Φ O)`). Then, with `O := indicator OneInThreeSAT`:
positive 1-in-3-SAT is a program of the relativized class (`cobhamWith_atom`); every program of that class
has `Φ O`; and `Φ` cannot exclude positive 1-in-3-SAT (resp. the SAT indicator,
`no_oracleUniform_invariant`) for every oracle. Hence an
argument which uses only these closure fields, uniformly in the oracle, cannot separate positive
1-in-3-SAT from Cobham's class. The proof is the instantiation; no oracle `P` vs `NP` statement is
involved. -/
theorem relativized_consistency (Φ : (Word → Word) → (Word → Word) → Prop)
    (hΦ : ∀ O, WorldClosedWith O (Φ O)) :
    CobhamWith (indicator OneInThreeSAT) (indicator OneInThreeSAT) ∧
      (∀ f, CobhamWith (indicator OneInThreeSAT) f → Φ (indicator OneInThreeSAT) f) ∧
      (¬ ∀ O, ¬ Φ O (indicator OneInThreeSAT)) ∧ (¬ ∀ O, ¬ Φ O satIndicator) :=
  ⟨cobhamWith_atom, fun _ hf => (hΦ _).sub hf,
    fun h => h _ (hΦ (indicator OneInThreeSAT)).2, no_oracleUniform_invariant Φ hΦ⟩

/-- The hypothesis of `relativized_consistency` is satisfiable (the trivial property). -/
example : CobhamWith (indicator OneInThreeSAT) (indicator OneInThreeSAT) ∧
    (∀ f, CobhamWith (indicator OneInThreeSAT) f → True) ∧
    (¬ ∀ _O : Word → Word, ¬ True) ∧ (¬ ∀ _O : Word → Word, ¬ True) :=
  relativized_consistency (fun _ _ => True) fun _ =>
    ⟨⟨{ P := fun _ => True, base_id := trivial, base_nil := trivial,
        base_cons := fun _ => trivial, base_fst := trivial, base_snd := trivial,
        base_smash := trivial, comp := fun _ _ => trivial, pair := fun _ _ => trivial,
        lrn := fun _ _ _ _ _ => trivial }, rfl⟩, trivial⟩

end

end PNP.Machine.CobhamFP
end

/-! ## Source file `CobhamLean/Machine/Schaefer/Template.lean` (module `CobhamLean.Machine.Schaefer.Template`). -/

section
/-!
# Boolean templates and the six Schaefer operations

* `BRel`: a Boolean relation of arity `k ≤ 3`, given by its truth table `Fin (2 ^ k) → Bool`,
  indexed by the big-endian value `bitsVal` of a tuple (on three bits this is `bitIndex` of
  `Machine/SizeCurve.lean`). `BRel.eval R t` is `false` unless `t` has length `R.arity`.
* `Template`: a finite list of such relations.
* `Preserves op R`: the ternary operation `op` maps any three tuples of `R`, coordinatewise,
  into `R`. `Pol Γ op`: `op` preserves every relation of `Γ`.
* `SchaeferOp`: the six operations constant `0`, constant `1`, `∧`, `∨`, majority, minority
  (`x ⊕ y ⊕ z`). Each is read as a ternary operation (`SchaeferOp.apply`); for the constants
  and the binary operations the unused arguments are ignored, which gives the same preservation
  condition as the unary or binary operation.
* `SchaeferTractable Γ`: some Schaefer operation preserves every relation of `Γ`.

All of these are decidable by a finite enumeration (`preserves_iff_preservesB`,
`schaeferTractable_iff`), and the classification of the four templates of interest is computed
by `decide` (`schaeferOps_atomΓ`, `schaeferOps_twoSATΓ`, `schaeferOps_hornΓ`,
`schaeferOps_xorΓ`): positive 1-in-3-SAT `{oneInThree}` has none of the six operations; the 2-SAT, Horn and
XOR templates have exactly majority, `∧` and minority respectively.
-/

namespace PNP.Machine.Schaefer

/-! ### Relations and templates -/

theorem BRel.length_of_eval {R : BRel} {t : List Bool} (h : R.eval t = true) :
    t.length = R.arity := by
  unfold BRel.eval at h
  split at h
  · assumption
  · exact absurd h (by simp)

/-- The relation of arity `k` whose table at index `i` is `f i`. -/
def BRel.ofFun (k : ℕ) (hk : k ≤ 3) (f : ℕ → Bool) : BRel := ⟨k, hk, fun i => f i.val⟩

/-! ### Enumeration of tuples -/

/-- All bit lists of length `k`. -/
def boolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (boolLists k).flatMap fun t => [false :: t, true :: t]

theorem mem_boolLists : ∀ {k : ℕ} {t : List Bool}, t ∈ boolLists k ↔ t.length = k
  | 0, t => by cases t <;> simp [boolLists]
  | k + 1, [] => by simp [boolLists]
  | k + 1, b :: t => by
    simp only [boolLists, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      List.length_cons, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨s, hs, h | h⟩ <;>
      · obtain ⟨-, rfl⟩ := List.cons.inj h
        exact mem_boolLists.1 hs
    · intro h
      refine ⟨t, mem_boolLists.2 h, ?_⟩
      cases b <;> simp

/-! ### Polymorphisms -/

/-- Coordinatewise application of a ternary operation to three bit lists. -/
def map3 (op : Bool → Bool → Bool → Bool) : List Bool → List Bool → List Bool → List Bool
  | a :: l₁, b :: l₂, c :: l₃ => op a b c :: map3 op l₁ l₂ l₃
  | _, _, _ => []

/-- `op` preserves `R`: applied coordinatewise to any three tuples of `R`, it gives a tuple
of `R`. -/
def Preserves (op : Bool → Bool → Bool → Bool) (R : BRel) : Prop :=
  ∀ r₁ r₂ r₃ : List Bool, R.eval r₁ = true → R.eval r₂ = true → R.eval r₃ = true →
    R.eval (map3 op r₁ r₂ r₃) = true

/-- `op` is a polymorphism of the template `Γ`: it preserves every relation of `Γ`. -/
def Pol (Γ : Template) (op : Bool → Bool → Bool → Bool) : Prop :=
  ∀ R ∈ Γ, Preserves op R

/-- Boolean form of `Preserves`, by enumeration of the tuples of length `R.arity`. -/
def preservesB (op : Bool → Bool → Bool → Bool) (R : BRel) : Bool :=
  (boolLists R.arity).all fun r₁ => (boolLists R.arity).all fun r₂ =>
    (boolLists R.arity).all fun r₃ =>
      !(R.eval r₁ && R.eval r₂ && R.eval r₃) || R.eval (map3 op r₁ r₂ r₃)

theorem preserves_iff_preservesB (op : Bool → Bool → Bool → Bool) (R : BRel) :
    Preserves op R ↔ preservesB op R = true := by
  simp only [preservesB, List.all_eq_true, mem_boolLists, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff]
  constructor
  · intro h r₁ _ r₂ _ r₃ _
    by_cases h₁ : R.eval r₁ = true
    · by_cases h₂ : R.eval r₂ = true
      · by_cases h₃ : R.eval r₃ = true
        · exact Or.inr (h r₁ r₂ r₃ h₁ h₂ h₃)
        · exact Or.inl (Or.inr (by simpa using h₃))
      · exact Or.inl (Or.inl (Or.inr (by simpa using h₂)))
    · exact Or.inl (Or.inl (Or.inl (by simpa using h₁)))
  · intro h r₁ r₂ r₃ h₁ h₂ h₃
    rcases h r₁ (BRel.length_of_eval h₁) r₂ (BRel.length_of_eval h₂) r₃
        (BRel.length_of_eval h₃) with ((h | h) | h) | h
    · simp [h₁] at h
    · simp [h₂] at h
    · simp [h₃] at h
    · exact h

/-- Boolean form of `Pol`. -/
def polB (Γ : Template) (op : Bool → Bool → Bool → Bool) : Bool :=
  Γ.all fun R => preservesB op R

theorem pol_iff_polB (Γ : Template) (op : Bool → Bool → Bool → Bool) :
    Pol Γ op ↔ polB Γ op = true := by
  simp only [Pol, polB, List.all_eq_true, preserves_iff_preservesB]

/-! ### The six Schaefer operations -/

/-- The six operations of Schaefer's tractable cases: constant `0` (0-valid), constant `1`
(1-valid), `∧` (Horn), `∨` (dual Horn), majority (bijunctive), minority (affine). -/
inductive SchaeferOp
  | zero
  | one
  | and
  | or
  | maj
  | minority
  deriving DecidableEq, Repr

/-- Each Schaefer operation as a ternary Boolean operation. -/
def SchaeferOp.apply : SchaeferOp → Bool → Bool → Bool → Bool
  | .zero => fun _ _ _ => false
  | .one => fun _ _ _ => true
  | .and => fun x y _ => x && y
  | .or => fun x y _ => x || y
  | .maj => fun x y z => (x && y) || (y && z) || (x && z)
  | .minority => fun x y z => Bool.xor x (Bool.xor y z)

/-- The list of the six operations. -/
def SchaeferOp.all : List SchaeferOp := [.zero, .one, .and, .or, .maj, .minority]

theorem SchaeferOp.mem_all (o : SchaeferOp) : o ∈ SchaeferOp.all := by
  cases o <;> simp [SchaeferOp.all]

/-- **Schaefer tractability** (polymorphism form): one of the six operations is a polymorphism
of every relation of `Γ`. -/
def SchaeferTractable (Γ : Template) : Prop :=
  ∃ o : SchaeferOp, Pol Γ o.apply

/-- The Schaefer operations that are polymorphisms of `Γ`, in the order of `SchaeferOp.all`. -/
def schaeferOps (Γ : Template) : List SchaeferOp :=
  SchaeferOp.all.filter fun o => polB Γ o.apply

theorem mem_schaeferOps {Γ : Template} {o : SchaeferOp} :
    o ∈ schaeferOps Γ ↔ Pol Γ o.apply := by
  simp [schaeferOps, SchaeferOp.mem_all, pol_iff_polB]

theorem schaeferTractable_iff (Γ : Template) : SchaeferTractable Γ ↔ schaeferOps Γ ≠ [] := by
  rw [Ne, List.eq_nil_iff_forall_not_mem]
  simp only [not_forall, not_not, mem_schaeferOps, SchaeferTractable]

/-! ### Positive 1-in-3-SAT and the three control templates -/

theorem atomRel_eval (a b c : Bool) :
    atomRel.eval [a, b, c] = CobhamFP.oneInThree (CobhamFP.bitIndex a b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- `x` (unary, table `10` from index `1` down). -/
def posRel : BRel := .ofFun 1 (by omega) fun i => i == 1

/-- `¬ x`. -/
def negRel : BRel := .ofFun 1 (by omega) fun i => i == 0

/-- `x ∨ y` (false only at index `0`). -/
def or2Rel : BRel := .ofFun 2 (by omega) fun i => i != 0

/-- `x ∨ ¬ y` (false only at `(x, y) = (0, 1)`, index `1`). -/
def or2NegRel : BRel := .ofFun 2 (by omega) fun i => i != 1

/-- `¬ x ∨ y` (false only at `(1, 0)`, index `2`). -/
def impRel : BRel := .ofFun 2 (by omega) fun i => i != 2

/-- `¬ x ∨ ¬ y` (false only at index `3`). -/
def nand2Rel : BRel := .ofFun 2 (by omega) fun i => i != 3

/-- `¬ x ∨ ¬ y ∨ z` (false only at `(1, 1, 0)`, index `6`). -/
def horn3Rel : BRel := .ofFun 3 (by omega) fun i => i != 6

/-- `¬ x ∨ ¬ y ∨ ¬ z` (false only at index `7`). -/
def nand3Rel : BRel := .ofFun 3 (by omega) fun i => i != 7

/-- `x ⊕ y = 0`. -/
def eqRel : BRel := .ofFun 2 (by omega) fun i => i == 0 || i == 3

/-- `x ⊕ y = 1`. -/
def neqRel : BRel := .ofFun 2 (by omega) fun i => i == 1 || i == 2

/-- `x ⊕ y ⊕ z = 0`. -/
def xor3EvenRel : BRel := .ofFun 3 (by omega) fun i => i == 0 || i == 3 || i == 5 || i == 6

/-- `x ⊕ y ⊕ z = 1`. -/
def xor3OddRel : BRel := .ofFun 3 (by omega) fun i => i == 1 || i == 2 || i == 4 || i == 7

/-- **2-SAT template**: every clause of width at most `2` (up to the order of the arguments). -/
def twoSATΓ : Template := [posRel, negRel, or2Rel, or2NegRel, nand2Rel]

/-- **Horn template**: every clause of width at most `3` with at most one positive literal (up
to the order of the arguments). -/
def hornΓ : Template := [posRel, negRel, impRel, nand2Rel, horn3Rel, nand3Rel]

/-- **XOR template**: every parity equation on at most three variables. -/
def xorΓ : Template := [posRel, negRel, eqRel, neqRel, xor3EvenRel, xor3OddRel]

/-! The tables say what the docstrings say. -/

theorem or2Rel_eval (x y : Bool) : or2Rel.eval [x, y] = (x || y) := by
  cases x <;> cases y <;> rfl

theorem or2NegRel_eval (x y : Bool) : or2NegRel.eval [x, y] = (x || !y) := by
  cases x <;> cases y <;> rfl

theorem impRel_eval (x y : Bool) : impRel.eval [x, y] = (!x || y) := by
  cases x <;> cases y <;> rfl

theorem nand2Rel_eval (x y : Bool) : nand2Rel.eval [x, y] = (!x || !y) := by
  cases x <;> cases y <;> rfl

theorem horn3Rel_eval (x y z : Bool) : horn3Rel.eval [x, y, z] = (!x || !y || z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem nand3Rel_eval (x y z : Bool) : nand3Rel.eval [x, y, z] = (!x || !y || !z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem eqRel_eval (x y : Bool) : eqRel.eval [x, y] = !(Bool.xor x y) := by
  cases x <;> cases y <;> rfl

theorem neqRel_eval (x y : Bool) : neqRel.eval [x, y] = Bool.xor x y := by
  cases x <;> cases y <;> rfl

theorem xor3EvenRel_eval (x y z : Bool) :
    xor3EvenRel.eval [x, y, z] = !(Bool.xor x (Bool.xor y z)) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem xor3OddRel_eval (x y z : Bool) :
    xor3OddRel.eval [x, y, z] = Bool.xor x (Bool.xor y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem posRel_eval (x : Bool) : posRel.eval [x] = x := by cases x <;> rfl

theorem negRel_eval (x : Bool) : negRel.eval [x] = !x := by cases x <;> rfl

/-! ### The classification, by `decide` -/

/-- **Positive 1-in-3-SAT has no Schaefer operation.** -/
theorem schaeferOps_atomΓ : schaeferOps atomΓ = [] := by decide

/-- The 2-SAT template has exactly majority. -/
theorem schaeferOps_twoSATΓ : schaeferOps twoSATΓ = [.maj] := by decide

/-- The Horn template has exactly `∧`. -/
theorem schaeferOps_hornΓ : schaeferOps hornΓ = [.and] := by decide

/-- The XOR template has exactly minority. -/
theorem schaeferOps_xorΓ : schaeferOps xorΓ = [.minority] := by decide

/-- **`atom_not_schaeferTractable`**: no Schaefer operation preserves positive 1-in-3. -/
theorem atom_not_schaeferTractable : ¬ SchaeferTractable atomΓ := by
  rw [schaeferTractable_iff, schaeferOps_atomΓ]
  exact fun h => h rfl

theorem pol_twoSATΓ_maj : Pol twoSATΓ SchaeferOp.maj.apply :=
  mem_schaeferOps.1 (by rw [schaeferOps_twoSATΓ]; simp)

theorem pol_hornΓ_and : Pol hornΓ SchaeferOp.and.apply :=
  mem_schaeferOps.1 (by rw [schaeferOps_hornΓ]; simp)

theorem pol_xorΓ_minority : Pol xorΓ SchaeferOp.minority.apply :=
  mem_schaeferOps.1 (by rw [schaeferOps_xorΓ]; simp)

theorem schaeferTractable_twoSATΓ : SchaeferTractable twoSATΓ := ⟨_, pol_twoSATΓ_maj⟩

theorem schaeferTractable_hornΓ : SchaeferTractable hornΓ := ⟨_, pol_hornΓ_and⟩

theorem schaeferTractable_xorΓ : SchaeferTractable xorΓ := ⟨_, pol_xorΓ_minority⟩

end PNP.Machine.Schaefer
end

/-! ## Source file `CobhamLean/Machine/Schaefer/CSP.lean` (module `CobhamLean.Machine.Schaefer.CSP`). -/

section
/-!
# `CSP(Γ)` as a language under the vendored SAT encoding

An instance of `CSP(Γ)` is a vendored CNF formula `f`, read clause by clause as constraints:

* the number `relIdx c` of leading negative literals of a clause `c` selects the relation
  `Γ[relIdx c]`;
* the remaining literals (`body c`) must all be positive, their variables (`scope c`) are the
  arguments of the constraint, there are exactly `arity` of them, and they are distinct.

`CSP Γ` is the set of codes `SAT.encode f` of instances with an assignment satisfying every
constraint. A clause of positive literals has `relIdx = 0`, so for a one-relation template a
positive clause is a constraint on the first (only) relation; in particular
`CSP atomΓ = OneInThreeSAT` (`csp_atomΓ`), the positive 1-in-3-SAT language of
`Machine/Atom/Gadget.lean`.

**Convention.** The variables of one constraint are required to be distinct, as in
`OneInThreeSAT` (`IsPositiveThreeCNF`). Schaefer's `SAT(S)` (STOC 1978) allows repeated
variables in a constraint. The two agree on positive 1-in-3-SAT (that is `csp_atomΓ`); for a general
template, repetitions amount to adding to `Γ` the relations obtained by identifying arguments,
which are preserved by the same operations.
-/

namespace PNP.Machine.Schaefer

open Complexity Complexity.SAT PNP.Machine.Atom

/-- A literal is a relation-selector mark when it is negative. -/
def isMark (l : Literal) : Bool := !l.positive

/-- The index of the relation of a constraint clause: its number of leading negative
literals. -/
def relIdx (c : Clause) : ℕ := (c.takeWhile isMark).length

/-- The argument literals of a constraint clause. -/
def body (c : Clause) : Clause := c.dropWhile isMark

/-- The argument variables of a constraint clause. -/
def scope (c : Clause) : List ℕ := (body c).map Literal.var

/-- A well-formed `Γ`-constraint: the selected relation exists, the arguments are positive,
distinct, and as many as its arity. -/
def ConstraintWF (Γ : Template) (c : Clause) : Prop :=
  ∃ R, Γ[relIdx c]? = some R ∧ (scope c).length = R.arity ∧ (scope c).Nodup ∧
    ∀ l ∈ body c, l.positive = true

/-- The constraint `c` holds under `a`. -/
def ConstraintHolds (Γ : Template) (a : Assignment) (c : Clause) : Prop :=
  ∃ R, Γ[relIdx c]? = some R ∧ R.eval ((scope c).map a) = true

/-- Every clause of `f` is a well-formed `Γ`-constraint. -/
def IsInstance (Γ : Template) (f : CNF) : Prop := ∀ c ∈ f, ConstraintWF Γ c

/-- Some assignment satisfies every constraint of `f`. -/
def CSPSatisfiable (Γ : Template) (f : CNF) : Prop := ∃ a, ∀ c ∈ f, ConstraintHolds Γ a c

/-- **`CSP(Γ)`**: the codes `SAT.encode f` of satisfiable `Γ`-instances. -/
def CSP (Γ : Template) : Language :=
  fun w => ∃ f, encode f = w ∧ IsInstance Γ f ∧ CSPSatisfiable Γ f

theorem csp_encode_iff (Γ : Template) (f : CNF) :
    CSP Γ (encode f) ↔ IsInstance Γ f ∧ CSPSatisfiable Γ f := by
  constructor
  · rintro ⟨g, hg, h1, h2⟩
    rw [encode_injective g f hg] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨f, rfl, h1, h2⟩

/-! ### Positive clauses -/

theorem relIdx_body_of_pos {c : Clause} (h : ∀ l ∈ c, l.positive = true) :
    relIdx c = 0 ∧ body c = c := by
  cases c with
  | nil => exact ⟨rfl, rfl⟩
  | cons l t =>
    have hl : isMark l = false := by simp [isMark, h l (by simp)]
    simp [relIdx, body, hl]

theorem body_of_relIdx_eq_zero {c : Clause} (h : relIdx c = 0) : body c = c := by
  cases c with
  | nil => rfl
  | cons l t =>
    cases hl : isMark l
    · simp [body, hl]
    · simp [relIdx, hl] at h

theorem atomΓ_getElem?_eq_some {i : ℕ} {R : BRel} : atomΓ[i]? = some R ↔ i = 0 ∧ R = atomRel := by
  cases i with
  | zero => simp [atomΓ, eq_comm]
  | succ n => simp [atomΓ]

theorem constraintWF_atomΓ_iff (c : Clause) :
    ConstraintWF atomΓ c ↔
      c.length = 3 ∧ (c.map Literal.var).Nodup ∧ ∀ l ∈ c, l.positive = true := by
  constructor
  · rintro ⟨R, hR, hlen, hnd, hpos⟩
    obtain ⟨h0, rfl⟩ := atomΓ_getElem?_eq_some.1 hR
    have hb := body_of_relIdx_eq_zero h0
    rw [scope, hb] at hlen hnd
    rw [hb] at hpos
    exact ⟨by simpa [atomRel] using hlen, hnd, hpos⟩
  · rintro ⟨hlen, hnd, hpos⟩
    obtain ⟨h0, hb⟩ := relIdx_body_of_pos hpos
    refine ⟨atomRel, atomΓ_getElem?_eq_some.2 ⟨h0, rfl⟩, ?_, ?_, ?_⟩
    · rw [scope, hb]; simpa [atomRel] using hlen
    · rw [scope, hb]; exact hnd
    · rw [hb]; exact hpos

theorem constraintHolds_atomΓ_iff (a : Assignment) {c : Clause} (hlen : c.length = 3)
    (hpos : ∀ l ∈ c, l.positive = true) : ConstraintHolds atomΓ a c ↔ ExactlyOne a c := by
  obtain ⟨h0, hb⟩ := relIdx_body_of_pos hpos
  have key : atomRel.eval ((scope c).map a) = true ↔ ExactlyOne a c := by
    rw [scope, hb]
    match c, hlen with
    | [⟨x, s₁⟩, ⟨y, s₂⟩, ⟨z, s₃⟩], _ =>
      have h₁ : s₁ = true := hpos ⟨x, s₁⟩ (by simp)
      have h₂ : s₂ = true := hpos ⟨y, s₂⟩ (by simp)
      have h₃ : s₃ = true := hpos ⟨z, s₃⟩ (by simp)
      subst h₁ h₂ h₃
      rw [exactlyOne_iff_oneInThree, ← atomRel_eval]
      rfl
  constructor
  · rintro ⟨R, hR, he⟩
    obtain ⟨-, rfl⟩ := atomΓ_getElem?_eq_some.1 hR
    exact key.1 he
  · intro h
    exact ⟨atomRel, atomΓ_getElem?_eq_some.2 ⟨h0, rfl⟩, key.2 h⟩

/-- **Positive 1-in-3-SAT coincides with positive 1-in-3-SAT**: `CSP {oneInThree}` is the language
`OneInThreeSAT` of `Machine/Atom/Gadget.lean`, as a language on the same vendored codes. -/
theorem csp_atomΓ : CSP atomΓ = OneInThreeSAT := by
  funext w
  apply propext
  constructor
  · rintro ⟨f, rfl, hI, a, ha⟩
    have hP : IsPositiveThreeCNF f := fun c hc => (constraintWF_atomΓ_iff c).1 (hI c hc)
    refine (oneInThreeSAT_encode_iff f).2 ⟨hP, a, fun c hc => ?_⟩
    exact (constraintHolds_atomΓ_iff a (hP c hc).1 (hP c hc).2.2).1 (ha c hc)
  · rintro ⟨f, rfl, hP, a, ha⟩
    refine ⟨f, rfl, fun c hc => (constraintWF_atomΓ_iff c).2 (hP c hc), a, fun c hc => ?_⟩
    exact (constraintHolds_atomΓ_iff a (hP c hc).1 (hP c hc).2.2).2 (ha c hc)

/-- Non-vacuity: a Horn instance `¬x₀ ∨ ¬x₁ ∨ x₂` (relation index `4` of `hornΓ`, so four
selector marks, then the arguments `x₀, x₁, x₂`) is in `CSP hornΓ`. -/
example : CSP hornΓ (encode [[⟨0, false⟩, ⟨0, false⟩, ⟨0, false⟩, ⟨0, false⟩,
    P 0, P 1, P 2]]) := by
  refine (csp_encode_iff _ _).2 ⟨fun c hc => ?_, fun _ => false, fun c hc => ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc <;> subst hc
  · exact ⟨horn3Rel, rfl, rfl, by decide, by decide⟩
  · exact ⟨horn3Rel, rfl, rfl⟩

end PNP.Machine.Schaefer
end

/-! ## Source file `CobhamLean/Machine/Schaefer.lean` (module `CobhamLean.Machine.Schaefer`). -/

section
/-!
# Separating properties in Schaefer form

The statement `Nonempty WorldInvariant` (equivalent to `¬ PEqNP`) asks for a
property of Cobham functions that the SAT indicator lacks. This file restates the part of it that
concerns positive 1-in-3-SAT in a form that **distinguishes** the NP-complete template, positive 1-in-3, from the
polynomial controls 2-SAT, Horn-SAT and XOR-SAT: the controls have a Schaefer polymorphism
(majority, `∧`, minority) and positive 1-in-3-SAT has none (`Machine/Schaefer/Template.lean`, by `decide`).
The hypothesis studied here says: *a Cobham program for a Boolean CSP forces a Schaefer polymorphism of
its template.*

* S1 (`Machine/Schaefer/Template.lean`, `Machine/Schaefer/CSP.lean`): templates of relations of
  arity `≤ 3`; `CSP Γ` on the vendored `SAT.encode` codes; `csp_atomΓ : CSP atomΓ =
  OneInThreeSAT`.
* S2 (`Machine/Schaefer/Template.lean`): `Pol`, `SchaeferOp`, `SchaeferTractable`;
  `atom_not_schaeferTractable`; `pol_twoSATΓ_maj`, `pol_hornΓ_and`, `pol_xorΓ_minority`; the
  full lists `schaeferOps_*`.
* S3 (here): the tractable direction for the three controls, with the Cobham facts as the fields
  of `ControlTemplatesCobham` (hypotheses, not proved here; see its docstring).
* S4 (here): `SchaeferExtraction` (all templates) and `AtomExtraction` (positive 1-in-3-SAT only), with
  `not_pEqNP_of_schaeferExtraction` and `atomExtraction_iff_not_pEqNP`. The hypothesis itself,
  `schaefer_extraction`, is in `Machine/SchaeferOpen.lean`.

**Cited, not formalized.** Schaefer's dichotomy (T. J. Schaefer, *The complexity of
satisfiability problems*, STOC 1978, Theorem 2.1; polymorphism form by Jeavons–Cohen–Gyssens,
J. ACM 44 (1997)): `SAT(Γ)` is in P when `Γ` has one of the six operations, NP-complete
otherwise. Neither half is formalized here, except the tractable half for the three control
templates as hypotheses (S3) and the hardness half for positive 1-in-3-SAT (`oneInThreeSAT_np_complete`).
Neither `PEqNP` nor its negation is asserted.
-/

namespace PNP.Machine.Schaefer

open Complexity PNP.Machine PNP.Machine.CobhamFP PNP.Machine.Atom

noncomputable section

/-! ### S3: the tractable direction for the controls -/

/-- The three control templates. -/
def controlTemplates : List Template := [twoSATΓ, hornΓ, xorΓ]

/-- Every control template has a Schaefer operation (majority, `∧`, minority), proved by
`decide`. -/
theorem schaeferTractable_of_mem_controlTemplates {Γ : Template} (h : Γ ∈ controlTemplates) :
    SchaeferTractable Γ := by
  simp only [controlTemplates, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact schaeferTractable_twoSATΓ
  · exact schaeferTractable_hornΓ
  · exact schaeferTractable_xorΓ

/-- **Hypotheses (S3): the controls are Cobham programs.** The indicators of `CSP twoSATΓ`,
`CSP hornΓ`, `CSP xorΓ` (vendored `SAT.encode` codes, `Machine/Schaefer/CSP.lean`) are Cobham
functions.

These are the statements the controls track `Machine/Controls/` is to supply as `cobham_twoSAT`,
`cobham_hornSAT`, `cobham_xorSAT`. At the time of writing only `cobham_hornSAT`
(`Machine/Controls/Cobham.lean`) has landed, and it is about the language `Controls.HornSAT` of
the fixed-width layout, not about `CSP hornΓ` on `SAT.encode` codes; a polynomial-time
translation between the two encodings would discharge the field `horn`. All three fields are
true (each language is in P by the standard algorithms: implication-graph 2-SAT, unit
propagation, Gaussian elimination over GF(2)), but none is proved here. -/
structure ControlTemplatesCobham : Prop where
  /-- To be supplied by `cobham_twoSAT`. -/
  twoSAT : Cobham (indicator (CSP twoSATΓ))
  /-- To be supplied by `cobham_hornSAT` and an encoding translation. -/
  horn : Cobham (indicator (CSP hornΓ))
  /-- To be supplied by `cobham_xorSAT`. -/
  xor : Cobham (indicator (CSP xorΓ))

/-- **The tractable direction on the controls** (conditional on `ControlTemplatesCobham`): each
control template is a Cobham program and has a Schaefer polymorphism. Schaefer's full tractable
direction (all six operations, all templates) is cited, not formalized. -/
theorem controls_tractable (h : ControlTemplatesCobham) :
    ∀ Γ ∈ controlTemplates, Cobham (indicator (CSP Γ)) ∧ SchaeferTractable Γ := by
  intro Γ hΓ
  refine ⟨?_, schaeferTractable_of_mem_controlTemplates hΓ⟩
  simp only [controlTemplates, List.mem_cons, List.not_mem_nil, or_false] at hΓ
  rcases hΓ with rfl | rfl | rfl
  · exact h.twoSAT
  · exact h.horn
  · exact h.xor

/-! ### S4: the distinguishing hypothesis -/

/-- **Schaefer extraction** (all templates): a Cobham program for `CSP Γ` forces a Schaefer
polymorphism of `Γ`.

Under `¬ PEqNP` this is the hardness half of Schaefer's theorem (Schaefer 1978, Theorem 2.1:
without one of the six operations `CSP Γ` is NP-complete, hence not in P), cited, not
formalized; with the distinct-variable convention of `CSP` (`Machine/Schaefer/CSP.lean`) it
additionally needs that convention not to change the classification, which holds for positive 1-in-3-SAT
(`csp_atomΓ`) and is not checked here for other templates. The value of this form: the hypothesis
names the feature that separates positive 1-in-3-SAT from the controls (a polymorphism), and invites
per-rule extraction: for each of the nine Cobham rules, how a polymorphism of the decided CSP is
read off the program. -/
def SchaeferExtraction : Prop :=
  ∀ Γ : Template, Cobham (indicator (CSP Γ)) → SchaeferTractable Γ

/-- **Atom extraction**: the specialization of `SchaeferExtraction` to positive 1-in-3-SAT. -/
def AtomExtraction : Prop :=
  Cobham (indicator OneInThreeSAT) → SchaeferTractable atomΓ

theorem atomExtraction_of_schaeferExtraction (h : SchaeferExtraction) : AtomExtraction := by
  intro hc
  exact h atomΓ (csp_atomΓ ▸ hc)

/-- The controls are not counterexamples to extraction: on every control template the
conclusion holds outright. -/
theorem extraction_controlTemplates :
    ∀ Γ ∈ controlTemplates, Cobham (indicator (CSP Γ)) → SchaeferTractable Γ :=
  fun _ hΓ _ => schaeferTractable_of_mem_controlTemplates hΓ

/-- Positive 1-in-3-SAT indicator is a Cobham program iff `PEqNP` (`oneInThreeSAT_np_complete`). -/
theorem cobham_oneInThree_iff_pEqNP : Cobham (indicator OneInThreeSAT) ↔ PEqNP :=
  (cobham_indicator_iff _).trans (inP_iff_pEqNP_of_npComplete oneInThreeSAT_np_complete)

/-- Since positive 1-in-3-SAT has no Schaefer operation, atom extraction says exactly that positive 1-in-3-SAT
indicator is not a Cobham program. -/
theorem atomExtraction_iff_not_cobham :
    AtomExtraction ↔ ¬ Cobham (indicator OneInThreeSAT) :=
  ⟨fun h hc => atom_not_schaeferTractable (h hc), fun h hc => absurd hc h⟩

/-- **Atom extraction is equivalent to `¬ PEqNP`.** (`⇒`: a Cobham program for positive 1-in-3-SAT would
give a Schaefer polymorphism of `{oneInThree}`, which has none. `⇐`: under `¬ PEqNP` the
premise is false.) -/
theorem atomExtraction_iff_not_pEqNP : AtomExtraction ↔ ¬ PEqNP :=
  atomExtraction_iff_not_cobham.trans (not_congr cobham_oneInThree_iff_pEqNP)

/-- Atom extraction is equivalent to `Nonempty WorldInvariant`. -/
theorem atomExtraction_iff_nonempty_worldInvariant : AtomExtraction ↔ Nonempty WorldInvariant :=
  atomExtraction_iff_not_cobham.trans not_cobham_oneInThree_iff

/-- **The bridge**: Schaefer extraction for all templates implies `¬ PEqNP`. -/
theorem not_pEqNP_of_schaeferExtraction (h : SchaeferExtraction) : ¬ PEqNP :=
  atomExtraction_iff_not_pEqNP.1 (atomExtraction_of_schaeferExtraction h)

/-- **The distinguishing feature, in one statement**: the Schaefer operations of the three
controls are exactly majority, `∧`, minority; positive 1-in-3-SAT has none; and extraction for positive 1-in-3-SAT is
equivalent to `¬ PEqNP`. -/
theorem distinguishing :
    schaeferOps twoSATΓ = [.maj] ∧ schaeferOps hornΓ = [.and] ∧
      schaeferOps xorΓ = [.minority] ∧ schaeferOps atomΓ = [] ∧
      (AtomExtraction ↔ ¬ PEqNP) :=
  ⟨schaeferOps_twoSATΓ, schaeferOps_hornΓ, schaeferOps_xorΓ, schaeferOps_atomΓ,
    atomExtraction_iff_not_pEqNP⟩

end

end PNP.Machine.Schaefer
end

/-! ## Source file `CobhamLean/Machine/BoolLP/Relaxation.lean` (module `CobhamLean.Machine.BoolLP.Relaxation`). -/

section
/-!
# The basic LP and affine relaxations of a Boolean CSP instance

Instances are those of `Machine/Schaefer/CSP.lean`: a vendored CNF `f` with `IsInstance Γ f`,
each clause `c` a constraint on the relation `Γ[relIdx c]` with argument variables `scope c`.

* **BLP** (`IsBLPSolution`): for every variable `x` a probability distribution `μ x` on `Bool`,
  and for every constraint `c` a rational probability distribution `w c` on the tuples of length
  `arity` that lies on the allowed tuples of its relation, with the marginal of `w c` at
  position `i` equal to `μ` of the `i`-th argument variable.
* **AIP** (`IsAIPSolution`): the same equalities over `ℤ`, with no sign condition: an integer
  affine combination (weights summing to `1`) of the allowed tuples of each constraint, with
  consistent integer marginals `ν`.
* **BLP+AIP** (`LPAffineAccepts`): a BLP solution `(w, μ)` and an AIP solution `(z, ν)` with the
  support of `(z, ν)` inside the support of `(w, μ)`.

**Relation to Brakensiek–Guruswami–Wrochna–Živný** (SIAM J. Comput. 49 (2020), *The power of
the combined basic LP and affine relaxation for promise CSPs*, Section 3, the algorithm
BLP+AIP). Their algorithm computes a relative-interior point `p` of the BLP polytope and accepts
iff BLP is feasible and AIP has a solution supported inside `supp p`. Since the support of a
relative-interior point is the union of the supports of all BLP solutions, and any one BLP
solution has support inside it, the condition is equivalent to the existential form used here
(*existential support form*): some BLP solution and some AIP solution with
`supp (z, ν) ⊆ supp (w, μ)`. This equivalence (convexity of the BLP polytope) is cited, not
formalized. Two further conventions, both harmless for existence: a constraint is indexed by the
clause itself, so repeated identical clauses share their weights (copying the weights of the
first occurrence turns any per-occurrence solution into one of this form); and the weights `w c t`,
`z c t` at tuples `t` outside `boolLists arity` are not read by the equations, and the support
condition is asked for every `t` (setting them to `0` gives it).

The weight families are total functions (`ℕ → Bool → ℚ` for the variables); a variable that
occurs in no constraint is constrained only by `μ x false + μ x true = 1`.
-/

namespace PNP.Machine.BoolLP

open Complexity Complexity.SAT PNP.Machine PNP.Machine.Schaefer

/-! ### Sums over the tuples of a given length -/

/-- The sum of `w` over all tuples of length `k`. -/
def total {α : Type} [AddCommMonoid α] (k : ℕ) (w : List Bool → α) : α :=
  ((boolLists k).map w).sum

/-- The marginal of `w` at position `i` and value `b`: the sum of `w` over the tuples of length
`k` whose `i`-th entry is `b`. -/
def marg {α : Type} [AddCommMonoid α] (k : ℕ) (w : List Bool → α) (i : ℕ) (b : Bool) : α :=
  (((boolLists k).filter fun t => t.getD i false == b).map w).sum

/-! ### The local conditions on one constraint -/

/-- BLP on one constraint of relation `R` with argument variables `vars`: `w` is a probability
distribution on the allowed tuples of `R` whose marginals are given by `μ`. -/
def BLPLocal (R : BRel) (vars : List ℕ) (w : List Bool → ℚ) (μ : ℕ → Bool → ℚ) : Prop :=
  (∀ t ∈ boolLists R.arity, 0 ≤ w t) ∧
    (∀ t ∈ boolLists R.arity, R.eval t = false → w t = 0) ∧
    total R.arity w = 1 ∧
    ∀ i < R.arity, ∀ b, marg R.arity w i b = μ (vars.getD i 0) b

/-- AIP on one constraint: `z` is an integer affine combination (weights summing to `1`, no
sign condition) of the allowed tuples of `R` whose marginals are given by `ν`. -/
def AIPLocal (R : BRel) (vars : List ℕ) (z : List Bool → ℤ) (ν : ℕ → Bool → ℤ) : Prop :=
  (∀ t ∈ boolLists R.arity, R.eval t = false → z t = 0) ∧
    total R.arity z = 1 ∧
    ∀ i < R.arity, ∀ b, marg R.arity z i b = ν (vars.getD i 0) b

/-! ### The relaxations of an instance -/

/-- A solution of the basic LP relaxation of the instance `f` of `CSP Γ`. -/
def IsBLPSolution (Γ : Template) (f : CNF) (w : Clause → List Bool → ℚ) (μ : ℕ → Bool → ℚ) :
    Prop :=
  (∀ x b, 0 ≤ μ x b) ∧ (∀ x, μ x false + μ x true = 1) ∧
    ∀ c ∈ f, ∃ R, Γ[relIdx c]? = some R ∧ BLPLocal R (scope c) (w c) μ

/-- A solution of the affine integer relaxation of the instance `f` of `CSP Γ`. -/
def IsAIPSolution (Γ : Template) (f : CNF) (z : Clause → List Bool → ℤ) (ν : ℕ → Bool → ℤ) :
    Prop :=
  (∀ x, ν x false + ν x true = 1) ∧
    ∀ c ∈ f, ∃ R, Γ[relIdx c]? = some R ∧ AIPLocal R (scope c) (z c) ν

/-- The support of the AIP solution `(z, ν)` lies inside the support of the BLP solution
`(w, μ)`. -/
def SupportIn (f : CNF) (z : Clause → List Bool → ℤ) (ν : ℕ → Bool → ℤ)
    (w : Clause → List Bool → ℚ) (μ : ℕ → Bool → ℚ) : Prop :=
  (∀ x b, ν x b ≠ 0 → 0 < μ x b) ∧ ∀ c ∈ f, ∀ t, z c t ≠ 0 → 0 < w c t

/-- BLP is feasible on `f`. -/
def BLPFeasible (Γ : Template) (f : CNF) : Prop := ∃ w μ, IsBLPSolution Γ f w μ

/-- AIP is feasible on `f`. -/
def AIPFeasible (Γ : Template) (f : CNF) : Prop := ∃ z ν, IsAIPSolution Γ f z ν

/-- **BLP+AIP accepts `f`** (existential support form of BGWZ 2020, see the module docstring):
a BLP solution and an AIP solution with the AIP support inside the BLP support. -/
def LPAffineAccepts (Γ : Template) (f : CNF) : Prop :=
  ∃ w μ z ν, IsBLPSolution Γ f w μ ∧ IsAIPSolution Γ f z ν ∧ SupportIn f z ν w μ

/-- **BLP+AIP solves `CSP Γ`**: on every instance it accepts exactly the satisfiable ones. -/
def LPAffineSolves (Γ : Template) : Prop :=
  ∀ f, IsInstance Γ f → (LPAffineAccepts Γ f ↔ CSPSatisfiable Γ f)

theorem LPAffineAccepts.blpFeasible {Γ : Template} {f : CNF} (h : LPAffineAccepts Γ f) :
    BLPFeasible Γ f := by
  obtain ⟨w, μ, -, -, hw, -, -⟩ := h
  exact ⟨w, μ, hw⟩

theorem LPAffineAccepts.aipFeasible {Γ : Template} {f : CNF} (h : LPAffineAccepts Γ f) :
    AIPFeasible Γ f := by
  obtain ⟨-, -, z, ν, -, hz, -⟩ := h
  exact ⟨z, ν, hz⟩

/-! ### Soundness: a satisfying assignment gives point masses -/

theorem boolLists_nodup : ∀ k, (boolLists k).Nodup
  | 0 => by simp [boolLists]
  | k + 1 => by
    rw [boolLists, List.nodup_flatMap]
    refine ⟨fun t _ => by simp, (boolLists_nodup k).pairwise_of_forall_ne fun a _ b _ hab => ?_⟩
    simp [Ne.symm hab]

/-- The sum of a point mass over a duplicate-free list. -/
theorem sum_map_point {α : Type} [AddCommMonoid α] {l : List (List Bool)} (hl : l.Nodup)
    (s : List Bool) (v : α) :
    (l.map fun t => if t = s then v else 0).sum = if s ∈ l then v else 0 := by
  rw [← List.sum_toFinset _ hl, Finset.sum_ite_eq']
  simp

/-- The point mass at `s` as a weight function. -/
def point {α : Type} [Zero α] [One α] (s : List Bool) : List Bool → α :=
  fun t => if t = s then 1 else 0

theorem total_point {α : Type} [AddCommMonoid α] [One α] {k : ℕ} {s : List Bool}
    (hs : s.length = k) : total k (point s : List Bool → α) = 1 := by
  unfold total point
  rw [sum_map_point (boolLists_nodup k)]
  simp [mem_boolLists.2 hs]

theorem marg_point {α : Type} [AddCommMonoid α] [One α] {k : ℕ} {s : List Bool}
    (hs : s.length = k) (i : ℕ) (b : Bool) :
    marg k (point s : List Bool → α) i b = if s.getD i false = b then 1 else 0 := by
  unfold marg point
  rw [sum_map_point ((boolLists_nodup k).filter _)]
  simp [List.mem_filter, mem_boolLists.2 hs]

/-- **Soundness of BLP+AIP**: a satisfiable instance is accepted (point masses at a satisfying
assignment). -/
theorem lpAffineAccepts_of_satisfiable {Γ : Template} {f : CNF} (hI : IsInstance Γ f)
    (hs : CSPSatisfiable Γ f) : LPAffineAccepts Γ f := by
  obtain ⟨a, ha⟩ := hs
  have key : ∀ c ∈ f, ∃ R, Γ[relIdx c]? = some R ∧ ((scope c).map a).length = R.arity ∧
      R.eval ((scope c).map a) = true := by
    intro c hc
    obtain ⟨R, hR, hlen, -, -⟩ := hI c hc
    obtain ⟨R', hR', he⟩ := ha c hc
    rw [hR] at hR'
    cases hR'
    exact ⟨R, hR, by simpa using hlen, he⟩
  have hget : ∀ c ∈ f, ∀ R : BRel, ((scope c).map a).length = R.arity → ∀ i < R.arity, ∀ b,
      ((((scope c).map a).getD i false = b) ↔ (a ((scope c).getD i 0) = b)) := by
    intro c _ R hlen i hi b
    have hi' : i < (scope c).length := by rw [List.length_map] at hlen; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']
  refine ⟨fun c => point ((scope c).map a), fun x b => if a x = b then 1 else 0,
    fun c => point ((scope c).map a), fun x b => if a x = b then 1 else 0, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x b; show (0 : ℚ) ≤ if a x = b then 1 else 0; split_ifs <;> norm_num
  · intro x; show ((if a x = false then 1 else 0) + if a x = true then 1 else 0) = _
    cases a x <;> simp
  · intro c hc
    obtain ⟨R, hR, hlen, he⟩ := key c hc
    refine ⟨R, hR, fun t _ => ?_, fun t _ ht => ?_, total_point hlen, fun i hi b => ?_⟩
    · simp only [point]; split_ifs <;> norm_num
    · simp only [point]; split_ifs with h
      · rw [h, he] at ht; exact absurd ht (by simp)
      · rfl
    · rw [marg_point hlen]
      simp only [hget c hc R hlen i hi b]
  · intro x; show ((if a x = false then 1 else 0) + if a x = true then 1 else 0) = _
    cases a x <;> simp
  · intro c hc
    obtain ⟨R, hR, hlen, he⟩ := key c hc
    refine ⟨R, hR, fun t _ ht => ?_, total_point hlen, fun i hi b => ?_⟩
    · simp only [point]; split_ifs with h
      · rw [h, he] at ht; exact absurd ht (by simp)
      · rfl
    · rw [marg_point hlen]
      simp only [hget c hc R hlen i hi b]
  · intro x b h; simp only at h ⊢; split_ifs at h ⊢ <;> simp_all
  · intro c _ t h; simp only [point] at h ⊢; split_ifs at h ⊢ <;> simp_all

/-- Under `LPAffineSolves`, only the completeness direction is in question: soundness always
holds. -/
theorem lpAffineSolves_iff (Γ : Template) :
    LPAffineSolves Γ ↔ ∀ f, IsInstance Γ f → LPAffineAccepts Γ f → CSPSatisfiable Γ f :=
  ⟨fun h f hI ha => (h f hI).1 ha,
    fun h f hI => ⟨h f hI, lpAffineAccepts_of_satisfiable hI⟩⟩

end PNP.Machine.BoolLP
end

/-! ## Source file `CobhamLean/Machine/BoolLP/Atom.lean` (module `CobhamLean.Machine.BoolLP.Atom`). -/

section
/-!
# BLP+AIP fails on positive 1-in-3-SAT: an explicit certificate

The instance `prism6` of positive 1-in-3 on six variables,
`(0,1,2) (0,1,3) (0,2,3) (0,4,5) (1,2,4)`
is

* unsatisfiable (`not_cspSatisfiable_prism6`, by `decide` over the `2⁶` assignments of the six
  variables);
* BLP-feasible with full support: every constraint uniform (`1/3`) on `{100, 010, 001}`, every
  variable `μ x = (2/3, 1/3)` (`isBLPSolution_prism6`);
* AIP-feasible: `ν x true = xval x` with `xval = (−1, 1, 1, 1, −1, 3)`, `ν x false = 1 − xval x`,
  and on a constraint with arguments `(u, v, w)` the weights `xval u, xval v, xval w` on
  `100, 010, 001` (`isAIPSolution_prism6`); each constraint sums to `1` because
  `xval u + xval v + xval w = 1` on all five constraints (`decide`).

The AIP support lies inside the BLP support since the BLP solution has full support on the
allowed tuples and on the variable values. Hence `lpAffineAccepts_prism6` and
`lpAffine_fails_atom : ¬ LPAffineSolves atomΓ`.
-/

namespace PNP.Machine.BoolLP

open Complexity Complexity.SAT PNP.Machine PNP.Machine.Schaefer PNP.Machine.Atom

/-- The six-variable certificate instance. -/
def prism6 : CNF :=
  [[P 0, P 1, P 2], [P 0, P 1, P 3], [P 0, P 2, P 3], [P 0, P 4, P 5], [P 1, P 2, P 4]]

theorem boolLists_three : boolLists 3 =
    [[false, false, false], [true, false, false], [false, true, false], [true, true, false],
      [false, false, true], [true, false, true], [false, true, true], [true, true, true]] := rfl

theorem isInstance_prism6 : IsInstance atomΓ prism6 := by
  intro c hc
  rw [constraintWF_atomΓ_iff]
  simp only [prism6, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

theorem not_cspSatisfiable_prism6 : ¬ CSPSatisfiable atomΓ prism6 := by
  rintro ⟨a, ha⟩
  have h : ∀ c ∈ prism6, ExactlyOne a c := fun c hc =>
    (constraintHolds_atomΓ_iff a ((constraintWF_atomΓ_iff c).1 (isInstance_prism6 c hc)).1
      ((constraintWF_atomΓ_iff c).1 (isInstance_prism6 c hc)).2.2).1 (ha c hc)
  simp only [prism6, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    exactlyOne_pos] at h
  revert h
  generalize a 0 = a0
  generalize a 1 = a1
  generalize a 2 = a2
  generalize a 3 = a3
  generalize a 4 = a4
  generalize a 5 = a5
  revert a0 a1 a2 a3 a4 a5
  decide

/-! ### The BLP part: the uniform point -/

/-- Uniform weight `1/3` on the three allowed tuples. -/
def wUnif : List Bool → ℚ := fun t => if atomRel.eval t then 1 / 3 else 0

/-- `μ x = (2/3, 1/3)` for every variable. -/
def μUnif : ℕ → Bool → ℚ := fun _ b => if b then 1 / 3 else 2 / 3

/-- The truth table of positive 1-in-3-SAT on the eight tuples. -/
theorem atomRel_evals :
    atomRel.eval [false, false, false] = false ∧ atomRel.eval [true, false, false] = true ∧
      atomRel.eval [false, true, false] = true ∧ atomRel.eval [true, true, false] = false ∧
      atomRel.eval [false, false, true] = true ∧ atomRel.eval [true, false, true] = false ∧
      atomRel.eval [false, true, true] = false ∧ atomRel.eval [true, true, true] = false := by
  decide

theorem atomRel_arity : atomRel.arity = 3 := rfl

theorem blpLocal_unif (vars : List ℕ) : BLPLocal atomRel vars wUnif μUnif := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := atomRel_evals
  refine ⟨fun t ht => ?_, fun t _ ht => ?_, ?_, fun i hi b => ?_⟩
  · simp only [wUnif]; split_ifs <;> norm_num
  · simp [wUnif, ht]
  · simp only [total, atomRel_arity, boolLists_three]
    simp [wUnif, e0, e1, e2, e3, e4, e5, e6, e7]
    norm_num
  · have hi : i < 3 := hi
    interval_cases i <;> cases b <;>
      · simp only [marg, atomRel_arity, boolLists_three]
        simp [wUnif, μUnif, e0, e1, e2, e3, e4, e5, e6, e7]
        try norm_num

/-! ### The AIP part: the integer point `(−1, 1, 1, 1, −1, 3)` -/

/-- The integer values of the AIP certificate on the variables. -/
def xval : ℕ → ℤ
  | 0 => -1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => -1
  | 5 => 3
  | _ => 0

/-- `ν x = (1 − xval x, xval x)`. -/
def νCert : ℕ → Bool → ℤ := fun x b => if b then xval x else 1 - xval x

/-- On a constraint with arguments `vars = [u, v, w]`: the weights `xval u, xval v, xval w` on
`100, 010, 001`. -/
def zCert (vars : List ℕ) : List Bool → ℤ := fun t =>
  if t = [true, false, false] then xval (vars.getD 0 0)
  else if t = [false, true, false] then xval (vars.getD 1 0)
  else if t = [false, false, true] then xval (vars.getD 2 0) else 0

theorem aipLocal_cert (u v w : ℕ) (h : xval u + xval v + xval w = 1) :
    AIPLocal atomRel [u, v, w] (zCert [u, v, w]) νCert := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := atomRel_evals
  refine ⟨fun t ht he => ?_, ?_, fun i hi b => ?_⟩
  · simp only [atomRel_arity, boolLists_three, List.mem_cons, List.not_mem_nil,
      or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [zCert]
  · simp only [total, atomRel, boolLists_three]
    simp [zCert]
    omega
  · have hi : i < 3 := hi
    interval_cases i <;> cases b <;>
      · simp only [marg, atomRel, boolLists_three]
        simp [zCert, νCert]
        try omega

theorem scope_pos (x y z : ℕ) : scope [P x, P y, P z] = [x, y, z] := by
  rw [scope, (relIdx_body_of_pos (c := [P x, P y, P z]) (by simp)).2]
  rfl

theorem relIdx_pos (x y z : ℕ) : relIdx [P x, P y, P z] = 0 :=
  (relIdx_body_of_pos (c := [P x, P y, P z]) (by simp)).1

/-- The AIP weights of the certificate, per clause. -/
def zPrism (c : Clause) : List Bool → ℤ := zCert (scope c)

theorem isBLPSolution_prism6 :
    IsBLPSolution atomΓ prism6 (fun _ => wUnif) μUnif := by
  refine ⟨fun x b => ?_, fun x => ?_, fun c hc => ?_⟩
  · simp only [μUnif]; split_ifs <;> norm_num
  · simp only [μUnif]; norm_num
  · simp only [prism6, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨atomRel, by rw [relIdx_pos]; rfl, blpLocal_unif _⟩

theorem isAIPSolution_prism6 : IsAIPSolution atomΓ prism6 zPrism νCert := by
  refine ⟨fun x => ?_, fun c hc => ?_⟩
  · simp only [νCert]; simp
  · simp only [prism6, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨atomRel, by rw [relIdx_pos]; rfl, by
        rw [zPrism, scope_pos]; exact aipLocal_cert _ _ _ (by decide)⟩

theorem supportIn_prism6 : SupportIn prism6 zPrism νCert (fun _ => wUnif) μUnif := by
  obtain ⟨-, e1, e2, -, e4, -, -, -⟩ := atomRel_evals
  refine ⟨fun x b _ => ?_, fun c _ t ht => ?_⟩
  · simp only [μUnif]; split_ifs <;> norm_num
  · simp only [zPrism, zCert] at ht
    simp only [wUnif]
    split_ifs at ht with h1 h2 h3 <;> first
      | exact absurd rfl ht
      | (subst_vars; simp only [e1, e2, e4, ite_true]; norm_num)

/-- **BLP+AIP accepts the unsatisfiable instance `prism6`.** -/
theorem lpAffineAccepts_prism6 : LPAffineAccepts atomΓ prism6 :=
  ⟨_, _, _, _, isBLPSolution_prism6, isAIPSolution_prism6, supportIn_prism6⟩

/-- **BLP+AIP does not solve positive 1-in-3-SAT.** -/
theorem lpAffine_fails_atom : ¬ LPAffineSolves atomΓ := fun h =>
  not_cspSatisfiable_prism6 ((h prism6 isInstance_prism6).1 lpAffineAccepts_prism6)

end PNP.Machine.BoolLP
end

/-! ## Source file `CobhamLean/Machine/BoolLP.lean` (module `CobhamLean.Machine.BoolLP`). -/

section
/-!
# The LP + affine limit of Boolean CSPs

This file states the combined basic LP and
affine relaxation BLP+AIP of Brakensiek–Guruswami–Wrochna–Živný, and the statement that every
Boolean template whose CSP is a Cobham program is solved by it.

* B1 (`Machine/BoolLP/Relaxation.lean`): `IsBLPSolution`, `IsAIPSolution`, `SupportIn`,
  `LPAffineAccepts` (existential support form of BGWZ, see that file), `LPAffineSolves Γ`;
  soundness `lpAffineAccepts_of_satisfiable`.
* B2 (`Machine/BoolLP/Atom.lean`): the six-variable certificate `prism6`, unsatisfiable and
  accepted; `lpAffine_fails_atom : ¬ LPAffineSolves atomΓ`.
* B3 (here): `BGWZCorollary`, the cited statement that BLP+AIP solves every Schaefer-tractable
  Boolean template, as a labelled hypothesis structure; `lpAffineSolves_controls` from it.
* B4 (here): `BooleanLPLimit`; `not_pEqNP_of_booleanLPLimit` (proved, unconditional);
  `atomExtraction_of_booleanLPLimit` (proved, unconditional);
  `booleanLPLimit_of_schaeferExtraction` and `booleanLPLimit_iff_not_pEqNP` (under the cited
  hypotheses).

**Why this form.** The right-hand side of `BooleanLPLimit` is one fixed, concrete
procedure (BLP+AIP), not a class of programs; showing that BLP+AIP fails on a template needs
only a finite certificate, as for positive 1-in-3-SAT (`lpAffine_fails_atom`). A counterexample to the limit
itself would also need a Cobham program for that template's CSP.

**Plainly**: `BooleanLPLimit ↔ ¬ PEqNP`. `⇒` is `not_pEqNP_of_booleanLPLimit` (proved). `⇐`
needs Schaefer's hardness half and the BGWZ corollary, both cited, not formalized
(`booleanLPLimit_iff_not_pEqNP` takes them as hypotheses). Neither `PEqNP` nor its negation is
asserted. Every relation of a `Template` has arity at most `3` by construction (`BRel.arity_le`).
-/

namespace PNP.Machine.BoolLP

open Complexity PNP.Machine PNP.Machine.CobhamFP PNP.Machine.Schaefer PNP.Machine.Atom

/-! ### B3: the cited tractable side -/

/-- **Hypothesis (B3), cited, not formalized: BLP+AIP solves every Schaefer-tractable Boolean
template.**

Source: Brakensiek–Guruswami–Wrochna–Živný, *The power of the combined basic LP and affine
relaxation for promise CSPs*, SIAM J. Comput. 49(6) (2020), arXiv:1907.04383v3, Theorem
`thm:char`: BLP+AIP solves (the decision version of) `CSP(Γ)` iff `Γ` has block-symmetric
polymorphisms of arbitrarily high width (for every `L`, a `(2L+1)`-ary one symmetric in two
blocks of sizes `L + 1` and `L`). Each of the six Schaefer operations gives such a family by
symmetric functions of every odd arity: the constants, `n`-ary `∧` and `∨`, `n`-ary majority
(for odd `n`, preserving every relation preserved by ternary majority) and `n`-ary parity. The
passage from the six operations to these families is the standard derivation (not formalized),
and the transfer to the distinct-variable convention of `CSP` and to the existential support
form of `LPAffineAccepts` is not checked here beyond the module docstrings. -/
structure BGWZCorollary : Prop where
  /-- BLP+AIP solves every template with a Schaefer polymorphism. -/
  solves : ∀ Γ : Template, SchaeferTractable Γ → LPAffineSolves Γ

/-- Under the cited corollary, BLP+AIP solves the three controls (2-SAT, Horn, XOR). -/
theorem lpAffineSolves_controls (h : BGWZCorollary) :
    ∀ Γ ∈ controlTemplates, LPAffineSolves Γ :=
  fun _ hΓ => h.solves _ (schaeferTractable_of_mem_controlTemplates hΓ)

/-! ### B4: the LP limit and the bridge -/

/-- **The Boolean LP limit**: every Boolean template (arity `≤ 3`) whose CSP indicator is a
class (Cobham) program is solved by BLP+AIP. -/
def BooleanLPLimit : Prop :=
  ∀ Γ : Template, Cobham (indicator (CSP Γ)) → LPAffineSolves Γ

/-- Under the LP limit positive 1-in-3-SAT indicator is not a Cobham program. -/
theorem not_cobham_atom_of_booleanLPLimit (h : BooleanLPLimit) :
    ¬ Cobham (indicator OneInThreeSAT) := fun hc =>
  lpAffine_fails_atom (h atomΓ (csp_atomΓ ▸ hc))

/-- **B4 (i), the bridge**: the Boolean LP limit implies `¬ PEqNP` (via `lpAffine_fails_atom`,
`csp_atomΓ` and the NP-completeness of positive 1-in-3-SAT, `oneInThreeSAT_np_complete`). -/
theorem not_pEqNP_of_booleanLPLimit (h : BooleanLPLimit) : ¬ PEqNP := fun hP =>
  not_cobham_atom_of_booleanLPLimit h (cobham_oneInThree_iff_pEqNP.2 hP)

/-- **B4 (ii), relation to Schaefer extraction, atom form**: the LP limit gives positive 1-in-3-SAT case of
`SchaeferExtraction` (`AtomExtraction`, `Machine/Schaefer.lean`). No hypothesis is needed: the
LP limit already refutes a Cobham program for positive 1-in-3-SAT. -/
theorem atomExtraction_of_booleanLPLimit (h : BooleanLPLimit) : AtomExtraction :=
  atomExtraction_iff_not_cobham.2 (not_cobham_atom_of_booleanLPLimit h)

/-- **B4 (ii), relation to Schaefer extraction, all templates**: under the cited BGWZ corollary,
Schaefer extraction implies the LP limit (a Cobham program forces a Schaefer polymorphism, which
BLP+AIP exploits). -/
theorem booleanLPLimit_of_schaeferExtraction (hB : BGWZCorollary) (h : SchaeferExtraction) :
    BooleanLPLimit :=
  fun Γ hc => hB.solves Γ (h Γ hc)

/-- **Hypothesis, cited, not formalized: Schaefer's hardness half under `¬ PEqNP`.** Schaefer,
*The complexity of satisfiability problems*, STOC 1978, Theorem 2.1 (polymorphism form:
Jeavons–Cohen–Gyssens, J. ACM 44 (1997)): a template with none of the six operations has an
NP-complete `CSP`, so under `¬ PEqNP` its indicator is not a Cobham program; with the
distinct-variable convention of `CSP` this is checked only for positive 1-in-3-SAT (`csp_atomΓ`). -/
def SchaeferHardness : Prop := ¬ PEqNP → SchaeferExtraction

/-- **The LP limit is equivalent to `¬ PEqNP`**, under the two cited hypotheses (needed only
for `⇐`). -/
theorem booleanLPLimit_iff_not_pEqNP (hB : BGWZCorollary) (hS : SchaeferHardness) :
    BooleanLPLimit ↔ ¬ PEqNP :=
  ⟨not_pEqNP_of_booleanLPLimit, fun h => booleanLPLimit_of_schaeferExtraction hB (hS h)⟩

/-- The LP limit holds on positive 1-in-3-SAT template iff positive 1-in-3-SAT indicator is not a Cobham program. -/
theorem booleanLPLimit_atom_iff :
    (Cobham (indicator (CSP atomΓ)) → LPAffineSolves atomΓ) ↔ ¬ PEqNP := by
  rw [csp_atomΓ]
  exact ⟨fun h hP => lpAffine_fails_atom (h (cobham_oneInThree_iff_pEqNP.2 hP)),
    fun h hc => absurd (cobham_oneInThree_iff_pEqNP.1 hc) h⟩

end PNP.Machine.BoolLP
end

/-! ## Source file `CobhamLean/Machine/BoolLP/Controls.lean` (module `CobhamLean.Machine.BoolLP.Controls`). -/

section
/-!
# BLP+AIP solves Horn and XOR: proofs replacing two cases of the cited corollary

The cited hypothesis `BGWZCorollary` (`Machine/BoolLP.lean`) is used by
`lpAffineSolves_controls` only on the three controls 2-SAT, Horn and XOR. Two of them are proved
here.

* **`∧`-closed templates (Horn)**, `lpAffineSolves_of_pol_and`: round a BLP solution `(w, μ)` by
  `a x = true ↔ μ x false = 0`. On a constraint, every tuple in the support of `w` is allowed;
  for each argument position `i` with `μ false > 0` some support tuple has `false` at `i`, and
  every support tuple has `true` at the positions with `μ false = 0`. The coordinatewise `∧` of
  at most three such tuples (arity `≤ 3`) is the rounded tuple, and it is allowed by closure
  under `∧`. Only the BLP part is used. `lpAffineSolves_horn` is the case `hornΓ`.
* **XOR**, `lpAffineSolves_xor`: round an AIP solution `(z, ν)` by `a x = true ↔ ν x true` odd.
  This is well defined from the integer marginal of the value `true` alone. On a parity
  constraint the weights `z` vanish off the allowed tuples and sum to `1`, and the sum of the
  marginals `ν · true` over the arguments is `total + 2 · (…)` or `2 · (…)`, which gives the
  parity of the rounded tuple (checked relation by relation). Only the AIP part is used.

`BGWZControls` collects what remains of the corollary for the controls: the 2-SAT field only.
`lpAffineSolves_controls_of_twoSAT` gives all three controls from it.
-/

namespace PNP.Machine.BoolLP

open Complexity Complexity.SAT PNP.Machine PNP.Machine.Schaefer

/-! ### Lists of bits -/

theorem length_map3 (op : Bool → Bool → Bool → Bool) :
    ∀ l₁ l₂ l₃ : List Bool, (map3 op l₁ l₂ l₃).length = min l₁.length (min l₂.length l₃.length)
  | a :: l₁, b :: l₂, c :: l₃ => by
    simp only [map3, List.length_cons, length_map3 op l₁ l₂ l₃]; omega
  | [], _, _ => by simp [map3]
  | _ :: _, [], _ => by simp [map3]
  | _ :: _, _ :: _, [] => by simp [map3]

theorem getD_map3 (op : Bool → Bool → Bool → Bool) :
    ∀ (l₁ l₂ l₃ : List Bool) (i : ℕ), i < l₁.length → i < l₂.length → i < l₃.length →
      (map3 op l₁ l₂ l₃).getD i false =
        op (l₁.getD i false) (l₂.getD i false) (l₃.getD i false)
  | a :: l₁, b :: l₂, c :: l₃, 0, _, _, _ => rfl
  | a :: l₁, b :: l₂, c :: l₃, i + 1, h₁, h₂, h₃ => by
    simp only [List.length_cons] at h₁ h₂ h₃
    exact getD_map3 op l₁ l₂ l₃ i (by omega) (by omega) (by omega)
  | [], _, _, _, h, _, _ => absurd h (by simp)
  | _ :: _, [], _, _, _, h, _ => absurd h (by simp)
  | _ :: _, _ :: _, [], _, _, _, h => absurd h (by simp)

theorem eq_of_getD {l₁ l₂ : List Bool} (hl : l₁.length = l₂.length)
    (h : ∀ i < l₁.length, l₁.getD i false = l₂.getD i false) : l₁ = l₂ := by
  refine List.ext_getElem hl fun i h₁ h₂ => ?_
  have := h i h₁
  rwa [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at this

theorem getD_map_of_lt {vars : List ℕ} (g : ℕ → Bool) {i : ℕ} (hi : i < vars.length) :
    (vars.map g).getD i false = g (vars.getD i 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
    List.getElem_map]

theorem exists_ne_zero_of_sum {α : Type} [AddCommMonoid α] {l : List (List Bool)}
    {w : List Bool → α} (h : (l.map w).sum ≠ 0) : ∃ t ∈ l, w t ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (List.sum_eq_zero fun x hx => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact hc t ht)

theorem eq_zero_of_sum {l : List (List Bool)} {w : List Bool → ℚ}
    (hnn : ∀ t ∈ l, 0 ≤ w t) (h : (l.map w).sum = 0) : ∀ t ∈ l, w t = 0 := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons] at h
    have h1 := hnn s (by simp)
    have h2 : 0 ≤ (l.map w).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
        exact hnn t (by simp [ht])
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · linarith
    · exact ih (fun t ht => hnn t (by simp [ht])) (by linarith) t ht

/-! ### `∧`-closed templates: rounding a BLP solution -/

/-- The rounding of a BLP marginal: `true` iff no weight on `false`. -/
def roundAnd (μ : ℕ → Bool → ℚ) : Assignment := fun x => decide (μ x false = 0)

/-- **Local rounding under `∧`**: on a constraint whose relation is preserved by `∧`, the
rounded tuple of a BLP solution is allowed. -/
theorem eval_roundAnd {R : BRel} (hR : Preserves SchaeferOp.and.apply R) {vars : List ℕ}
    (hlen : vars.length = R.arity) {w : List Bool → ℚ} {μ : ℕ → Bool → ℚ}
    (h : BLPLocal R vars w μ) : R.eval (vars.map (roundAnd μ)) = true := by
  obtain ⟨hnn, hzero, htot, hmarg⟩ := h
  set k := R.arity with hk
  have hsupp : ∀ t ∈ boolLists k, w t ≠ 0 → R.eval t = true := by
    intro t ht hw
    by_contra hc
    exact hw (hzero t ht (by simpa using hc))
  obtain ⟨t₀, ht₀, hw₀⟩ := exists_ne_zero_of_sum (w := w) (l := boolLists k)
    (by rw [← total, htot]; norm_num)
  -- support tuples are `true` where the marginal of `false` vanishes
  have htrue : ∀ i < k, μ (vars.getD i 0) false = 0 → ∀ t ∈ boolLists k, w t ≠ 0 →
      t.getD i false = true := by
    intro i hi hμ t ht hw
    by_contra hc
    have h0 := eq_zero_of_sum (fun s hs => hnn s (List.mem_filter.1 hs).1)
      ((hmarg i hi false).trans hμ) t (List.mem_filter.2 ⟨ht, by simpa using hc⟩)
    exact hw h0
  -- a witness for each position
  have hwit : ∀ i, ∃ t ∈ boolLists k, w t ≠ 0 ∧
      (i < k → μ (vars.getD i 0) false ≠ 0 → t.getD i false = false) := by
    intro i
    by_cases hc : i < k ∧ μ (vars.getD i 0) false ≠ 0
    · obtain ⟨t, ht, hw⟩ := exists_ne_zero_of_sum (w := w)
        (l := (boolLists k).filter fun t => t.getD i false == false)
        (by rw [← marg, hmarg i hc.1 false]; exact hc.2)
      obtain ⟨ht, hf⟩ := List.mem_filter.1 ht
      exact ⟨t, ht, hw, fun _ _ => by simpa using hf⟩
    · exact ⟨t₀, ht₀, hw₀, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose T hTmem hTw hTf using hwit
  have hTR : ∀ j, R.eval (T j) = true := fun j => hsupp _ (hTmem j) (hTw j)
  have hTlen : ∀ j, (T j).length = k := fun j => mem_boolLists.1 (hTmem j)
  set m₁ := map3 SchaeferOp.and.apply (T 0) (T 1) (T 1) with hm₁
  set m := map3 SchaeferOp.and.apply m₁ (T 2) (T 2) with hm
  have hm₁R : R.eval m₁ = true := hR _ _ _ (hTR 0) (hTR 1) (hTR 1)
  have hmR : R.eval m = true := hR _ _ _ hm₁R (hTR 2) (hTR 2)
  have hm₁len : m₁.length = k := by rw [hm₁, length_map3]; simp [hTlen]
  have hmlen : m.length = k := by rw [hm, length_map3]; simp [hTlen, hm₁len]
  have hmeq : m = vars.map (roundAnd μ) := by
    refine eq_of_getD (by simp [hmlen, hlen]) fun i hi => ?_
    rw [hmlen] at hi
    rw [getD_map_of_lt _ (by omega), hm, getD_map3 _ _ _ _ _ (by omega) (by simp [hTlen]; omega)
      (by simp [hTlen]; omega), hm₁, getD_map3 _ _ _ _ _ (by simp [hTlen]; omega)
      (by simp [hTlen]; omega) (by simp [hTlen]; omega)]
    simp only [SchaeferOp.apply, roundAnd]
    by_cases hμ : μ (vars.getD i 0) false = 0
    · rw [htrue i hi hμ _ (hTmem 0) (hTw 0), htrue i hi hμ _ (hTmem 1) (hTw 1),
        htrue i hi hμ _ (hTmem 2) (hTw 2), hμ]
      simp
    · have hk3 : k ≤ 3 := R.arity_le
      have hi3 : i < 3 := by omega
      have hf := hTf i hi hμ
      interval_cases i <;> rw [hf, decide_eq_false hμ] <;> simp
  rw [← hmeq]
  exact hmR

/-- **BLP+AIP (already BLP) solves every template preserved by `∧`.** -/
theorem lpAffineSolves_of_pol_and {Γ : Template} (hΓ : Pol Γ SchaeferOp.and.apply) :
    LPAffineSolves Γ := by
  refine (lpAffineSolves_iff Γ).2 fun f hI ⟨w, μ, _, _, hw, _, _⟩ => ⟨roundAnd μ, fun c hc => ?_⟩
  obtain ⟨R, hR, hloc⟩ := hw.2.2 c hc
  obtain ⟨R', hR', hlen, -, -⟩ := hI c hc
  rw [hR] at hR'
  cases hR'
  exact ⟨R, hR, eval_roundAnd (hΓ R (List.mem_of_getElem? hR)) hlen hloc⟩

/-- **H1: BLP+AIP solves Horn.** -/
theorem lpAffineSolves_horn : LPAffineSolves hornΓ := lpAffineSolves_of_pol_and pol_hornΓ_and

/-! ### XOR: rounding an AIP solution mod 2 -/

/-- The rounding of an integer marginal mod `2`: `true` iff the marginal of `true` is odd. -/
def roundXor (ν : ℕ → Bool → ℤ) : Assignment := fun x => decide (ν x true % 2 = 1)

theorem boolLists_one : boolLists 1 = [[false], [true]] := rfl

theorem boolLists_two : boolLists 2 =
    [[false, false], [true, false], [false, true], [true, true]] := rfl

theorem roundXor_eq (ν : ℕ → Bool → ℤ) (x : ℕ) :
    roundXor ν x = decide (ν x true % 2 = 1) := rfl

/-- **Local rounding for XOR**: on a parity constraint, the mod-`2` rounding of an AIP solution
is allowed. -/
theorem eval_roundXor {R : BRel} (hR : R ∈ xorΓ) {vars : List ℕ} (hlen : vars.length = R.arity)
    {z : List Bool → ℤ} {ν : ℕ → Bool → ℤ} (h : AIPLocal R vars z ν) :
    R.eval (vars.map (roundXor ν)) = true := by
  obtain ⟨hz, ht, hm⟩ := h
  simp only [xorΓ, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [show posRel.arity = 1 from rfl] at hz ht hm hlen
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hlen
    have z0 := hz [false] (by decide) (by decide)
    have ht' : z [false] + z [true] = 1 := by simpa [total, boolLists_one] using ht
    have m0 := hm 0 (by decide) true
    simp [marg, boolLists_one] at m0
    simp only [List.map, posRel_eval, roundXor_eq]
    simp only [decide_eq_true_eq]; omega
  · simp only [show negRel.arity = 1 from rfl] at hz ht hm hlen
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hlen
    have z0 := hz [true] (by decide) (by decide)
    have ht' : z [false] + z [true] = 1 := by simpa [total, boolLists_one] using ht
    have m0 := hm 0 (by decide) true
    simp [marg, boolLists_one] at m0
    simp only [List.map, negRel_eval, roundXor_eq]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
  · simp only [show eqRel.arity = 2 from rfl] at hz ht hm hlen
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.1 hlen
    have z1 := hz [true, false] (by decide) (by decide)
    have z2 := hz [false, true] (by decide) (by decide)
    have m0 := hm 0 (by decide) true
    have m1 := hm 1 (by decide) true
    simp [marg, boolLists_two] at m0 m1
    simp only [List.map, eqRel_eval, roundXor_eq]
    rcases Int.emod_two_eq_zero_or_one (ν u true) with h1 | h1 <;>
      rcases Int.emod_two_eq_zero_or_one (ν v true) with h2 | h2 <;> simp [h1, h2] <;> omega
  · simp only [show neqRel.arity = 2 from rfl] at hz ht hm hlen
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.1 hlen
    have z0 := hz [false, false] (by decide) (by decide)
    have z3 := hz [true, true] (by decide) (by decide)
    have ht' := ht
    simp [total, boolLists_two] at ht'
    have m0 := hm 0 (by decide) true
    have m1 := hm 1 (by decide) true
    simp [marg, boolLists_two] at m0 m1
    simp only [List.map, neqRel_eval, roundXor_eq]
    rcases Int.emod_two_eq_zero_or_one (ν u true) with h1 | h1 <;>
      rcases Int.emod_two_eq_zero_or_one (ν v true) with h2 | h2 <;> simp [h1, h2] <;> omega
  · simp only [show xor3EvenRel.arity = 3 from rfl] at hz ht hm hlen
    obtain ⟨u, v, x, rfl⟩ := List.length_eq_three.1 hlen
    have z1 := hz [true, false, false] (by decide) (by decide)
    have z2 := hz [false, true, false] (by decide) (by decide)
    have z4 := hz [false, false, true] (by decide) (by decide)
    have z7 := hz [true, true, true] (by decide) (by decide)
    have m0 := hm 0 (by decide) true
    have m1 := hm 1 (by decide) true
    have m2 := hm 2 (by decide) true
    simp [marg, boolLists_three] at m0 m1 m2
    simp only [List.map, xor3EvenRel_eval, roundXor_eq]
    rcases Int.emod_two_eq_zero_or_one (ν u true) with h1 | h1 <;>
      rcases Int.emod_two_eq_zero_or_one (ν v true) with h2 | h2 <;>
      rcases Int.emod_two_eq_zero_or_one (ν x true) with h3 | h3 <;> simp [h1, h2, h3] <;> omega
  · simp only [show xor3OddRel.arity = 3 from rfl] at hz ht hm hlen
    obtain ⟨u, v, x, rfl⟩ := List.length_eq_three.1 hlen
    have z0 := hz [false, false, false] (by decide) (by decide)
    have z3 := hz [true, true, false] (by decide) (by decide)
    have z5 := hz [true, false, true] (by decide) (by decide)
    have z6 := hz [false, true, true] (by decide) (by decide)
    have ht' := ht
    simp [total, boolLists_three] at ht'
    have m0 := hm 0 (by decide) true
    have m1 := hm 1 (by decide) true
    have m2 := hm 2 (by decide) true
    simp [marg, boolLists_three] at m0 m1 m2
    simp only [List.map, xor3OddRel_eval, roundXor_eq]
    rcases Int.emod_two_eq_zero_or_one (ν u true) with h1 | h1 <;>
      rcases Int.emod_two_eq_zero_or_one (ν v true) with h2 | h2 <;>
      rcases Int.emod_two_eq_zero_or_one (ν x true) with h3 | h3 <;> simp [h1, h2, h3] <;> omega

/-- **H2: BLP+AIP (already AIP) solves XOR.** -/
theorem lpAffineSolves_xor : LPAffineSolves xorΓ := by
  refine (lpAffineSolves_iff xorΓ).2 fun f hI ⟨_, _, z, ν, _, hz, _⟩ => ⟨roundXor ν, fun c hc => ?_⟩
  obtain ⟨R, hR, hloc⟩ := hz.2 c hc
  obtain ⟨R', hR', hlen, -, -⟩ := hI c hc
  rw [hR] at hR'
  cases hR'
  exact ⟨R, hR, eval_roundXor (List.mem_of_getElem? hR) hlen hloc⟩

/-! ### What remains of the cited corollary for the controls -/

/-- **Hypothesis, cited, not formalized: BLP+AIP solves 2-SAT.** The remaining control case of
`BGWZCorollary` (Brakensiek–Guruswami–Wrochna–Živný, SIAM J. Comput. 49(6) (2020),
arXiv:1907.04383v3, Theorem `thm:char`, with the block-symmetric majority family). The Horn and
XOR cases are proved (`lpAffineSolves_horn`, `lpAffineSolves_xor`). -/
structure BGWZControls : Prop where
  /-- BLP+AIP solves the 2-SAT template. -/
  twoSAT : LPAffineSolves twoSATΓ

/-- The cited corollary gives the remaining control field. -/
theorem BGWZControls.of_bgwzCorollary (h : BGWZCorollary) : BGWZControls :=
  ⟨h.solves _ schaeferTractable_twoSATΓ⟩

/-- **The Horn and XOR control cases, proved**: BLP+AIP solves `hornΓ` and `xorΓ`. -/
theorem bgwzCorollary_horn_xor : LPAffineSolves hornΓ ∧ LPAffineSolves xorΓ :=
  ⟨lpAffineSolves_horn, lpAffineSolves_xor⟩

/-- **The three controls from the 2-SAT field alone** (Horn and XOR proved). -/
theorem lpAffineSolves_controls_of_twoSAT (h : BGWZControls) :
    ∀ Γ ∈ controlTemplates, LPAffineSolves Γ := by
  intro Γ hΓ
  simp only [controlTemplates, List.mem_cons, List.not_mem_nil, or_false] at hΓ
  rcases hΓ with rfl | rfl | rfl
  · exact h.twoSAT
  · exact lpAffineSolves_horn
  · exact lpAffineSolves_xor

end PNP.Machine.BoolLP
end

/-! ## Source file `CobhamLean/Machine/BoolLP/Extraction.lean` (module `CobhamLean.Machine.BoolLP.Extraction`). -/

section
/-!
# Extraction for an algorithm class: BLP gives symmetric, AIP gives alternating polymorphisms

If a fixed algorithm class solves `CSP Γ`, then `Γ` has the
polymorphisms that characterize the class. Unlike extraction for all Cobham programs, this is a
theorem.

* `PolN m Γ f`: the `m`-ary operation `f` preserves every relation of `Γ` (applied
  coordinatewise to `m` tuples of the relation). `polN_three_iff` relates it to the ternary
  `Pol` of `Machine/Schaefer/Template.lean`.
* `IsSymmetricOp f`: `f` is invariant under every permutation of its arguments.
* `IsAlternating n f` (Barto–Bulín–Krokhin–Opršal, *Algebraic approach to promise constraint
  satisfaction*, J. ACM 68 (2021), arXiv:1811.00970v3, Definition before
  `thm:ip-characterization`): `f` of arity `2n+1` is invariant under the permutations that
  preserve the parity of positions, and `f(x₁, …, x₂ₙ₋₁, y, y) = f(x₁, …, x₂ₙ₋₁, z, z)`.
* `BLPSolves Γ`, `AIPSolves Γ`: on every instance, BLP (resp. AIP) feasibility is equivalent to
  satisfiability (the relaxations of `Machine/BoolLP/Relaxation.lean`).

**Step 1** `blpSolves_imp_symmetric` (the "only if" half of Kun–O'Donnell–Tamaki–Yoshida–Zhou,
ITCS 2012, Thm 2 (5)⇔(6); BBKO `thm:lp-characterization` for `CSP`):
`BLPSolves Γ → ∀ m ≥ 1, ∃ f, PolN m Γ f ∧ IsSymmetricOp f`.
**Step 3** `aipSolves_imp_alternating` (the "only if" half of BBKO `thm:ip-characterization`):
`AIPSolves Γ → ∀ n, ∃ f, PolN (2n+1) Γ f ∧ IsAlternating n f`.
**Step 2** `atom_no_symmetric_pol`, `atom_no_alternating_pol` and **Step 4** `lineA_rung_BLP`,
`lineA_rung_AIP`: positive 1-in-3-SAT has neither a binary symmetric nor a ternary alternating
polymorphism, so neither BLP nor AIP solves it. This is a second, structural proof, independent
of the certificate `prism6` of `Machine/BoolLP/Atom.lean`.

**The power instance.** For an arity `m` and a *value* `val : (Fin m → Bool) → ℕ` with
`val ≤ M` (the number of `1`s for BLP; the alternating count for AIP), `powerInstance Γ m val M`
has variables `5k + e` (value class `k ≤ M`, copy `e < 5`). For each relation `R = Γ[ρ]` and each
list of pairwise distinct variables `vars` of length `arity R`, it has the constraint
`R(vars)` whenever some `m` tuples of `R` (the rows of a matrix) have columns of values
`vars[j] / 5`. The relaxation is feasible by the (signed) empirical distribution of the rows. A
satisfying assignment `a` gives `g k :=` the value taken by `a` on at least three of the five
copies of class `k`, and `f := g ∘ val` is then a polymorphism: for repeated column values the
three good copies keep the variables of a constraint distinct. The copies are what the
distinct-variable convention of `CSP` (`Machine/Schaefer/CSP.lean`) requires; the textbook proof
uses one variable per value class and repeated variables in a constraint.
-/

namespace PNP.Machine.BoolLP

open Complexity Complexity.SAT PNP.Machine PNP.Machine.Schaefer PNP.Machine.Atom

/-! ### Polymorphisms of arbitrary arity -/

/-- `f` is symmetric: invariant under every permutation of its arguments. -/
def IsSymmetricOp {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → Bool), f (x ∘ σ) = f x

/-- `x` with its last two entries (positions `2n - 1` and `2n`, 0-indexed) replaced by `y`. -/
def lastTwo (n : ℕ) (x : Fin (2 * n + 1) → Bool) (y : Bool) : Fin (2 * n + 1) → Bool :=
  fun i => if 2 * n - 1 ≤ i.val then y else x i

/-- **Alternating operations** (BBKO, arXiv:1811.00970v3, the definition before
`thm:ip-characterization`): `f` of arity `2n + 1` is invariant under all permutations that
preserve parity, and `f(x₁, …, x₂ₙ₋₁, y, y) = f(x₁, …, x₂ₙ₋₁, z, z)`. The second identity has
content only for `n ≥ 1` (for `n = 0` there are no positions `2n, 2n+1`). -/
def IsAlternating (n : ℕ) (f : (Fin (2 * n + 1) → Bool) → Bool) : Prop :=
  (∀ σ : Equiv.Perm (Fin (2 * n + 1)), (∀ i, (σ i).val % 2 = i.val % 2) →
      ∀ x, f (x ∘ σ) = f x) ∧
    (0 < n → ∀ x y z, f (lastTwo n x y) = f (lastTwo n x z))

theorem map_range_column {m : ℕ} (rows : Fin m → List Bool) (i : Fin m) {k : ℕ}
    (hl : (rows i).length = k) : (List.range k).map (fun j => column rows j i) = rows i := by
  subst hl
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  simp [column, List.getElem?_eq_getElem h₂]

/-- Projections are polymorphisms of every template. -/
theorem polN_proj {m : ℕ} (Γ : Template) (i : Fin m) : PolN m Γ fun x => x i := by
  intro R _ rows h
  rw [map_range_column rows i (BRel.length_of_eval (h i))]
  exact h i

/-- At arity `3`, `PolN` is the ternary `Pol` of `Machine/Schaefer/Template.lean`. -/
theorem polN_three_iff (Γ : Template) (op : Bool → Bool → Bool → Bool) :
    PolN 3 Γ (fun x => op (x 0) (x 1) (x 2)) ↔ Pol Γ op := by
  have key : ∀ (R : BRel) (r₁ r₂ r₃ : List Bool), r₁.length = R.arity →
      r₂.length = R.arity → r₃.length = R.arity →
      (List.range R.arity).map (fun j => op (r₁.getD j false) (r₂.getD j false)
        (r₃.getD j false)) = map3 op r₁ r₂ r₃ := by
    intro R r₁ r₂ r₃ h₁ h₂ h₃
    refine eq_of_getD (by simp [length_map3, h₁, h₂, h₃]) fun j hj => ?_
    simp only [List.length_map, List.length_range] at hj
    rw [getD_map3 _ _ _ _ _ (by omega) (by omega) (by omega),
      List.getD_eq_getElem _ _ (by simpa using hj)]
    simp
  constructor
  · intro h R hR r₁ r₂ r₃ h₁ h₂ h₃
    have := h R hR ![r₁, r₂, r₃] (fun i => by fin_cases i <;> assumption)
    rw [← key R r₁ r₂ r₃ (BRel.length_of_eval h₁) (BRel.length_of_eval h₂)
      (BRel.length_of_eval h₃)]
    exact this
  · intro h R hR rows hrows
    have := h R hR _ _ _ (hrows 0) (hrows 1) (hrows 2)
    rw [← key R _ _ _ (BRel.length_of_eval (hrows 0)) (BRel.length_of_eval (hrows 1))
      (BRel.length_of_eval (hrows 2))] at this
    exact this

/-! ### The algorithm classes -/

/-- **BLP solves `CSP Γ`**: on every instance, BLP feasibility is equivalent to
satisfiability. -/
def BLPSolves (Γ : Template) : Prop :=
  ∀ f, IsInstance Γ f → (BLPFeasible Γ f ↔ CSPSatisfiable Γ f)

/-- **AIP solves `CSP Γ`**: on every instance, AIP feasibility is equivalent to
satisfiability. -/
def AIPSolves (Γ : Template) : Prop :=
  ∀ f, IsInstance Γ f → (AIPFeasible Γ f ↔ CSPSatisfiable Γ f)

theorem blpFeasible_of_satisfiable {Γ : Template} {f : CNF} (hI : IsInstance Γ f)
    (hs : CSPSatisfiable Γ f) : BLPFeasible Γ f :=
  (lpAffineAccepts_of_satisfiable hI hs).blpFeasible

theorem aipFeasible_of_satisfiable {Γ : Template} {f : CNF} (hI : IsInstance Γ f)
    (hs : CSPSatisfiable Γ f) : AIPFeasible Γ f :=
  (lpAffineAccepts_of_satisfiable hI hs).aipFeasible

/-- If BLP alone solves `Γ`, so does BLP+AIP. -/
theorem BLPSolves.lpAffineSolves {Γ : Template} (h : BLPSolves Γ) : LPAffineSolves Γ :=
  (lpAffineSolves_iff Γ).2 fun f hI ha => (h f hI).1 ha.blpFeasible

/-- If AIP alone solves `Γ`, so does BLP+AIP. -/
theorem AIPSolves.lpAffineSolves {Γ : Template} (h : AIPSolves Γ) : LPAffineSolves Γ :=
  (lpAffineSolves_iff Γ).2 fun f hI ha => (h f hI).1 ha.aipFeasible

/-- Non-vacuity: BLP solves Horn (the rounding of `Machine/BoolLP/Controls.lean` uses only the
BLP part). -/
theorem blpSolves_horn : BLPSolves hornΓ := by
  intro f hI
  refine ⟨fun ⟨w, μ, hw⟩ => ⟨roundAnd μ, fun c hc => ?_⟩, blpFeasible_of_satisfiable hI⟩
  obtain ⟨R, hR, hloc⟩ := hw.2.2 c hc
  obtain ⟨R', hR', hlen, -, -⟩ := hI c hc
  rw [hR] at hR'
  cases hR'
  exact ⟨R, hR, eval_roundAnd (pol_hornΓ_and R (List.mem_of_getElem? hR)) hlen hloc⟩

/-- Non-vacuity: AIP solves XOR (the rounding of `Machine/BoolLP/Controls.lean` uses only the
AIP part). -/
theorem aipSolves_xor : AIPSolves xorΓ := by
  intro f hI
  refine ⟨fun ⟨z, ν, hz⟩ => ⟨roundXor ν, fun c hc => ?_⟩, aipFeasible_of_satisfiable hI⟩
  obtain ⟨R, hR, hloc⟩ := hz.2 c hc
  obtain ⟨R', hR', hlen, -, -⟩ := hI c hc
  rw [hR] at hR'
  cases hR'
  exact ⟨R, hR, eval_roundXor (List.mem_of_getElem? hR) hlen hloc⟩

/-! ### The power instance -/

/-- All lists of length `k` with entries `< N`. -/
def natLists (N : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (natLists N k).flatMap fun t => (List.range N).map (· :: t)

theorem mem_natLists {N : ℕ} :
    ∀ {k : ℕ} {t : List ℕ}, t ∈ natLists N k ↔ t.length = k ∧ ∀ x ∈ t, x < N
  | 0, t => by cases t <;> simp [natLists]
  | k + 1, [] => by simp [natLists]
  | k + 1, x :: t => by
    simp only [natLists, List.mem_flatMap, List.mem_map, List.mem_range, List.cons.injEq,
      List.length_cons, List.mem_cons, forall_eq_or_imp, mem_natLists]
    constructor
    · rintro ⟨s, ⟨hs, hs'⟩, y, hy, rfl, rfl⟩
      exact ⟨by omega, hy, hs'⟩
    · rintro ⟨hl, hx, ht⟩
      exact ⟨t, ⟨by omega, ht⟩, x, hx, rfl, rfl⟩

/-- The constraint clause on relation `ρ` with argument variables `vars`: `ρ` selector marks,
then the positive literals of `vars`. -/
def mkClause (ρ : ℕ) (vars : List ℕ) : Clause :=
  List.replicate ρ ⟨0, false⟩ ++ vars.map P

theorem relIdx_body_mkClause (ρ : ℕ) (vars : List ℕ) :
    relIdx (mkClause ρ vars) = ρ ∧ body (mkClause ρ vars) = vars.map P := by
  induction ρ with
  | zero => simpa [mkClause] using relIdx_body_of_pos (c := vars.map P) (by simp)
  | succ ρ ih =>
    obtain ⟨h₁, h₂⟩ := ih
    simp only [mkClause, List.replicate_succ, List.cons_append] at h₁ h₂ ⊢
    refine ⟨?_, ?_⟩
    · unfold relIdx at h₁ ⊢
      simp [List.takeWhile, isMark, h₁]
    · unfold body at h₂ ⊢
      simp [List.dropWhile, isMark, h₂]

theorem relIdx_mkClause (ρ : ℕ) (vars : List ℕ) : relIdx (mkClause ρ vars) = ρ :=
  (relIdx_body_mkClause ρ vars).1

theorem scope_mkClause (ρ : ℕ) (vars : List ℕ) : scope (mkClause ρ vars) = vars := by
  rw [scope, (relIdx_body_mkClause ρ vars).2, List.map_map]
  exact List.map_id' _ ▸ rfl

/-- Some `m` tuples of `R` have columns of values `vars[j] / 5`. -/
def Realizable (m : ℕ) (val : (Fin m → Bool) → ℕ) (R : BRel) (vars : List ℕ) : Prop :=
  ∃ rows : Fin m → List Bool, (∀ i, R.eval (rows i) = true) ∧
    ∀ j < R.arity, val (column rows j) = vars.getD j 0 / 5

open Classical in
/-- **The power instance** (see the module docstring). -/
noncomputable def powerInstance (Γ : Template) (m : ℕ) (val : (Fin m → Bool) → ℕ) (M : ℕ) :
    CNF :=
  (List.finRange Γ.length).flatMap fun ρ : Fin Γ.length =>
    ((natLists (5 * (M + 1)) Γ[ρ].arity).filter fun vars =>
      decide (vars.Nodup ∧ Realizable m val Γ[ρ] vars)).map (mkClause ρ.val)

theorem mem_powerInstance {Γ : Template} {m : ℕ} {val : (Fin m → Bool) → ℕ} {M : ℕ}
    {c : Clause} :
    c ∈ powerInstance Γ m val M ↔ ∃ ρ R vars, Γ[ρ]? = some R ∧ vars.length = R.arity ∧
      (∀ x ∈ vars, x < 5 * (M + 1)) ∧ vars.Nodup ∧ Realizable m val R vars ∧
        c = mkClause ρ vars := by
  simp only [powerInstance, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, mem_natLists, decide_eq_true_eq]
  constructor
  · rintro ⟨ρ, vars, ⟨⟨hl, hb⟩, hnd, hr⟩, rfl⟩
    exact ⟨ρ.val, Γ[ρ], vars, by simp, hl, hb, hnd, hr, rfl⟩
  · rintro ⟨ρ, R, vars, hR, hl, hb, hnd, hr, rfl⟩
    obtain ⟨hρ, rfl⟩ := List.getElem?_eq_some_iff.1 hR
    exact ⟨⟨ρ, hρ⟩, vars, ⟨⟨hl, hb⟩, hnd, hr⟩, rfl⟩

theorem isInstance_powerInstance (Γ : Template) (m : ℕ) (val : (Fin m → Bool) → ℕ) (M : ℕ) :
    IsInstance Γ (powerInstance Γ m val M) := by
  intro c hc
  obtain ⟨ρ, R, vars, hR, hl, -, hnd, -, rfl⟩ := mem_powerInstance.1 hc
  refine ⟨R, by rw [relIdx_mkClause]; exact hR, by rw [scope_mkClause]; exact hl,
    by rw [scope_mkClause]; exact hnd, ?_⟩
  rw [(relIdx_body_mkClause ρ vars).2]
  simp [P]

/-! ### Extraction: a solution of the power instance is a polymorphism -/

/-- The copies `e < 5` of value class `k` on which `a` takes the value `b`. -/
def goodCopies (a : Assignment) (k : ℕ) (b : Bool) : List ℕ :=
  (List.range 5).filter fun e => a (5 * k + e) == b

/-- The value taken by `a` on at least three of the five copies of class `k`. -/
def majorityValue (a : Assignment) (k : ℕ) : Bool :=
  decide (3 ≤ (goodCopies a k true).length)

theorem length_goodCopies (a : Assignment) (k : ℕ) (b : Bool) :
    (goodCopies a k b).length =
      ([a (5 * k + 0), a (5 * k + 1), a (5 * k + 2), a (5 * k + 3), a (5 * k + 4)].filter
        (· == b)).length := by
  rw [goodCopies, ← List.length_map (f := fun e => a (5 * k + e)),
    show [a (5 * k + 0), a (5 * k + 1), a (5 * k + 2), a (5 * k + 3), a (5 * k + 4)] =
      (List.range 5).map (fun e => a (5 * k + e)) from rfl, List.filter_map]
  rfl

theorem three_le_length_goodCopies (a : Assignment) (k : ℕ) :
    3 ≤ (goodCopies a k (majorityValue a k)).length := by
  unfold majorityValue
  rw [length_goodCopies, length_goodCopies]
  generalize a (5 * k + 0) = b₀
  generalize a (5 * k + 1) = b₁
  generalize a (5 * k + 2) = b₂
  generalize a (5 * k + 3) = b₃
  generalize a (5 * k + 4) = b₄
  revert b₀ b₁ b₂ b₃ b₄
  decide

theorem mem_goodCopies {a : Assignment} {k : ℕ} {b : Bool} {e : ℕ} :
    e ∈ goodCopies a k b ↔ e < 5 ∧ a (5 * k + e) = b := by
  simp [goodCopies]

theorem nodup_goodCopies (a : Assignment) (k : ℕ) (b : Bool) : (goodCopies a k b).Nodup :=
  (List.nodup_range).filter _

/-- **Extraction**: a satisfying assignment of the power instance gives a polymorphism
`g ∘ val`. -/
theorem polN_of_satisfiable {Γ : Template} {m : ℕ} {val : (Fin m → Bool) → ℕ} {M : ℕ}
    (hval : ∀ x, val x ≤ M) (h : CSPSatisfiable Γ (powerInstance Γ m val M)) :
    ∃ g : ℕ → Bool, PolN m Γ fun x => g (val x) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨majorityValue a, fun R hR rows hrows => ?_⟩
  obtain ⟨ρ, hρ⟩ := List.mem_iff_getElem?.1 hR
  have hr : R.arity ≤ 3 := R.arity_le
  set L : ℕ → List ℕ := fun k => goodCopies a k (majorityValue a k) with hL
  set ks : ℕ → ℕ := fun j => val (column rows j) with hks
  set vars := (List.range R.arity).map fun j => 5 * ks j + (L (ks j)).getD j 0 with hvars
  have hLlen : ∀ k, 3 ≤ (L k).length := fun k => three_le_length_goodCopies a k
  have hLmem : ∀ k j, j < 3 → (L k).getD j 0 ∈ L k := fun k j hj => by
    rw [List.getD_eq_getElem _ _ (by have := hLlen k; omega)]
    exact List.getElem_mem _
  have hLlt : ∀ k j, j < 3 → (L k).getD j 0 < 5 := fun k j hj =>
    (mem_goodCopies.1 (hLmem k j hj)).1
  have hLval : ∀ k j, j < 3 → a (5 * k + (L k).getD j 0) = majorityValue a k := fun k j hj =>
    (mem_goodCopies.1 (hLmem k j hj)).2
  have hgetD : ∀ j < R.arity, vars.getD j 0 = 5 * ks j + (L (ks j)).getD j 0 := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by simpa [hvars] using hj)]
    simp [hvars]
  have hmem : mkClause ρ vars ∈ powerInstance Γ m val M := by
    refine mem_powerInstance.2 ⟨ρ, R, vars, hρ, by simp [hvars], ?_, ?_, ⟨rows, hrows, ?_⟩, rfl⟩
    · intro x hx
      simp only [hvars, List.mem_map, List.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have h1 := hval (column rows j)
      have h2 := hLlt (ks j) j (by omega)
      simp only [hks] at h2 ⊢
      omega
    · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
      simp only [List.mem_range] at hx hy
      have hx5 := hLlt (ks x) x (by omega)
      have hy5 := hLlt (ks y) y (by omega)
      have hxy' : 5 * ks x + (L (ks x)).getD x 0 = 5 * ks y + (L (ks y)).getD y 0 := hxy
      have hk : ks x = ks y := by omega
      have he : (L (ks x)).getD x 0 = (L (ks x)).getD y 0 := by
        rw [hk] at hxy' ⊢; omega
      rw [List.getD_eq_getElem _ _ (by have := hLlen (ks x); omega),
        List.getD_eq_getElem _ _ (by have := hLlen (ks x); omega)] at he
      exact (nodup_goodCopies a _ _).getElem_inj_iff.1 he
    · intro j hj
      rw [hgetD j hj]
      have := hLlt (ks j) j (by omega)
      show ks j = _
      omega
  obtain ⟨R', hR', he⟩ := ha _ hmem
  rw [relIdx_mkClause, hρ] at hR'
  cases hR'
  rw [scope_mkClause] at he
  convert he using 2
  simp only [hvars, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  exact (hLval (ks j) j (by omega)).symm

/-! ### Signed empirical distributions of the rows -/

/-- The weight `t ↦ ∑ᵢ sᵢ · [rows i = t]` (the empirical distribution of the rows for
`sᵢ = 1/m`; the signed one for `sᵢ = ±1`). -/
def empW {α : Type} [Semiring α] {m : ℕ} (s : Fin m → α) (rows : Fin m → List Bool) :
    List Bool → α :=
  fun t => ∑ i, s i * point (rows i) t

theorem total_eq_sum {α : Type} [AddCommMonoid α] (k : ℕ) (w : List Bool → α) :
    total k w = ∑ t ∈ (boolLists k).toFinset, w t :=
  (List.sum_toFinset w (boolLists_nodup k)).symm

theorem marg_eq_sum {α : Type} [AddCommMonoid α] (k : ℕ) (w : List Bool → α) (j : ℕ)
    (b : Bool) :
    marg k w j b = ∑ t ∈ ((boolLists k).filter fun t => t.getD j false == b).toFinset, w t :=
  (List.sum_toFinset w ((boolLists_nodup k).filter _)).symm

theorem total_empW {α : Type} [CommSemiring α] {m k : ℕ} (s : Fin m → α)
    {rows : Fin m → List Bool} (hl : ∀ i, (rows i).length = k) :
    total k (empW s rows) = ∑ i, s i := by
  rw [total_eq_sum]
  simp only [empW]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← total_eq_sum, total_point (hl i), mul_one]

theorem marg_empW {α : Type} [CommSemiring α] {m k : ℕ} (s : Fin m → α)
    {rows : Fin m → List Bool} (hl : ∀ i, (rows i).length = k) (j : ℕ) (b : Bool) :
    marg k (empW s rows) j b = ∑ i, s i * if (rows i).getD j false = b then 1 else 0 := by
  rw [marg_eq_sum]
  simp only [empW]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← marg_eq_sum, marg_point (hl i)]

theorem empW_eq_zero {α : Type} [Semiring α] {m : ℕ} (s : Fin m → α)
    {rows : Fin m → List Bool} {t : List Bool} (ht : ∀ i, rows i ≠ t) : empW s rows t = 0 :=
  Finset.sum_eq_zero fun i _ => by simp [point, Ne.symm (ht i)]

theorem marg_false_add_marg_true {α : Type} [AddCommMonoid α] (k : ℕ) (w : List Bool → α)
    (j : ℕ) : marg k w j false + marg k w j true = total k w := by
  unfold marg total
  induction boolLists k with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    cases h : t.getD j false <;> simp only [List.filter_cons, h] <;> simp <;> abel

/-! ### Choosing the rows of a constraint -/

/-- `rows` witnesses that the clause `c` of the power instance is realizable. -/
def PowerWit (Γ : Template) (m : ℕ) (val : (Fin m → Bool) → ℕ) (c : Clause)
    (rows : Fin m → List Bool) : Prop :=
  ∃ R, Γ[relIdx c]? = some R ∧ (∀ i, R.eval (rows i) = true) ∧
    ∀ j < R.arity, val (column rows j) = (scope c).getD j 0 / 5

open Classical in
/-- A choice of witnessing rows for each clause. -/
noncomputable def powerRows (Γ : Template) (m : ℕ) (val : (Fin m → Bool) → ℕ) (c : Clause) :
    Fin m → List Bool :=
  if h : ∃ rows, PowerWit Γ m val c rows then h.choose else fun _ => []

theorem powerWit_powerRows {Γ : Template} {m : ℕ} {val : (Fin m → Bool) → ℕ} {M : ℕ}
    {c : Clause} (hc : c ∈ powerInstance Γ m val M) :
    PowerWit Γ m val c (powerRows Γ m val c) := by
  obtain ⟨ρ, R, vars, hR, -, -, -, ⟨rows, hrows, hv⟩, rfl⟩ := mem_powerInstance.1 hc
  have h : ∃ rows, PowerWit Γ m val (mkClause ρ vars) rows :=
    ⟨rows, R, by rw [relIdx_mkClause]; exact hR, hrows, by rw [scope_mkClause]; exact hv⟩
  unfold powerRows
  split_ifs
  exact h.choose_spec

theorem ne_of_eval {R : BRel} {s t : List Bool} (hs : R.eval s = true)
    (ht : R.eval t = false) : s ≠ t := by
  rintro rfl
  rw [hs] at ht
  exact absurd ht (by simp)

/-! ### BLP: the count of `1`s -/

/-- The number of `1`s among the arguments. -/
def countVal {m : ℕ} (x : Fin m → Bool) : ℕ := ∑ i, if x i then 1 else 0

theorem countVal_le {m : ℕ} (x : Fin m → Bool) : countVal x ≤ m := by
  calc countVal x ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = m := by simp

theorem isSymmetricOp_countVal {m : ℕ} (g : ℕ → Bool) :
    IsSymmetricOp fun x : Fin m → Bool => g (countVal x) := fun σ x =>
  congrArg g (Equiv.sum_comp σ fun i => if x i then 1 else 0)

/-- The BLP marginal of the variable `x = 5k + e`: `min k m / m`. -/
noncomputable def blpMarg (m x : ℕ) : ℚ := ((min (x / 5) m : ℕ) : ℚ) / m

/-- **The power instance for the count is BLP-feasible**: the empirical distribution of the
rows on each constraint, `min k m / m` on a variable of class `k`. -/
theorem blpFeasible_powerInstance (Γ : Template) {m : ℕ} (hm : 1 ≤ m) :
    BLPFeasible Γ (powerInstance Γ m countVal m) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hq0 : ∀ x, 0 ≤ blpMarg m x := fun x => by unfold blpMarg; positivity
  have hq1 : ∀ x, blpMarg m x ≤ 1 := fun x => by
    unfold blpMarg
    rw [div_le_one hm']
    exact_mod_cast min_le_right _ _
  refine ⟨fun c => empW (fun _ => (1 / m : ℚ)) (powerRows Γ m countVal c),
    fun x b => if b then blpMarg m x else 1 - blpMarg m x, ⟨?_, ?_, fun c hc => ?_⟩⟩
  · intro x b
    cases b
    · simpa using hq1 x
    · simpa using hq0 x
  · intro x
    simp
  · obtain ⟨R, hR, hev, hval⟩ := powerWit_powerRows hc
    set rows := powerRows Γ m countVal c
    have hl : ∀ i, (rows i).length = R.arity := fun i => BRel.length_of_eval (hev i)
    have htot : total R.arity (empW (fun _ => (1 / m : ℚ)) rows) = 1 := by
      rw [total_empW _ hl]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have htrue : ∀ j < R.arity, marg R.arity (empW (fun _ => (1 / m : ℚ)) rows) j true =
        blpMarg m ((scope c).getD j 0) := by
      intro j hj
      rw [marg_empW _ hl, blpMarg, ← hval j hj, min_eq_left (countVal_le _), countVal]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases Bool.eq_false_or_eq_true ((rows i).getD j false) with h | h <;>
        simp only [column, h] <;> simp
    refine ⟨R, hR, fun t _ => ?_, fun t _ ht => ?_, htot, fun j hj b => ?_⟩
    · exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (by positivity) (by unfold point; split_ifs <;> norm_num)
    · exact empW_eq_zero _ fun i => ne_of_eval (hev i) ht
    · have hsum := marg_false_add_marg_true R.arity (empW (fun _ => (1 / m : ℚ)) rows) j
      rw [htot, htrue j hj] at hsum
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        linarith
      · simpa using htrue j hj

/-- **Step 1, BLP extraction** (the "only if" half of KOTYZ, ITCS 2012, Thm 2 (5)⇔(6), for Boolean
templates under the distinct-variable convention of `CSP`): if BLP solves `CSP Γ`, then `Γ`
has a symmetric polymorphism of every arity `m ≥ 1`. -/
theorem blpSolves_imp_symmetric {Γ : Template} (h : BLPSolves Γ) :
    ∀ m ≥ 1, ∃ f : (Fin m → Bool) → Bool, PolN m Γ f ∧ IsSymmetricOp f := by
  intro m hm
  obtain ⟨g, hg⟩ := polN_of_satisfiable countVal_le
    ((h _ (isInstance_powerInstance Γ m countVal m)).1 (blpFeasible_powerInstance Γ hm))
  exact ⟨_, hg, isSymmetricOp_countVal g⟩

/-! ### AIP: the alternating count -/

/-- The contribution of position `i` to the alternating count: `[b]` at even (0-indexed)
positions, `[¬ b]` at odd ones. -/
def altC (i : ℕ) (b : Bool) : ℕ :=
  if i % 2 = 0 then (if b then 1 else 0) else (if b then 0 else 1)

/-- The alternating count `x₀ - x₁ + x₂ - ⋯ + x₂ₙ + n` (BBKO's alternating sum, shifted by `n`
to be a natural number). -/
def altVal {n : ℕ} (x : Fin (2 * n + 1) → Bool) : ℕ := ∑ i, altC i.val (x i)

/-- The sign of position `i` in the alternating sum. -/
def altSign (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1

theorem altVal_le {n : ℕ} (x : Fin (2 * n + 1) → Bool) : altVal x ≤ 2 * n + 1 := by
  calc altVal x ≤ ∑ _i : Fin (2 * n + 1), 1 :=
        Finset.sum_le_sum fun i _ => by unfold altC; split_ifs <;> simp
    _ = 2 * n + 1 := by simp

theorem sum_range_altSign (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), altSign i = 1 := by
  induction n with
  | zero => simp [altSign]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h₁ : (2 * n + 1) % 2 = 1 := by omega
    have h₂ : (2 * n + 1 + 1) % 2 = 0 := by omega
    simp [altSign, h₁, h₂]

theorem sum_range_odd (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n + 1), (if i % 2 = 0 then (0 : ℤ) else 1) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h₁ : (2 * n + 1) % 2 = 1 := by omega
    have h₂ : (2 * n + 1 + 1) % 2 = 0 := by omega
    simp [h₁, h₂]

theorem sum_altSign {n : ℕ} : ∑ i : Fin (2 * n + 1), altSign i.val = 1 :=
  (Fin.sum_univ_eq_sum_range altSign _).trans (sum_range_altSign n)

/-- The signed count of `1`s is the alternating count minus `n`. -/
theorem sum_altSign_mul {n : ℕ} (x : Fin (2 * n + 1) → Bool) :
    ∑ i, altSign i.val * (if x i = true then 1 else 0) = (altVal x : ℤ) - n := by
  have h : ∀ i : Fin (2 * n + 1), (altC i.val (x i) : ℤ) =
      altSign i.val * (if x i = true then 1 else 0) + (if i.val % 2 = 0 then 0 else 1) := by
    intro i
    unfold altC altSign
    cases x i <;> split_ifs <;> simp
  have hodd := Fin.sum_univ_eq_sum_range (fun i => if i % 2 = 0 then (0 : ℤ) else 1) (2 * n + 1)
  rw [altVal]
  push_cast
  simp_rw [h]
  rw [Finset.sum_add_distrib, hodd, sum_range_odd]
  ring

theorem isAlternating_altVal (n : ℕ) (g : ℕ → Bool) :
    IsAlternating n fun x => g (altVal x) := by
  refine ⟨fun σ hσ x => congrArg g ?_, fun hn x y z => congrArg g ?_⟩
  · unfold altVal
    have h : ∀ i, altC i.val ((x ∘ σ) i) = altC (σ i).val (x (σ i)) := fun i => by
      simp only [altC, Function.comp_apply, hσ i]
    rw [Finset.sum_congr rfl fun i _ => h i]
    exact Equiv.sum_comp σ fun j => altC j.val (x j)
  · have key : ((altVal (lastTwo n x y) : ℕ) : ℤ) = altVal (lastTwo n x z) := by
      unfold altVal
      push_cast
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
        Fintype.sum_eq_add (⟨2 * n - 1, by omega⟩ : Fin (2 * n + 1)) ⟨2 * n, by omega⟩
          (by simp only [ne_eq, Fin.mk.injEq]; omega) ?_]
      · have h₁ : (2 * n - 1) % 2 = 1 := by omega
        have h₂ : (2 * n) % 2 = 0 := by omega
        have h₃ : 2 * n - 1 ≤ 2 * n := by omega
        simp only [lastTwo, altC, le_refl, h₃, ite_true, h₁, h₂]
        cases y <;> cases z <;> simp
      · rintro i ⟨hi₁, hi₂⟩
        have hi : i.val < 2 * n - 1 := by
          have := i.isLt
          simp only [ne_eq, Fin.ext_iff] at hi₁ hi₂
          omega
        simp [lastTwo, show ¬ 2 * n - 1 ≤ i.val by omega]
    exact_mod_cast key

/-- **The power instance for the alternating count is AIP-feasible**: the signed empirical
distribution of the rows (`+1` at even, `-1` at odd rows) on each constraint, `k - n` on a
variable of class `k`. -/
theorem aipFeasible_powerInstance (Γ : Template) (n : ℕ) :
    AIPFeasible Γ (powerInstance Γ (2 * n + 1) altVal (2 * n + 1)) := by
  refine ⟨fun c => empW (fun i => altSign i.val) (powerRows Γ (2 * n + 1) altVal c),
    fun x b => if b then ((x / 5 : ℕ) : ℤ) - n else 1 - (((x / 5 : ℕ) : ℤ) - n),
    fun x => by simp, fun c hc => ?_⟩
  obtain ⟨R, hR, hev, hval⟩ := powerWit_powerRows hc
  set rows := powerRows Γ (2 * n + 1) altVal c
  have hl : ∀ i, (rows i).length = R.arity := fun i => BRel.length_of_eval (hev i)
  have htot : total R.arity (empW (fun i => altSign i.val) rows) = 1 := by
    rw [total_empW _ hl]
    exact sum_altSign
  have htrue : ∀ j < R.arity, marg R.arity (empW (fun i => altSign i.val) rows) j true =
      (((scope c).getD j 0 / 5 : ℕ) : ℤ) - n := by
    intro j hj
    rw [marg_empW _ hl, ← hval j hj]
    exact sum_altSign_mul (column rows j)
  refine ⟨R, hR, fun t _ ht => empW_eq_zero _ fun i => ne_of_eval (hev i) ht, htot,
    fun j hj b => ?_⟩
  have hsum := marg_false_add_marg_true R.arity (empW (fun i => altSign i.val) rows) j
  rw [htot, htrue j hj] at hsum
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    linarith
  · simpa using htrue j hj

/-- **Step 3, AIP extraction** (the "only if" half of BBKO, arXiv:1811.00970v3,
`thm:ip-characterization`, for Boolean templates under the distinct-variable convention of
`CSP`): if AIP solves `CSP Γ`, then `Γ` has an alternating polymorphism of every odd arity
`2n + 1`. -/
theorem aipSolves_imp_alternating {Γ : Template} (h : AIPSolves Γ) (n : ℕ) :
    ∃ f : (Fin (2 * n + 1) → Bool) → Bool, PolN (2 * n + 1) Γ f ∧ IsAlternating n f := by
  obtain ⟨g, hg⟩ := polN_of_satisfiable altVal_le
    ((h _ (isInstance_powerInstance Γ _ altVal _)).1 (aipFeasible_powerInstance Γ n))
  exact ⟨_, hg, isAlternating_altVal n g⟩

/-! ### Step 2: positive 1-in-3-SAT has neither -/

theorem column_two (rows : Fin 2 → List Bool) (j : ℕ) :
    column rows j = ![(rows 0).getD j false, (rows 1).getD j false] := by
  funext i
  fin_cases i <;> rfl

theorem column_three (rows : Fin 3 → List Bool) (j : ℕ) :
    column rows j = ![(rows 0).getD j false, (rows 1).getD j false, (rows 2).getD j false] := by
  funext i
  fin_cases i <;> rfl

theorem atomRel_mem_atomΓ : atomRel ∈ atomΓ := List.mem_singleton_self _

/-- **Step 2**: positive 1-in-3-SAT (positive 1-in-3) has no binary symmetric polymorphism. -/
theorem atom_no_symmetric_pol :
    ¬ ∃ f : (Fin 2 → Bool) → Bool, PolN 2 atomΓ f ∧ IsSymmetricOp f := by
  rintro ⟨f, hp, hs⟩
  have h₁ := hp atomRel atomRel_mem_atomΓ ![[true, false, false], [false, true, false]]
    (by decide)
  have h₂ := hp atomRel atomRel_mem_atomΓ ![[true, false, false], [true, false, false]]
    (by decide)
  have hsw : f ![false, true] = f ![true, false] := by
    rw [← hs (Equiv.swap 0 1) ![true, false]]
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [atomRel_arity, show List.range 3 = [0, 1, 2] from rfl, List.map_cons,
    List.map_nil, column_two] at h₁ h₂
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, List.getD_cons_zero,
    List.getD_cons_succ] at h₁ h₂
  rw [hsw, atomRel_eval] at h₁
  rw [atomRel_eval] at h₂
  revert h₁ h₂
  generalize f ![true, false] = a
  generalize f ![false, false] = b
  generalize f ![true, true] = c
  revert a b c
  decide

/-- **Step 2, arity 3**: positive 1-in-3-SAT has no ternary alternating polymorphism. -/
theorem atom_no_alternating_pol :
    ¬ ∃ f : (Fin 3 → Bool) → Bool, PolN 3 atomΓ f ∧ IsAlternating 1 f := by
  rintro ⟨f, hp, hσ, hc⟩
  have hsw : ∀ x : Fin 3 → Bool, f (x ∘ Equiv.swap 0 2) = f x := hσ _ (by decide)
  have hcan : ∀ x y z, f (lastTwo 1 x y) = f (lastTwo 1 x z) := hc one_pos
  have e₁ : f ![true, true, false] = f ![false, false, false] := by
    calc f ![true, true, false] = f (![false, true, true] ∘ Equiv.swap 0 2) := by
          congr 1; funext i; fin_cases i <;> rfl
      _ = f (lastTwo 1 ![false, false, false] true) := by
          rw [hsw]; congr 1; funext i; fin_cases i <;> rfl
      _ = f (lastTwo 1 ![false, false, false] false) := hcan _ _ _
      _ = f ![false, false, false] := by congr 1; funext i; fin_cases i <;> rfl
  have e₂ : f ![false, false, true] = f ![true, false, false] := by
    calc f ![false, false, true] = f (![true, false, false] ∘ Equiv.swap 0 2) := by
          congr 1; funext i; fin_cases i <;> rfl
      _ = f ![true, false, false] := hsw _
  have hA := hp atomRel atomRel_mem_atomΓ
    ![[true, false, false], [true, false, false], [false, true, false]] (by decide)
  have hB := hp atomRel atomRel_mem_atomΓ
    ![[true, false, false], [false, true, false], [false, false, true]] (by decide)
  simp only [atomRel_arity, show List.range 3 = [0, 1, 2] from rfl, List.map_cons,
    List.map_nil, column_three] at hA hB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, List.getD_cons_zero, List.getD_cons_succ] at hA hB
  rw [e₁, e₂, atomRel_eval] at hA
  rw [e₂, atomRel_eval] at hB
  revert hA hB
  generalize f ![true, false, false] = a
  generalize f ![false, false, false] = b
  generalize f ![false, true, false] = c
  revert a b c
  decide

/-! ### Step 4: neither BLP nor AIP solves positive 1-in-3-SAT -/

/-- **BLP**: BLP does not solve positive 1-in-3-SAT (structural proof: Step 1 at arity `2` and
Step 2). -/
theorem lineA_rung_BLP : BLPSolves atomΓ → False := fun h =>
  atom_no_symmetric_pol (blpSolves_imp_symmetric h 2 (by norm_num))

/-- **AIP**: AIP does not solve positive 1-in-3-SAT (structural proof: Step 3 at arity `3` and
Step 2). -/
theorem lineA_rung_AIP : AIPSolves atomΓ → False := fun h =>
  atom_no_alternating_pol (aipSolves_imp_alternating h 1)

/-- Neither BLP nor AIP solves positive 1-in-3-SAT. -/
theorem lineA_rungs : ¬ BLPSolves atomΓ ∧ ¬ AIPSolves atomΓ :=
  ⟨lineA_rung_BLP, lineA_rung_AIP⟩

/-- Non-vacuity of Step 1: BLP solves Horn, so Horn has symmetric polymorphisms of every
arity. -/
example : ∀ m ≥ 1, ∃ f : (Fin m → Bool) → Bool, PolN m hornΓ f ∧ IsSymmetricOp f :=
  blpSolves_imp_symmetric blpSolves_horn

/-- Non-vacuity of Step 3: AIP solves XOR, so XOR has alternating polymorphisms of every odd
arity. -/
example (n : ℕ) :
    ∃ f : (Fin (2 * n + 1) → Bool) → Bool, PolN (2 * n + 1) xorΓ f ∧ IsAlternating n f :=
  aipSolves_imp_alternating aipSolves_xor n

end PNP.Machine.BoolLP
end

/-! ## Source file `CobhamLean/Machine/Minion/Basic.lean` (module `CobhamLean.Machine.Minion.Basic`). -/

section
/-!
# Abstract minions, minion homomorphisms, `Pol(Γ)` and the projection minion

Barto–Bulín–Krokhin–Opršal, *Algebraic approach to promise constraint satisfaction*,
J. ACM 68 (2021), arXiv:1811.00970v3, Section 2 (minions, here on the finite sets `Fin n`).

* `Minion`: a set `obj n` for each `n : ℕ` and *minor maps* `minor π : obj n → obj m` along
  every `π : Fin n → Fin m`, with `minor id = id` and `minor σ ∘ minor π = minor (σ ∘ π)`.
* `Minion.Hom M N`: maps `obj n → obj n` commuting with all minor maps.
* `projMinion`: `obj n = Fin n` (the `n` projections of arity `n`), `minor π i = π i`.
* `polMinion Γ`: the `n`-ary polymorphisms `PolN n Γ` of `Machine/BoolLP/Extraction.lean`,
  with `minor π f = fun x => f (x ∘ π)`, i.e. `f^π(x₁, …, xₘ) = f(x_{π 1}, …, x_{π n})`.
* `vecMinion α`: vectors `q : Fin n → α` with `∑ q = 1`, minors by push-forward
  (`(minor π q) j = ∑_{π i = j} q i`). `symMinion := vecMinion ℚ≥0` is the minion of the basic LP
  (rational probability distributions), `altMinion := vecMinion ℤ` the minion of the affine
  integer relaxation (integer affine combinations); BBKO Examples 2.x and Sections 7.1–7.2.
* `prodMinion M N`: the componentwise product.

**No homomorphism to the projections.** `isEmpty_hom_proj_of_fixed`: if some `x ∈ M(n)` is
fixed by, for every `i`, some minor map moving `i`, then `M` has no homomorphism to
`projMinion`. The element of `M(5)` fixed by the swaps `(0 1)`, `(1 2)`, `(3 4)` gives this for
`symMinion` (uniform distribution), `altMinion` (`(1, 1, 1, -1, -1)`) and their product.
-/

namespace PNP.Machine.Minions

open PNP.Machine.Schaefer PNP.Machine.BoolLP

/-- An (abstract) minion on the finite sets `Fin n`. -/
structure Minion where
  /-- The elements of arity `n`. -/
  obj : ℕ → Type
  /-- The minor map along `π`. -/
  minor : ∀ {n m : ℕ}, (Fin n → Fin m) → obj n → obj m
  minor_id : ∀ {n : ℕ} (a : obj n), minor id a = a
  minor_comp : ∀ {n m k : ℕ} (π : Fin n → Fin m) (σ : Fin m → Fin k) (a : obj n),
    minor σ (minor π a) = minor (σ ∘ π) a

/-- A minion homomorphism: arity-preserving maps commuting with all minor maps. -/
structure Minion.Hom (M N : Minion) where
  /-- The map in arity `n`. -/
  app : ∀ n, M.obj n → N.obj n
  map_minor : ∀ {n m : ℕ} (π : Fin n → Fin m) (a : M.obj n),
    app m (M.minor π a) = N.minor π (app n a)

/-- Composition of minion homomorphisms. -/
def Minion.Hom.comp {M N P : Minion} (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  app n a := g.app n (f.app n a)
  map_minor π a := by rw [f.map_minor, g.map_minor]

/-- **The projection minion**: `obj n = Fin n`, `minor π i = π i`. -/
def projMinion : Minion where
  obj n := Fin n
  minor π i := π i
  minor_id _ := rfl
  minor_comp _ _ _ := rfl

/-- **The polymorphism minion `Pol(Γ)`**. -/
def polMinion (Γ : Template) : Minion where
  obj n := {f : (Fin n → Bool) → Bool // PolN n Γ f}
  minor π f := ⟨fun x => f.1 (x ∘ π), fun R hR rows hrows =>
    f.2 R hR (fun i => rows (π i)) fun i => hrows (π i)⟩
  minor_id _ := rfl
  minor_comp _ _ _ := rfl

/-- **The product minion.** -/
def prodMinion (M N : Minion) : Minion where
  obj n := M.obj n × N.obj n
  minor π a := (M.minor π a.1, N.minor π a.2)
  minor_id a := by simp [M.minor_id, N.minor_id]
  minor_comp π σ a := by simp [M.minor_comp, N.minor_comp]

/-! ### Vector minions -/

/-- Push-forward of a vector along `π`. -/
def pushVec {α : Type} [AddCommMonoid α] {n m : ℕ} (π : Fin n → Fin m) (q : Fin n → α) :
    Fin m → α :=
  fun j => ∑ i, if π i = j then q i else 0

theorem sum_pushVec {α : Type} [AddCommMonoid α] {n m : ℕ} (π : Fin n → Fin m)
    (q : Fin n → α) : ∑ j, pushVec π q j = ∑ i, q i := by
  unfold pushVec
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem pushVec_id {α : Type} [AddCommMonoid α] {n : ℕ} (q : Fin n → α) :
    pushVec id q = q := by
  funext j
  simp [pushVec]

theorem pushVec_comp {α : Type} [AddCommMonoid α] {n m k : ℕ} (π : Fin n → Fin m)
    (σ : Fin m → Fin k) (q : Fin n → α) : pushVec σ (pushVec π q) = pushVec (σ ∘ π) q := by
  funext l
  unfold pushVec
  calc ∑ j, (if σ j = l then ∑ i, (if π i = j then q i else 0) else 0)
      = ∑ j, ∑ i, (if π i = j then (if σ j = l then q i else 0) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with h
        · simp
        · simp
    _ = ∑ i, ∑ j, (if π i = j then (if σ j = l then q i else 0) else 0) := Finset.sum_comm
    _ = ∑ i, (if (σ ∘ π) i = l then q i else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_eq]
        simp

/-- **The vector minion over `α`**: vectors summing to `1`, minors by push-forward. -/
def vecMinion (α : Type) [AddCommMonoid α] [One α] : Minion where
  obj n := {q : Fin n → α // ∑ i, q i = 1}
  minor π q := ⟨pushVec π q.1, by rw [sum_pushVec, q.2]⟩
  minor_id q := Subtype.ext (pushVec_id q.1)
  minor_comp π σ q := Subtype.ext (pushVec_comp π σ q.1)

/-- **The minion of BLP**: rational probability distributions (`symMinion n` is the set of
probability distributions on `Fin n` with values in `ℚ≥0`). -/
abbrev symMinion : Minion := vecMinion ℚ≥0

/-- **The minion of AIP**: integer affine combinations (vectors in `ℤⁿ` with sum `1`). -/
abbrev altMinion : Minion := vecMinion ℤ

/-- **The product of the BLP and AIP minions.** It is a test weaker than BLP+AIP of
Brakensiek–Guruswami–Wrochna–Živný (2020), whose minion is the sub-minion of pairs with the
support of the integer part inside the support of the rational part: the product test only asks
for both relaxations to be feasible. -/
abbrev symAltMinion : Minion := prodMinion symMinion altMinion

/-! ### No homomorphism to the projections -/

/-- If `x ∈ M(n)` is fixed, for each `i`, by a minor map that moves `i`, then there is no minion
homomorphism `M → projMinion`. -/
theorem isEmpty_hom_proj_of_fixed {M : Minion} {n : ℕ} (x : M.obj n)
    (h : ∀ i : Fin n, ∃ σ : Fin n → Fin n, σ i ≠ i ∧ M.minor σ x = x) :
    IsEmpty (M.Hom projMinion) := by
  refine ⟨fun ξ => ?_⟩
  obtain ⟨σ, hσ, hx⟩ := h (ξ.app n x)
  have := ξ.map_minor σ x
  rw [hx] at this
  exact hσ this.symm

/-- The three swaps `(0 1)`, `(1 2)`, `(3 4)` of `Fin 5` move every point. -/
theorem isEmpty_hom_proj_of_swaps {M : Minion} (x : M.obj 5)
    (h01 : M.minor (Equiv.swap (0 : Fin 5) 1) x = x)
    (h12 : M.minor (Equiv.swap (1 : Fin 5) 2) x = x)
    (h34 : M.minor (Equiv.swap (3 : Fin 5) 4) x = x) : IsEmpty (M.Hom projMinion) := by
  refine isEmpty_hom_proj_of_fixed x fun i => ?_
  fin_cases i
  · exact ⟨_, by decide, h01⟩
  · exact ⟨_, by decide, h01⟩
  · exact ⟨_, by decide, h12⟩
  · exact ⟨_, by decide, h34⟩
  · exact ⟨_, by decide, h34⟩

theorem pushVec_swap {α : Type} [AddCommMonoid α] {n : ℕ} (a b : Fin n) (q : Fin n → α) :
    pushVec (Equiv.swap a b) q = q ∘ Equiv.swap a b := by
  funext j
  unfold pushVec
  have : ∀ i, (Equiv.swap a b i = j) ↔ (i = Equiv.swap a b j) := fun i =>
    ⟨fun h => by rw [← h, Equiv.swap_apply_self], fun h => by rw [h, Equiv.swap_apply_self]⟩
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Function.comp]

/-- The uniform distribution on `Fin 5`. -/
def symFive : symMinion.obj 5 :=
  ⟨fun _ => 1 / 5, by simp [Finset.sum_const]⟩

/-- The integer vector `(1, 1, 1, -1, -1)`. -/
def altFive : altMinion.obj 5 := ⟨![1, 1, 1, -1, -1], by simp [Fin.sum_univ_five]⟩

theorem symFive_swap (a b : Fin 5) : symMinion.minor (Equiv.swap a b) symFive = symFive :=
  Subtype.ext (by show pushVec _ _ = _; rw [pushVec_swap]; rfl)

theorem altFive_swap01 : altMinion.minor (Equiv.swap (0 : Fin 5) 1) altFive = altFive :=
  Subtype.ext (by
    show pushVec _ _ = _
    rw [pushVec_swap]; funext j; fin_cases j <;> rfl)

theorem altFive_swap12 : altMinion.minor (Equiv.swap (1 : Fin 5) 2) altFive = altFive :=
  Subtype.ext (by
    show pushVec _ _ = _
    rw [pushVec_swap]; funext j; fin_cases j <;> rfl)

theorem altFive_swap34 : altMinion.minor (Equiv.swap (3 : Fin 5) 4) altFive = altFive :=
  Subtype.ext (by
    show pushVec _ _ = _
    rw [pushVec_swap]; funext j; fin_cases j <;> rfl)

/-- **The BLP minion has no homomorphism to the projections.** -/
theorem isEmpty_hom_symMinion_proj : IsEmpty (symMinion.Hom projMinion) :=
  isEmpty_hom_proj_of_swaps symFive (symFive_swap _ _) (symFive_swap _ _) (symFive_swap _ _)

/-- **The AIP minion has no homomorphism to the projections.** -/
theorem isEmpty_hom_altMinion_proj : IsEmpty (altMinion.Hom projMinion) :=
  isEmpty_hom_proj_of_swaps altFive altFive_swap01 altFive_swap12 altFive_swap34

/-- **The product of the BLP and AIP minions has no homomorphism to the projections.** -/
theorem isEmpty_hom_symAltMinion_proj : IsEmpty (symAltMinion.Hom projMinion) :=
  isEmpty_hom_proj_of_swaps (M := symAltMinion) (symFive, altFive)
    (Prod.ext (symFive_swap _ _) altFive_swap01) (Prod.ext (symFive_swap _ _) altFive_swap12)
    (Prod.ext (symFive_swap _ _) altFive_swap34)

end PNP.Machine.Minions
end

/-! ## Source file `CobhamLean/Machine/Minion/AtomProj.lean` (module `CobhamLean.Machine.Minion.AtomProj`). -/

section
/-!
# The polymorphisms of positive 1-in-3 are the projections

`polN_atomΓ_eq_proj`: every `n`-ary polymorphism of positive 1-in-3-SAT `{oneInThree}` is a projection
`x ↦ x i`. The proof: for three vectors `x, y, z` that partition the coordinates, exactly one of
`f x, f y, f z` is true; hence `f 0 = false`, `f 1 = true`, and `f` is additive on disjoint
vectors, so `f x` is true iff `x` meets the unique coordinate `i₀` with `f (single i₀)` true.

`atomPolToProj`: the resulting minion homomorphism `Pol(atom) → projMinion` (the projection
index is unique, `proj_unique`).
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

/-- The index of a projection is unique. -/
theorem proj_unique {n : ℕ} {i j : Fin n} (h : (fun x : Fin n → Bool => x i) = fun x => x j) :
    i = j := by
  have := congrFun h (single i)
  simpa [single, eq_comm] using this

/-- **`Pol(atom) → projMinion`**: send a polymorphism of positive 1-in-3-SAT to the index of the projection
it is. -/
noncomputable def atomPolToProj : (polMinion atomΓ).Hom projMinion where
  app n f := Classical.choose (polN_atomΓ_eq_proj f.2)
  map_minor {n m} π f := by
    have hf := Classical.choose_spec (polN_atomΓ_eq_proj f.2)
    have hg := Classical.choose_spec (polN_atomΓ_eq_proj ((polMinion atomΓ).minor π f).2)
    show Classical.choose _ = π (Classical.choose _)
    apply proj_unique
    refine hg.symm.trans ?_
    funext x
    exact congrFun hf (x ∘ π)

end PNP.Machine.Minions
end

/-! ## Source file `CobhamLean/CobhamLeanRoot.lean` (module `CobhamLean.CobhamLeanRoot`). -/

section
end

end
