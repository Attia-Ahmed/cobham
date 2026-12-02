/-
Copyright (c) 2026 Attia Ahmed.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import CobhamLean.Core

/-!
# Generated library, part 1 of 2

Source files CobhamLean/Machine/OneWay.lean to CobhamLean/Machine/FailureChainRestricted.lean of the generated library outside its core (see `CobhamLean.Library` for the bundle notes, licences and the full list), in dependency order; this part imports the core `CobhamLean.Core`, so every source file sees all earlier ones, the core included.
-/

@[expose] public section

/-! ## Source file `CobhamLean/Machine/OneWay.lean` (module `CobhamLean.Machine.OneWay`). -/

section
/-!
# Worst-case one-way functions and `P ≠ NP` in the single-tape machine model

This file restates `PNP.OneWay.not_pEqNP_iff_exists_worstCaseOneWay`
for the machine model of PALOMAR-2026-10-02-000013 (copied under `CobhamLean/Vendor/`):
`PolyTime`, `InP`, `InNP` are that library's notions, `PEqNP` is `PNP.Machine.PEqNP`
(`InP = InNP`).

Compared with the Turing-machine version of this statement:

* `PSubsetNP` is no longer a hypothesis: it is `PNP.Machine.inNP_of_inP` (proved).
* `WitnessFnMachines` (a statement about **every** polynomial-time verifier) is replaced by
  `SatWitnessMachines`, a statement about **one** verifier of SAT: by Cook–Levin
  (`Complexity.sat_np_complete` and `PNP.Machine.inP_sat_iff_pEqNP`), `P ≠ NP` already puts
  SAT outside P, so the witness function of a SAT verifier suffices.
* `PreLangMachines` keeps its content (`preLang f p ∈ NP` and search-to-decision for
  every polynomial-time `f` with honesty bound `p`), stated with the library's `InNP`/`InP`.

No one-way function is claimed to exist, and neither `P = NP` nor `P ≠ NP` is asserted.
-/

namespace PNP.Machine.OneWay

open Complexity PNP.Machine

/-- `f` is honest: `|x| ≤ p(|f x|)` for a polynomial `p`. -/
def Honest (f : Word → Word) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x, x.length ≤ p.eval (f x).length

/-- `g` inverts `f` on its range. -/
def InvertsOnRange (f g : Word → Word) : Prop :=
  ∀ y ∈ Set.range f, f (g y) = y

/-- **Worst-case one-way function** (machine model: `Complexity.PolyTime`). A definition only. -/
def WorstCaseOneWay (f : Word → Word) : Prop :=
  PolyTime f ∧ Honest f ∧ ¬ ∃ g, PolyTime g ∧ InvertsOnRange f g

theorem not_worstCaseOneWay_id : ¬ WorstCaseOneWay id :=
  fun h => h.2.2 ⟨id, polyTime_id, fun _ _ => rfl⟩

/-! ### The prefix-preimage language  -/

/-- Self-delimiting pair code: each bit `b` of `y` becomes `true, b`, then `false`, then `w`. -/
def pairCode (y w : Word) : Word :=
  y.flatMap (fun b => [true, b]) ++ false :: w

theorem pairCode_injective {y w y' w' : Word} (h : pairCode y w = pairCode y' w') :
    y = y' ∧ w = w' := by
  induction y generalizing y' with
  | nil =>
    cases y' with
    | nil => simpa [pairCode] using h
    | cons b y' => simp [pairCode] at h
  | cons b y ih =>
    cases y' with
    | nil => simp [pairCode] at h
    | cons b' y' =>
      simp only [pairCode, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      obtain ⟨rfl, h⟩ := h
      have := ih h
      exact ⟨by rw [this.1], this.2⟩

theorem length_pairCode (y w : Word) :
    (pairCode y w).length = 2 * y.length + 1 + w.length := by
  induction y with
  | nil => simp [pairCode]; omega
  | cons b y ih =>
    simp only [pairCode, List.flatMap_cons, List.cons_append, List.nil_append,
      List.length_cons, List.length_append] at ih ⊢
    omega

/-- Prefix-preimage language of `f` with length bound `p`. -/
def preLang (f : Word → Word) (p : Polynomial ℕ) : Language :=
  fun s => ∃ y w, s = pairCode y w ∧ ∃ x, w <+: x ∧ x.length ≤ p.eval y.length ∧ f x = y

/-- **Named hypothesis (machine constructions for the prefix-preimage language).** For every
polynomial-time `f` and honesty bound `p`: `preLang f p ∈ NP` (decode the pair, run `f`,
compare, check the length), and a polynomial-time decider for `preLang f p` yields a
polynomial-time inverter (bit-by-bit prefix extension, at most `p(|y|)` rounds). Expected to
hold; the machines are not built. -/
def PreLangMachines : Prop :=
  ∀ (f : Word → Word) (p : Polynomial ℕ), PolyTime f →
    (∀ x, x.length ≤ p.eval (f x).length) →
      InNP (preLang f p) ∧ (InP (preLang f p) → ∃ g, PolyTime g ∧ InvertsOnRange f g)

/-- **(a) Worst-case one-way function ⇒ P ≠ NP**, conditional on `PreLangMachines`. -/
theorem not_pEqNP_of_worstCaseOneWay (hM : PreLangMachines) {f : Word → Word}
    (hf : WorstCaseOneWay f) : ¬ PEqNP := by
  intro h
  obtain ⟨p, hp⟩ := hf.2.1
  obtain ⟨hNP, hS⟩ := hM f p hf.1 hp
  exact hf.2.2 (hS ((pEqNP_iff.1 h) _ hNP))

/-! ### The witness function of a SAT verifier -/

/-- The witness function of a verifier `(M, c, k)`: on `pairCode x w` with
`|w| ≤ c (|x| + 1)^k` and `M` accepting `pairWords x w` it outputs `true :: x`; on every
other word `s` it outputs `false :: s`. -/
noncomputable def witnessFn (M : Machine) (c k : Nat) (s : Word) : Word :=
  @dite _ (∃ x w, s = pairCode x w ∧ w.length ≤ powerBound c k x.length ∧
      Accepts M (pairWords x w))
    (Classical.propDecidable _) (fun h => true :: h.choose) (fun _ => false :: s)

theorem witnessFn_eq_true_cons {M : Machine} {c k : Nat} {s x : Word}
    (h : witnessFn M c k s = true :: x) :
    ∃ w, s = pairCode x w ∧ w.length ≤ powerBound c k x.length ∧ Accepts M (pairWords x w) := by
  unfold witnessFn at h
  split_ifs at h with hs
  · obtain ⟨w, hw⟩ := hs.choose_spec
    simp only [List.cons.injEq, true_and] at h
    exact ⟨w, h ▸ hw⟩
  · simp at h

theorem witnessFn_pairCode {M : Machine} {c k : Nat} {x w : Word}
    (hw : w.length ≤ powerBound c k x.length) (hA : Accepts M (pairWords x w)) :
    witnessFn M c k (pairCode x w) = true :: x := by
  have hs : ∃ x' w', pairCode x w = pairCode x' w' ∧ w'.length ≤ powerBound c k x'.length ∧
      Accepts M (pairWords x' w') := ⟨x, w, rfl, hw, hA⟩
  unfold witnessFn
  rw [dite_eq_left_of_eq_true (eq_true hs)]
  obtain ⟨w', hw', -⟩ := hs.choose_spec
  exact congrArg (true :: ·) (pairCode_injective hw').1.symm

theorem powerBound_eq_eval (c k n : Nat) :
    powerBound c k n = (Polynomial.C c * (Polynomial.X + 1) ^ k : Polynomial ℕ).eval n := by
  simp [powerBound, Nat.pow_eq]

/-- The witness function is honest. -/
theorem honest_witnessFn (M : Machine) (c k : Nat) : Honest (witnessFn M c k) := by
  refine ⟨2 * Polynomial.X + 2 + Polynomial.C c * (Polynomial.X + 1) ^ k, fun s => ?_⟩
  have hmono : ∀ m n : ℕ, m ≤ n → c * (m + 1) ^ k ≤ c * (n + 1) ^ k := fun m n h =>
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)
  by_cases hs : ∃ x w, s = pairCode x w ∧ w.length ≤ powerBound c k x.length ∧
      Accepts M (pairWords x w)
  · obtain ⟨x, w, rfl, hw, hA⟩ := hs
    rw [witnessFn_pairCode hw hA, length_pairCode]
    have := hmono x.length (x.length + 1) (by omega)
    simp only [powerBound, Nat.pow_eq] at hw
    simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one]
    omega
  · have hf : witnessFn M c k s = false :: s := by
      unfold witnessFn
      split_ifs
      rfl
    rw [hf]
    simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one]
    omega

/-- `(M, c, k)` is a verifier for SAT in the sense of `Complexity.InNP`. -/
def SatVerifier (M : Machine) (c k : Nat) : Prop :=
  PolynomialTimeMachine M ∧ ∀ x, SAT.SAT x ↔
    ∃ w : Word, w.length ≤ powerBound c k x.length ∧ Accepts M (pairWords x w)

/-- **Named hypothesis (machine constructions for one SAT verifier).** Some verifier
`(M, c, k)` of SAT has a polynomial-time witness function, and for every polynomial-time `g`
the test `x ↦ [witnessFn M c k (g (true :: x)) = true :: x]` is decidable in polynomial time.
Expected to hold for the library's verifier `Complexity.satVerifierMachine` (decode the pair
code, run the verifier, compare); the machines are not built. -/
def SatWitnessMachines : Prop :=
  ∃ (M : Machine) (c k : Nat), SatVerifier M c k ∧ PolyTime (witnessFn M c k) ∧
    ∀ g, PolyTime g → InP (fun x => witnessFn M c k (g (true :: x)) = true :: x)

/-- **(b) P ≠ NP ⇒ a worst-case one-way function exists**, conditional on
`SatWitnessMachines`. Cook–Levin (`inP_sat_iff_pEqNP`) supplies `SAT ∉ P`. -/
theorem exists_worstCaseOneWay_of_not_pEqNP (hW : SatWitnessMachines) (h : ¬ PEqNP) :
    ∃ f, WorstCaseOneWay f := by
  obtain ⟨M, c, k, ⟨_, hSAT⟩, hfP, hdec⟩ := hW
  have hnot : ¬ InP SAT.SAT := fun hP => h (inP_sat_iff_pEqNP.1 hP)
  refine ⟨witnessFn M c k, hfP, honest_witnessFn M c k, ?_⟩
  rintro ⟨g, hg, hinv⟩
  apply hnot
  have heq : SAT.SAT = fun x => witnessFn M c k (g (true :: x)) = true :: x := by
    funext x
    apply propext
    rw [hSAT x]
    constructor
    · rintro ⟨w, hw, hA⟩
      exact hinv _ ⟨_, witnessFn_pairCode hw hA⟩
    · intro hx
      obtain ⟨w, -, hw, hA⟩ := witnessFn_eq_true_cons hx
      exact ⟨w, hw, hA⟩
  rw [heq]
  exact hdec g hg

/-- **Worst-case equivalence in the single-tape model**: `P ≠ NP` iff a worst-case one-way
function exists, conditional on `PreLangMachines` and `SatWitnessMachines` (`P ⊆ NP` and
Cook–Levin are proved). Neither side is asserted. -/
theorem not_pEqNP_iff_exists_worstCaseOneWay (hM : PreLangMachines) (hW : SatWitnessMachines) :
    ¬ PEqNP ↔ ∃ f, WorstCaseOneWay f :=
  ⟨exists_worstCaseOneWay_of_not_pEqNP hW, fun ⟨_, hf⟩ => not_pEqNP_of_worstCaseOneWay hM hf⟩

end PNP.Machine.OneWay
end

/-! ## Source file `CobhamLean/Machine/SubsetSumXor.lean` (module `CobhamLean.Machine.SubsetSumXor`). -/

section
/-!
# The subset-sum XOR map in the single-tape machine model

This file restates the main pieces of an earlier subset-sum development for the machine model of
PALOMAR-2026-10-02-000013 (`Complexity.PolyTime`, `Complexity.InP`; copied under
`CobhamLean/Vendor/`), with two changes.

* **Honesty fix.** A state `(a, x, y)` is *valid* when the register `y` has at most
  `regWidth a = Nat.size (∑ i, a i)` bits, the bit length of the largest subset sum. The bit
  encoding `encState` writes `y` with exactly `regWidth a` bits, so `|y|` is fixed by `a`.
  `P` preserves validity (`valid_P`), and the bit-level map `xorF` is honest (`honest_xorF`:
  `|w| ≤ 3 |xorF w|`). In that earlier development the register is unbounded and the
  realization `stdF` is not honest.
* **Library 3-SAT.** The reduction starts from the library's `Complexity.SAT.ThreeSAT`
  (encoding `SAT.encode`), so the NP-hardness of 3-SAT is the proved
  `PNP.Machine.inP_threeSAT_iff_pEqNP`. Words that encode no 3-CNF formula go to a fixed
  unsolvable instance, so the inverter test needs no separate syntax check.

Main results:

* `threeSAT_iff_mem_range`: `w ∈ 3-SAT ↔ ssRed w ∈ range xorF` (proved);
* `inverterTestInP`: the counterpart of `InverterTestInP`, proved from `PolyTime xorF` and
  `PolyTime ssRed` with the pairing combinator and the equality test of
  `CobhamLean/Machine/Pairing.lean`;
* `worstCaseOneWay_subsetSumXor_iff_not_pEqNP`: `xorF` is worst-case one-way iff `P ≠ NP`,
  conditional on `PolyTime xorF`, `PolyTime ssRed` and `PreLangMachines`. Neither side is
  asserted.

In this file `PolyTime xorF`, `PolyTime ssRed` and `PreLangMachines` are arguments of the
theorems. They are discharged elsewhere: `PolyTime xorF` is `PNP.Machine.XorF.polyTime_xorF`
(`CobhamLean/Machine/XorF.lean`), `PreLangMachines` is
`PNP.Machine.PreLang.preLangMachines` (`CobhamLean/Machine/PreLang.lean`), and in place of
`PolyTime ssRed` (not proved; its variable renumbering uses `List.dedup`) the padded reduction
`PNP.Machine.SSR.ssRed₂` is proved polynomial-time and correct. The hypothesis-free
equivalence is `worstCaseOneWay_subsetSumXor_iff_not_pEqNP''`
(`CobhamLean/Machine/SubsetSumXorFinal.lean`).
-/

/-! ## Adapted from an earlier subset-sum development

CNF formulas, the digit reduction 3-SAT → subset sum (up to `satisfiable_iff_subsetSum`), and the
construction `P`, `F`, `tgt` with its inversion lemmas, placed in the namespaces
`PNP.Machine.SSX.F8`, `PNP.Machine.SSX.Reduction` and `PNP.Machine.SSX.Xor`. -/

namespace PNP.Machine.SSX.F8

/-- A literal: variable index and polarity. -/
abbrev Literal := ℕ × Bool

/-- A clause: a disjunction of literals. -/
abbrev Clause := List Literal

/-- A CNF formula: a conjunction of clauses. -/
abbrev CNF := List Clause

/-- `φ` is satisfiable: some assignment makes some literal of every clause true. -/
def CNF.Satisfiable (φ : CNF) : Prop :=
  ∃ σ : ℕ → Bool, ∀ C ∈ φ, ∃ l ∈ C, σ l.1 = l.2


end PNP.Machine.SSX.F8

/-! ## Part 1. 3-CNF satisfiability reduces to subset sum (the digit construction) -/

namespace PNP.Machine.SSX.Reduction

open F8 Finset

/-! ### The instance -/

/-- The distinct variables of `φ`, in order of first occurrence. -/
def vars (φ : CNF) : List ℕ := (φ.flatten.map Prod.fst).dedup

/-- Number of distinct variables of `φ`. Variable `v` gets position `(vars φ).idxOf v`, so the
size of the instance depends on the number of variables, not on the size of their indices. -/
def numVars (φ : CNF) : ℕ := (vars φ).length

/-- Index set of the weights: for each variable position `i` and polarity `s` the number
`(i, s)` (selected iff the variable gets value `s`), and for each clause `j` two slack numbers
`(j, true)`, `(j, false)`. -/
abbrev Idx (φ : CNF) := (Fin (numVars φ) × Bool) ⊕ (Fin φ.length × Bool)

/-- The literal `l` is the literal `(i, s)`: its variable has position `i`, its polarity is
`s`. -/
def litMatch (φ : CNF) (e : Fin (numVars φ) × Bool) (l : Literal) : Bool :=
  decide ((vars φ).idxOf l.1 = e.1.val ∧ l.2 = e.2)

/-- Digit `k` (base `8`) of a weight. Positions `0, …, numVars φ - 1` are variable digits,
positions `numVars φ + j` are clause digits. The number `(i, s)` has a `1` at variable digit `i`
and, at clause digit `j`, the number of occurrences of the literal `(i, s)` in clause `j`. A
slack number of clause `j` has a single `1` at clause digit `j`. -/
def digit (φ : CNF) : Idx φ → ℕ → ℕ
  | .inl e, k =>
    if k = e.1.val then 1
    else if numVars φ ≤ k then (φ.getD (k - numVars φ) []).countP (litMatch φ e) else 0
  | .inr e, k => if k = numVars φ + e.1.val then 1 else 0

/-- Number of digits: one per variable, one per clause. -/
def numDigits (φ : CNF) : ℕ := numVars φ + φ.length

/-- The base. Every column sum is at most `5` (two at a variable digit, at most three literal
occurrences plus two slack numbers at a clause digit), so base `8` has no carries. -/
def base : ℕ := 8

/-- The weight with index `e`. -/
def weight (φ : CNF) (e : Idx φ) : ℕ :=
  ∑ k ∈ range (numDigits φ), digit φ e k * base ^ k

/-- Target digits: `1` at every variable digit, `3` at every clause digit. -/
def targetDigit (φ : CNF) (k : ℕ) : ℕ := if k < numVars φ then 1 else 3

/-- The target: `1` at every variable digit and `3` at every clause digit, base `8`. -/
def target (φ : CNF) : ℕ :=
  ∑ k ∈ range (numDigits φ), targetDigit φ k * base ^ k

/-- Column sum at digit `k` of the selected weights. -/
def col (φ : CNF) (x : Idx φ → Bool) (k : ℕ) : ℕ :=
  ∑ e, (x e).toNat * digit φ e k

/-! ### Base-`B` digits without carries -/

theorem ite_eq_toNat_mul (b : Bool) (a : ℕ) : (if b then a else 0) = b.toNat * a := by
  cases b <;> simp

/-- Digit vectors with all digits `< B` and equal value are equal. -/
theorem eq_of_sum_digits {B : ℕ} : ∀ {K : ℕ} {c d : ℕ → ℕ}, (∀ k < K, c k < B) →
    (∀ k < K, d k < B) → ∑ k ∈ range K, c k * B ^ k = ∑ k ∈ range K, d k * B ^ k →
    ∀ k < K, c k = d k
  | 0, _, _, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | K + 1, c, d, hc, hd, h, k, hk => by
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
    have hc0 := hc 0 (Nat.succ_pos K)
    have hd0 := hd 0 (Nat.succ_pos K)
    have e1 : ∀ f : ℕ → ℕ, ∑ i ∈ range K, f (i + 1) * B ^ (i + 1) =
        B * ∑ i ∈ range K, f (i + 1) * B ^ i := by
      intro f
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1 c, e1 d, pow_zero, mul_one, mul_one] at h
    have h0 : c 0 = d 0 := by
      have := congrArg (· % B) h
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hc0, Nat.mod_eq_of_lt hd0] at this
      exact this
    rcases k with _ | k
    · exact h0
    · have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hc0
      rw [h0] at h
      have h' := Nat.eq_of_mul_eq_mul_left hB (Nat.add_right_cancel h)
      exact eq_of_sum_digits (c := fun i => c (i + 1)) (d := fun i => d (i + 1))
        (fun i hi => hc _ (by omega)) (fun i hi => hd _ (by omega)) h' k (by omega)

/-- A number with `K` digits `< B` is `< B ^ K`. -/
theorem sum_digits_lt {B : ℕ} : ∀ {K : ℕ} {c : ℕ → ℕ}, (∀ k < K, c k < B) →
    ∑ k ∈ range K, c k * B ^ k < B ^ K
  | 0, _, _ => by simp
  | K + 1, c, hc => by
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := sum_digits_lt (K := K) (c := c) (fun k hk => hc k (by omega))
    have h2 : c K + 1 ≤ B := hc K (by omega)
    calc _ < B ^ K + c K * B ^ K := by omega
      _ = (c K + 1) * B ^ K := by ring
      _ ≤ B * B ^ K := Nat.mul_le_mul_right _ h2
      _ = B ^ K * B := by ring

/-- The selected sum, digit by digit. -/
theorem sum_select (φ : CNF) (x : Idx φ → Bool) :
    ∑ e, (if x e then weight φ e else 0) = ∑ k ∈ range (numDigits φ), col φ x k * base ^ k := by
  simp only [ite_eq_toNat_mul, weight, col, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => by ring

/-! ### Column sums -/

theorem mem_vars {φ : CNF} {C : Clause} (hC : C ∈ φ) {l : Literal} (hl : l ∈ C) :
    l.1 ∈ vars φ :=
  List.mem_dedup.2 (List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨C, hC, hl⟩, rfl⟩)

theorem col_var (φ : CNF) (x : Idx φ → Bool) {k : ℕ} (hk : k < numVars φ) :
    col φ x k = (x (.inl (⟨k, hk⟩, true))).toNat + (x (.inl (⟨k, hk⟩, false))).toNat := by
  rw [col, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hr : ∑ e : Fin φ.length × Bool, (x (.inr e)).toNat * digit φ (.inr e) k = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    have : k ≠ numVars φ + e.1.val := by omega
    simp [digit, this]
  rw [hr, add_zero, Finset.sum_eq_single ⟨k, hk⟩]
  · simp [digit]
  · intro i _ hi
    refine Finset.sum_eq_zero fun s _ => ?_
    have h1 : k ≠ i.val := fun h => hi (Fin.ext h.symm)
    have h2 : ¬ numVars φ ≤ k := by omega
    simp [digit, h1, h2]
  · simp

theorem col_clause (φ : CNF) (x : Idx φ → Bool) (j : Fin φ.length) :
    col φ x (numVars φ + j) = ∑ e, (x (.inl e)).toNat * φ[(j : ℕ)].countP (litMatch φ e) +
      ((x (.inr (j, true))).toNat + (x (.inr (j, false))).toNat) := by
  rw [col, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : numVars φ + j ≠ e.1.val := by have := e.1.isLt; omega
    simp [digit, h1]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp [digit]
    · intro i _ hi
      refine Finset.sum_eq_zero fun s _ => ?_
      have : (j : ℕ) ≠ i := fun h => hi (Fin.ext h.symm)
      simp [digit, this]
    · simp

theorem sum_mul_litMatch (φ : CNF) (g : Fin (numVars φ) × Bool → ℕ) {l : Literal}
    (hl : l.1 ∈ vars φ) :
    ∑ e, g e * (if litMatch φ e l then 1 else 0) =
      g (⟨(vars φ).idxOf l.1, List.idxOf_lt_length_of_mem hl⟩, l.2) := by
  rw [Finset.sum_eq_single (⟨(vars φ).idxOf l.1, List.idxOf_lt_length_of_mem hl⟩, l.2)]
  · simp [litMatch]
  · rintro ⟨i, s⟩ _ hne
    have : litMatch φ (i, s) l = false := by
      simp only [litMatch, decide_eq_false_iff_not, not_and]
      intro h1 h2
      exact hne (Prod.ext (Fin.ext h1.symm) h2.symm)
    simp [this]
  · simp

/-- Sum over the variable numbers of `g e` times the number of occurrences of `e` in `C`. -/
theorem sum_mul_countP (φ : CNF) (g : Fin (numVars φ) × Bool → ℕ) (f : Literal → ℕ) :
    ∀ C : Clause, (∀ l ∈ C, ∃ hl : l.1 ∈ vars φ,
      g (⟨(vars φ).idxOf l.1, List.idxOf_lt_length_of_mem hl⟩, l.2) = f l) →
    ∑ e, g e * C.countP (litMatch φ e) = (C.map f).sum
  | [], _ => by simp
  | l :: C, h => by
    obtain ⟨hl, hf⟩ := h l List.mem_cons_self
    simp only [List.countP_cons, mul_add, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    rw [sum_mul_countP φ g f C (fun l' hl' => h l' (List.mem_cons_of_mem _ hl')),
      sum_mul_litMatch φ g hl, hf, add_comm]

/-- Number of literals of `C` made true by `σ` (with multiplicity). -/
def trueCount (σ : ℕ → Bool) (C : Clause) : ℕ :=
  (C.map fun l => (decide (σ l.1 = l.2)).toNat).sum

theorem trueCount_le (σ : ℕ → Bool) : ∀ C : Clause, trueCount σ C ≤ C.length
  | [] => by simp [trueCount]
  | l :: C => by
    have := trueCount_le σ C
    have := Bool.toNat_le (decide (σ l.1 = l.2))
    simp only [trueCount, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem trueCount_pos_iff (σ : ℕ → Bool) :
    ∀ C : Clause, 0 < trueCount σ C ↔ ∃ l ∈ C, σ l.1 = l.2
  | [] => by simp [trueCount]
  | l :: C => by
    have ih := trueCount_pos_iff σ C
    simp only [trueCount, List.map_cons, List.sum_cons, List.mem_cons, exists_eq_or_imp] at *
    rw [← ih]
    by_cases h : σ l.1 = l.2 <;> simp [h]

/-- For a selection that follows an assignment on the variable numbers, the column sum at
clause digit `j` is the number of true literals of clause `j` plus the selected slack. -/
theorem col_clause_of_sel (φ : CNF) (x : Idx φ → Bool) (σ : ℕ → Bool)
    (hx : ∀ e, x (.inl e) = decide (σ (vars φ)[e.1] = e.2)) (j : Fin φ.length) :
    col φ x (numVars φ + j) = trueCount σ φ[(j : ℕ)] +
      ((x (.inr (j, true))).toNat + (x (.inr (j, false))).toNat) := by
  rw [col_clause, trueCount, sum_mul_countP φ (fun e => (x (.inl e)).toNat)]
  intro l hl
  refine ⟨mem_vars (List.getElem_mem j.isLt) hl, ?_⟩
  simp only [hx, Fin.getElem_fin, List.getElem_idxOf]

/-- Column sums at clause digits are at most the clause length plus `2`. -/
theorem col_clause_le (φ : CNF) (x : Idx φ → Bool) (j : Fin φ.length) :
    col φ x (numVars φ + j) ≤ φ[(j : ℕ)].length + 2 := by
  rw [col_clause]
  set C := φ[(j : ℕ)] with hC
  have hmem : C ∈ φ := List.getElem_mem j.isLt
  let f : Literal → ℕ := fun l =>
    if h : (vars φ).idxOf l.1 < numVars φ then (x (.inl (⟨_, h⟩, l.2))).toNat else 0
  rw [sum_mul_countP φ (fun e => (x (.inl e)).toNat) f C
    (fun l hl => ⟨mem_vars hmem hl, by
      have h : (vars φ).idxOf l.1 < numVars φ := List.idxOf_lt_length_of_mem (mem_vars hmem hl)
      simp only [f]
      split_ifs
      rfl⟩)]
  have hf : (C.map f).sum ≤ C.length := by
    have := List.sum_le_length_nsmul (C.map f) 1 (by
      intro y hy
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
      simp only [f]
      split_ifs
      · exact Bool.toNat_le _
      · exact Nat.zero_le _)
    simpa using this
  have := Bool.toNat_le (x (.inr (j, true)))
  have := Bool.toNat_le (x (.inr (j, false)))
  omega

theorem col_lt (φ : CNF) (h3 : ∀ C ∈ φ, C.length ≤ 3) (x : Idx φ → Bool) {k : ℕ}
    (hk : k < numDigits φ) : col φ x k < base := by
  by_cases hkv : k < numVars φ
  · rw [col_var φ x hkv]
    have := Bool.toNat_le (x (.inl (⟨k, hkv⟩, true)))
    have := Bool.toNat_le (x (.inl (⟨k, hkv⟩, false)))
    simp only [base]
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, k = numVars φ + j := ⟨k - numVars φ, by omega⟩
    have hj : j < φ.length := by unfold numDigits at hk; omega
    have h1 := col_clause_le φ x ⟨j, hj⟩
    have h2 := h3 _ (List.getElem_mem hj)
    simp only [base]
    simp only at h1
    omega

theorem targetDigit_lt (φ : CNF) (k : ℕ) : targetDigit φ k < base := by
  unfold targetDigit base; split_ifs <;> omega

/-- The selected sum hits the target iff every column sum equals its target digit. -/
theorem sum_eq_target_iff (φ : CNF) (h3 : ∀ C ∈ φ, C.length ≤ 3) (x : Idx φ → Bool) :
    ∑ e, (if x e then weight φ e else 0) = target φ ↔
      ∀ k < numDigits φ, col φ x k = targetDigit φ k := by
  rw [sum_select, target]
  constructor
  · exact eq_of_sum_digits (fun k hk => col_lt φ h3 x hk) (fun k _ => targetDigit_lt φ k)
  · intro h
    exact Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

/-! ### Correctness on the index type `Idx φ` -/

/-- **Both directions of the reduction, on the index type `Idx φ`.** For a CNF formula with
at most three literals per clause: `φ` is satisfiable iff some subset of the weights sums to
the target. -/
theorem satisfiable_iff_exists_sum_idx (φ : CNF) (h3 : ∀ C ∈ φ, C.length ≤ 3) :
    φ.Satisfiable ↔ ∃ x : Idx φ → Bool, ∑ e, (if x e then weight φ e else 0) = target φ := by
  simp only [sum_eq_target_iff φ h3]
  constructor
  · rintro ⟨σ, hσ⟩
    let tc : Fin φ.length → ℕ := fun j => trueCount σ φ[(j : ℕ)]
    let x : Idx φ → Bool := Sum.elim (fun e => decide (σ (vars φ)[e.1] = e.2))
      (fun e => if e.2 then decide (tc e.1 ≤ 2) else decide (tc e.1 ≤ 1))
    refine ⟨x, fun k hk => ?_⟩
    by_cases hkv : k < numVars φ
    · rw [col_var φ x hkv]
      simp only [x, Sum.elim_inl, targetDigit, hkv, ite_true]
      cases σ (vars φ)[k] <;> simp
    · obtain ⟨j, rfl⟩ : ∃ j, k = numVars φ + j := ⟨k - numVars φ, by omega⟩
      have hj : j < φ.length := by unfold numDigits at hk; omega
      have h := col_clause_of_sel φ x σ (fun e => rfl) ⟨j, hj⟩
      simp only at h
      rw [h]
      have hmem := List.getElem_mem hj
      have hpos := (trueCount_pos_iff σ _).2 (hσ _ hmem)
      have hle := (trueCount_le σ φ[j]).trans (h3 _ hmem)
      simp only [x, Sum.elim_inr, ite_true, targetDigit, hkv, ite_false]
      simp only [tc]
      by_cases h2 : trueCount σ φ[j] ≤ 2 <;> by_cases h1 : trueCount σ φ[j] ≤ 1 <;>
        simp [h1, h2] <;> omega
  · rintro ⟨x, hx⟩
    have hvar : ∀ i : Fin (numVars φ),
        (x (.inl (i, true))).toNat + (x (.inl (i, false))).toNat = 1 := by
      intro i
      have h := hx i (by unfold numDigits; omega)
      rw [col_var φ x i.isLt] at h
      simpa [targetDigit] using h
    let σ : ℕ → Bool := fun v =>
      if h : (vars φ).idxOf v < numVars φ then x (.inl (⟨_, h⟩, true)) else false
    have hσ : ∀ i : Fin (numVars φ), σ (vars φ)[i] = x (.inl (i, true)) := by
      intro i
      have hidx : (vars φ).idxOf (vars φ)[i] = i :=
        (List.nodup_dedup _).idxOf_getElem i i.isLt
      have hlt : (vars φ).idxOf (vars φ)[i] < numVars φ := hidx ▸ i.isLt
      simp only [σ, hlt, ↓reduceDIte]
      congr 3
      exact Fin.ext hidx
    have hsel : ∀ e, x (.inl e) = decide (σ (vars φ)[e.1] = e.2) := by
      rintro ⟨i, s⟩
      have := hvar i
      rw [hσ i]
      cases s <;> cases h1 : x (.inl (i, true)) <;> cases h2 : x (.inl (i, false)) <;>
        simp_all
    refine ⟨σ, fun C hC => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
    have h := hx (numVars φ + j) (by unfold numDigits; omega)
    rw [col_clause_of_sel φ x σ hsel ⟨j, hj⟩] at h
    have h' : 0 < trueCount σ φ[j] := by
      have := Bool.toNat_le (x (.inr (⟨j, hj⟩, true)))
      have := Bool.toNat_le (x (.inr (⟨j, hj⟩, false)))
      simp only [targetDigit, show ¬ numVars φ + j < numVars φ by omega, ite_false] at h
      omega
    exact (trueCount_pos_iff σ _).1 h'

end PNP.Machine.SSX.Reduction

/-! ### The instance on `Fin n` and the main equivalence -/

namespace PNP.Machine.SSX.Reduction

open F8 Finset

/-- Number of weights: two per variable, two per clause. -/
def ssSize (φ : CNF) : ℕ := numVars φ * 2 + φ.length * 2

/-- The explicit enumeration `Fin (ssSize φ) ≃ Idx φ` (variable numbers first, then slack
numbers; inside each block, index `2i + b`). -/
def idxEquiv (φ : CNF) : Fin (ssSize φ) ≃ Idx φ :=
  finSumFinEquiv.symm.trans
    (Equiv.sumCongr (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv))
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)))

/-- **The subset-sum weights of `φ`**, indexed by `Fin (ssSize φ)`. -/
def ssWeights (φ : CNF) : Fin (ssSize φ) → ℕ := fun i => weight φ (idxEquiv φ i)

/-- **The subset-sum target of `φ`.** -/
def ssTarget (φ : CNF) : ℕ := target φ

/-- Existence of a solution is invariant under re-indexing. -/
theorem exists_sum_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (w : ι → ℕ) (t : ℕ) :
    (∃ x : κ → Bool, ∑ i, (if x i then w (e i) else 0) = t) ↔
      ∃ y : ι → Bool, ∑ j, (if y j then w j else 0) = t := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x ∘ e.symm, ?_⟩
    rw [← hx, ← Equiv.sum_comp e]
    simp
  · rintro ⟨y, hy⟩
    refine ⟨y ∘ e, ?_⟩
    rw [← hy, ← Equiv.sum_comp e (fun j => if y j then w j else 0)]
    rfl

/-- **The reduction 3-SAT → subset sum is correct (both directions).** For a CNF formula `φ`
with at most three literals in every clause, `φ` is satisfiable iff some subset of the weights
`ssWeights φ` sums to `ssTarget φ`. -/
theorem satisfiable_iff_subsetSum (φ : CNF) (h3 : ∀ C ∈ φ, C.length ≤ 3) :
    φ.Satisfiable ↔ ∃ x : Fin (ssSize φ) → Bool,
      ∑ i, (if x i then ssWeights φ i else 0) = ssTarget φ := by
  rw [satisfiable_iff_exists_sum_idx φ h3]
  exact (exists_sum_equiv (idxEquiv φ) (weight φ) (target φ)).symm

end PNP.Machine.SSX.Reduction

namespace PNP.Machine.SSX.Xor

/-- A state `s = (a, x, y)`: weights `a`, selection bits `x`, a register `y`. The register is a
natural number; xor on `ℕ` (`^^^`) is bitwise xor of the binary expansions padded with zeros,
so `pad` is the binary expansion itself and no width has to be fixed. -/
abbrev State (n : ℕ) := (Fin n → ℕ) × (Fin n → Bool) × ℕ

variable {n : ℕ}

/-- The subset sum `S_a(x) = Σ_{i : x i} a i` (the same sum as `PNP.OneWay.subsetSumFn`). -/
def sumSel (a : Fin n → ℕ) (x : Fin n → Bool) : ℕ := ∑ i, if x i then a i else 0

/-- Componentwise xor of two states. -/
def sxor (s t : State n) : State n :=
  (fun i => s.1 i ^^^ t.1 i, fun i => xor (s.2.1 i) (t.2.1 i), s.2.2 ^^^ t.2.2)

/-- **The operation** `P(a, x, y) = (a, x, y ⊕ S_a(x))`. -/
def P (s : State n) : State n := (s.1, s.2.1, s.2.2 ^^^ sumSel s.1 s.2.1)

/-- `P` is an involution. -/
theorem P_involutive : Function.Involutive (P (n := n)) := by
  rintro ⟨a, x, y⟩
  simp [P]

/-- **The xor form**: `s ⊕ P(s) = (0, 0, S_a(x))`. -/
theorem sxor_P (s : State n) : sxor s (P s) = (0, fun _ => false, sumSel s.1 s.2.1) := by
  obtain ⟨a, x, y⟩ := s
  ext i <;> simp [sxor, P]

/-- **The subset-sum XOR map** with public weights: `s ↦ (a, s ⊕ P(s))`. -/
def F (s : State n) : (Fin n → ℕ) × State n := (s.1, sxor s (P s))

/-- The output of `F` that encodes the subset-sum target `t` for the weights `a`. -/
def tgt (a : Fin n → ℕ) (t : ℕ) : (Fin n → ℕ) × State n := (a, (0, fun _ => false, t))

theorem F_eq (s : State n) : F s = tgt s.1 (sumSel s.1 s.2.1) := by
  rw [F, sxor_P]; rfl

/-- Every output of `F` is a target `tgt a t`. -/
theorem mem_range_F_iff (o : (Fin n → ℕ) × State n) :
    o ∈ Set.range F ↔ o.2.1 = 0 ∧ o.2.2.1 = (fun _ => false) ∧ ∃ x, sumSel o.1 x = o.2.2.2 := by
  constructor
  · rintro ⟨s, rfl⟩
    rw [F_eq]
    exact ⟨rfl, rfl, s.2.1, rfl⟩
  · rintro ⟨h1, h2, x, hx⟩
    refine ⟨(o.1, x, 0), ?_⟩
    rw [F_eq]
    obtain ⟨a, ⟨z, b, t⟩⟩ := o
    simp only at h1 h2 hx
    subst h1 h2 hx
    rfl

theorem F_eq_tgt_iff (s : State n) (a : Fin n → ℕ) (t : ℕ) :
    F s = tgt a t ↔ s.1 = a ∧ sumSel a s.2.1 = t := by
  rw [F_eq]
  constructor
  · intro h
    simp only [tgt, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **Inverting the subset-sum XOR map at a target is subset sum.** -/
theorem exists_F_eq_tgt_iff (a : Fin n → ℕ) (t : ℕ) :
    (∃ s, F s = tgt a t) ↔ ∃ x, sumSel a x = t := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨rfl, h⟩ := (F_eq_tgt_iff s a t).1 hs
    exact ⟨s.2.1, h⟩
  · rintro ⟨x, hx⟩
    exact ⟨(a, x, 0), (F_eq_tgt_iff _ a t).2 ⟨rfl, hx⟩⟩

/-! ### Inverters and solvers, as functions on finite data -/

/-- A solver read off from an inverter: invert at `tgt a t`, keep the selection bits. -/
def solverOfInverter (inv : (Fin n → ℕ) × State n → State n) (a : Fin n → ℕ) (t : ℕ) :
    Fin n → Bool :=
  (inv (tgt a t)).2.1

/-- **Inverter ⇒ solver.** An inverter of `F` on its range solves every solvable subset-sum
instance. -/
theorem solverOfInverter_spec {inv : (Fin n → ℕ) × State n → State n}
    (hinv : ∀ o ∈ Set.range F, F (inv o) = o) {a : Fin n → ℕ} {t : ℕ}
    (h : ∃ x, sumSel a x = t) : sumSel a (solverOfInverter inv a t) = t := by
  obtain ⟨s, hs⟩ := (exists_F_eq_tgt_iff a t).2 h
  have := hinv (tgt a t) ⟨s, hs⟩
  exact ((F_eq_tgt_iff _ a t).1 this).2

/-- An inverter built from a solver: keep the weights, solve, put `y = 0`. -/
def inverterOfSolver (sol : (Fin n → ℕ) → ℕ → (Fin n → Bool)) (o : (Fin n → ℕ) × State n) :
    State n :=
  (o.1, sol o.1 o.2.2.2, 0)

/-- **Solver ⇒ inverter.** A solver correct on solvable instances inverts `F` on its range. -/
theorem inverterOfSolver_spec {sol : (Fin n → ℕ) → ℕ → (Fin n → Bool)}
    (hsol : ∀ a t, (∃ x, sumSel a x = t) → sumSel a (sol a t) = t) :
    ∀ o ∈ Set.range F, F (inverterOfSolver sol o) = o := by
  rintro _ ⟨s, rfl⟩
  rw [F_eq s, F_eq_tgt_iff]
  exact ⟨rfl, hsol _ _ ⟨s.2.1, rfl⟩⟩

/-- **3-SAT through the subset-sum XOR map.** A CNF formula with at most three literals per
clause is satisfiable iff `F` can be inverted at the target `tgt (ssWeights φ) (ssTarget φ)`. -/
theorem satisfiable_iff_exists_F_eq (φ : F8.CNF) (h3 : ∀ C ∈ φ, C.length ≤ 3) :
    φ.Satisfiable ↔ ∃ s, F s = tgt (Reduction.ssWeights φ) (Reduction.ssTarget φ) := by
  rw [exists_F_eq_tgt_iff, Reduction.satisfiable_iff_subsetSum φ h3]
  rfl

end PNP.Machine.SSX.Xor

/-! ## The construction in the single-tape model (new) -/

namespace PNP.Machine.SSX

open Complexity PNP.Machine PNP.Machine.OneWay PNP.Machine.Pairing PNP.Machine.SSX.Xor
  PNP.Machine.SSX.Reduction

/-- A state with its number of weights. -/
abbrev AnyState := Σ n : ℕ, State n

/-- An output `(a, s ⊕ P s)` with its number of weights. -/
abbrev AnyOut := Σ n : ℕ, (Fin n → ℕ) × State n

/-! ### Library CNF formulas as `SSX.F8` formulas -/

/-- A library formula as a list of `(variable, polarity)` clauses. -/
def toF8 (φ : SAT.CNF) : F8.CNF := φ.map (fun C => C.map (fun l => (l.var, l.positive)))

theorem evalLiteral_eq_true_iff (a : ℕ → Bool) (l : SAT.Literal) :
    SAT.evalLiteral a l = true ↔ a l.var = l.positive := by
  cases hp : l.positive <;> cases ha : a l.var <;> simp [SAT.evalLiteral, hp, ha]

theorem satisfiable_toF8 (φ : SAT.CNF) : (toF8 φ).Satisfiable ↔ SAT.Satisfiable φ := by
  unfold F8.CNF.Satisfiable SAT.Satisfiable toF8
  simp only [SAT.evalCNF, SAT.evalClause, List.all_eq_true, List.any_eq_true,
    evalLiteral_eq_true_iff]
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨σ, fun C hC => ?_⟩
    obtain ⟨l, hl, e⟩ := h _ (List.mem_map_of_mem hC)
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact ⟨l', hl', e⟩
  · rintro ⟨σ, h⟩
    refine ⟨σ, fun C hC => ?_⟩
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hC
    obtain ⟨l, hl, e⟩ := h D hD
    exact ⟨_, List.mem_map_of_mem hl, e⟩

theorem three_toF8 {φ : SAT.CNF} (h : SAT.IsThreeCNF φ) : ∀ C ∈ toF8 φ, C.length ≤ 3 := by
  intro C hC
  simp only [toF8, List.mem_map] at hC
  obtain ⟨D, hD, rfl⟩ := hC
  simpa using h D hD

/-! ### Bit encodings -/

/-- The `w` low-order bits of `v`, least significant first. -/
def fixedBits (w v : ℕ) : Word := List.ofFn (fun i : Fin w => v.testBit i)

/-- The binary digits of `v`, least significant first: `Nat.size v` bits. -/
def bin (v : ℕ) : Word := fixedBits v.size v

@[simp] theorem length_fixedBits (w v : ℕ) : (fixedBits w v).length = w := List.length_ofFn

theorem fixedBits_inj {w u v : ℕ} (hu : u < 2 ^ w) (hv : v < 2 ^ w)
    (h : fixedBits w u = fixedBits w v) : u = v := by
  have hf := List.ofFn_injective h
  have := congrArg Nat.ofBits hf
  rw [Nat.ofBits_testBit, Nat.ofBits_testBit, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at this
  exact this

theorem bin_injective : Function.Injective bin := by
  intro u v h
  have hs : u.size = v.size := by simpa [bin] using congrArg List.length h
  unfold bin at h
  rw [hs] at h
  exact fixedBits_inj (hs ▸ Nat.lt_size_self u) (Nat.lt_size_self v) h

theorem pairWords_inj {a b c d : Word} (h : pairWords a b = pairWords c d) : a = c ∧ b = d := by
  have := congrArg StackPair.decodePair h
  simpa using this

@[simp] theorem length_pairWords (a b : Word) :
    (pairWords a b).length = 2 * a.length + 1 + b.length := by
  simp [pairWords]; omega

/-- A list of numbers: `pairWords (bin v₁) (pairWords (bin v₂) (… []))`. -/
def encVec : List ℕ → Word
  | [] => []
  | v :: vs => pairWords (bin v) (encVec vs)

theorem encVec_injective : Function.Injective encVec := by
  intro l l' h
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons v vs => simp [encVec, pairWords] at h
  | cons v vs ih => cases l' with
    | nil => simp [encVec, pairWords] at h
    | cons v' vs' =>
      obtain ⟨h1, h2⟩ := pairWords_inj h
      rw [bin_injective h1, ih h2]

theorem length_le_length_encVec (l : List ℕ) : l.length ≤ (encVec l).length := by
  induction l with
  | nil => simp [encVec]
  | cons v vs ih => simp [encVec]; omega

theorem sum_lt_two_pow_length_encVec (l : List ℕ) : l.sum < 2 ^ (encVec l).length := by
  induction l with
  | nil => simp [encVec]
  | cons v vs ih =>
    simp only [encVec, length_pairWords, List.sum_cons, bin, length_fixedBits]
    have hv := Nat.lt_size_self v
    have h1 : 2 ^ v.size ≤ 2 ^ (2 * v.size + (encVec vs).length) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (encVec vs).length ≤ 2 ^ (2 * v.size + (encVec vs).length) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (2 * v.size + 1 + (encVec vs).length) =
        2 * 2 ^ (2 * v.size + (encVec vs).length) := by
      rw [show 2 * v.size + 1 + (encVec vs).length = (2 * v.size + (encVec vs).length) + 1 by
        omega, pow_succ]; ring
    omega

/-! ### Valid states and their codes -/

variable {n : ℕ}

/-- Width of the register: the bit length of `∑ i, a i`, the largest subset sum. -/
def regWidth (a : Fin n → ℕ) : ℕ := (∑ i, a i).size

/-- A state is valid when its register fits in `regWidth a` bits. -/
def Valid (s : State n) : Prop := s.2.2 < 2 ^ regWidth s.1

theorem sumSel_le (a : Fin n → ℕ) (x : Fin n → Bool) : sumSel a x ≤ ∑ i, a i :=
  Finset.sum_le_sum fun i _ => by split <;> omega

theorem sumSel_lt (a : Fin n → ℕ) (x : Fin n → Bool) : sumSel a x < 2 ^ regWidth a :=
  lt_of_le_of_lt (sumSel_le a x) (Nat.lt_size_self _)

/-- `P` maps valid states to valid states: the register stays within `regWidth a` bits. -/
theorem valid_P {s : State n} (h : Valid s) : Valid (P s) :=
  Nat.xor_lt_two_pow h (sumSel_lt _ _)

/-- The weights, as a list of binary numbers. -/
def encWeights (a : Fin n → ℕ) : Word := encVec (List.ofFn a)

theorem encWeights_inj {m : ℕ} {a : Fin n → ℕ} {b : Fin m → ℕ}
    (h : encWeights a = encWeights b) : (⟨n, a⟩ : Σ n, Fin n → ℕ) = ⟨m, b⟩ :=
  List.ofFn_inj'.1 (encVec_injective h)

theorem regWidth_le (a : Fin n → ℕ) : regWidth a ≤ (encWeights a).length := by
  apply Nat.size_le.2
  have := sum_lt_two_pow_length_encVec (List.ofFn a)
  rwa [List.sum_ofFn] at this

theorem le_length_encWeights (a : Fin n → ℕ) : n ≤ (encWeights a).length := by
  have := length_le_length_encVec (List.ofFn a)
  simpa [encWeights] using this

/-- The code of a state `(a, x, y)`: weights, selection bits, then `y` in exactly
`regWidth a` bits. -/
def encState (s : AnyState) : Word :=
  pairWords (encWeights s.2.1) (pairWords (List.ofFn s.2.2.1) (fixedBits (regWidth s.2.1) s.2.2.2))

/-- The code of an output `(a, (b, z, t))`: a leading `true`, then the four components. -/
def encOut (o : AnyOut) : Word :=
  true :: pairWords (encWeights o.2.1)
    (pairWords (encWeights o.2.2.1) (pairWords (List.ofFn o.2.2.2.1) (bin o.2.2.2.2)))

theorem encState_inj {s s' : AnyState} (hs : Valid s.2) (hs' : Valid s'.2)
    (h : encState s = encState s') : s = s' := by
  obtain ⟨n, a, x, y⟩ := s
  obtain ⟨m, a', x', y'⟩ := s'
  obtain ⟨h1, h2⟩ := pairWords_inj h
  obtain ⟨h3, h4⟩ := pairWords_inj h2
  obtain ⟨rfl, ha⟩ := Sigma.mk.inj_iff.1 (encWeights_inj h1)
  obtain rfl := eq_of_heq ha
  obtain rfl := List.ofFn_injective h3
  obtain rfl := fixedBits_inj hs hs' h4
  rfl

theorem encOut_inj {o o' : AnyOut} (h : encOut o = encOut o') : o = o' := by
  obtain ⟨n, a, b, z, t⟩ := o
  obtain ⟨m, a', b', z', t'⟩ := o'
  simp only [encOut, List.cons.injEq, true_and] at h
  obtain ⟨h1, h2⟩ := pairWords_inj h
  obtain ⟨h3, h4⟩ := pairWords_inj h2
  obtain ⟨h5, h6⟩ := pairWords_inj h4
  obtain ⟨rfl, ha⟩ := Sigma.mk.inj_iff.1 (encWeights_inj h1)
  obtain rfl := eq_of_heq ha
  obtain ⟨-, hb⟩ := Sigma.mk.inj_iff.1 (encWeights_inj h3)
  obtain rfl := eq_of_heq hb
  obtain rfl := List.ofFn_injective h5
  obtain rfl := bin_injective h6
  rfl

/-! ### The bit-level map -/

/-- **The subset-sum XOR map at the bit level.** On the code of a valid state `s = (a, x, y)` it
writes the code of `F s = (a, s ⊕ P s) = (a, (0, 0, S_a(x)))`; every other word `w` goes to
`false :: w`, outside the range of `encOut`. -/
noncomputable def xorF (w : Word) : Word :=
  @dite _ (∃ s : AnyState, Valid s.2 ∧ encState s = w) (Classical.propDecidable _)
    (fun h => encOut ⟨h.choose.1, F h.choose.2⟩) (fun _ => false :: w)

theorem xorF_encState {s : AnyState} (hs : Valid s.2) :
    xorF (encState s) = encOut ⟨s.1, F s.2⟩ := by
  have h : ∃ s' : AnyState, Valid s'.2 ∧ encState s' = encState s := ⟨s, hs, rfl⟩
  unfold xorF
  rw [dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨hv, he⟩ := h.choose_spec
  rw [encState_inj hv hs he]

/-- The encoded target `tgt a t` is in the range of `xorF` iff the subset-sum instance
`(a, t)` is solvable. -/
theorem mem_range_xorF_iff (a : Fin n → ℕ) (t : ℕ) :
    encOut ⟨n, tgt a t⟩ ∈ Set.range xorF ↔ ∃ x, sumSel a x = t := by
  rw [← exists_F_eq_tgt_iff]
  constructor
  · rintro ⟨w, hw⟩
    unfold xorF at hw
    split at hw
    · rename_i h
      generalize h.choose = c at hw
      obtain ⟨m, s⟩ := c
      obtain ⟨hn, hF⟩ := Sigma.mk.inj_iff.1 (encOut_inj hw)
      subst hn
      exact ⟨_, eq_of_heq hF⟩
    · simp [encOut] at hw
  · rintro ⟨s, hs⟩
    have hv : Valid (s.1, s.2.1, 0) := Nat.two_pow_pos _
    refine ⟨encState ⟨n, (s.1, s.2.1, 0)⟩, ?_⟩
    rw [xorF_encState hv, ← hs, F_eq, F_eq]

/-- **Honesty**: `|w| ≤ 3 |xorF w|` for every word `w`. -/
theorem honest_xorF : Honest xorF := by
  refine ⟨Polynomial.C 3 * Polynomial.X, fun w => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  unfold xorF
  split
  · rename_i h
    obtain ⟨-, hw⟩ := h.choose_spec
    generalize h.choose = c at hw ⊢
    subst hw
    obtain ⟨m, a, x, y⟩ := c
    have h1 := regWidth_le a
    have h2 := le_length_encWeights a
    simp only [encState, encOut, F, length_pairWords, List.length_cons, List.length_ofFn,
      length_fixedBits]
    omega
  · simp; omega

/-! ### The reduction from the library's 3-SAT -/

/-- **The reduction at the bit level.** The code of a 3-CNF formula `φ` goes to the encoded
target `tgt (ssWeights φ) (ssTarget φ)` (formula translated by `toF8`); every other word goes
to the encoded target `1` with no weights, which is unsolvable. -/
noncomputable def ssRed (w : Word) : Word :=
  @dite _ (∃ φ : SAT.CNF, SAT.encode φ = w ∧ SAT.IsThreeCNF φ) (Classical.propDecidable _)
    (fun h => encOut ⟨ssSize (toF8 h.choose),
      tgt (ssWeights (toF8 h.choose)) (ssTarget (toF8 h.choose))⟩)
    (fun _ => encOut ⟨0, tgt (fun _ => 0) 1⟩)

/-- **3-SAT reduces to inverting `xorF`**: `w ∈ 3-SAT` iff `ssRed w` is in the range of
`xorF`. -/
theorem threeSAT_iff_mem_range (w : Word) : SAT.ThreeSAT w ↔ ssRed w ∈ Set.range xorF := by
  by_cases h : ∃ φ : SAT.CNF, SAT.encode φ = w ∧ SAT.IsThreeCNF φ
  · unfold ssRed
    rw [dite_eq_left_of_eq_true (eq_true h), mem_range_xorF_iff]
    have hs := satisfiable_iff_subsetSum (toF8 h.choose) (three_toF8 h.choose_spec.2)
    rw [satisfiable_toF8] at hs
    rw [show (∃ x, sumSel (ssWeights (toF8 h.choose)) x = ssTarget (toF8 h.choose)) ↔
      SAT.Satisfiable h.choose from hs.symm]
    constructor
    · rintro ⟨φ, rfl, -, hsat⟩
      rwa [SAT.encode_injective _ _ h.choose_spec.1]
    · intro hsat
      exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, hsat⟩
  · unfold ssRed
    rw [dite_eq_right_of_eq_false (eq_false h), mem_range_xorF_iff]
    constructor
    · rintro ⟨φ, he, h3, -⟩
      exact absurd ⟨φ, he, h3⟩ h
    · rintro ⟨x, hx⟩
      simp [sumSel] at hx

/-! ### The machine-level statements -/

/-- For every polynomial-time `g`, the
test `xorF (g (ssRed w)) = ssRed w` is decidable in polynomial time. (The syntax check of the
old test is absorbed into `ssRed`.) -/
def InverterTestInP : Prop :=
  ∀ g : Word → Word, PolyTime g → InP (fun w => xorF (g (ssRed w)) = ssRed w)

/-- `InverterTestInP` holds once `xorF` and `ssRed` are polynomial-time: pair the two sides
(`polyTime_pair`) and compare (`inP_eqLang`). -/
theorem inverterTestInP (hf : PolyTime xorF) (hred : PolyTime ssRed) : InverterTestInP :=
  fun g hg => inP_eq (A := fun w => xorF (g (ssRed w))) (B := ssRed)
    (polyTime_comp hf (polyTime_comp hg hred)) hred

/-- A polynomial-time inverter of `xorF` puts the library's 3-SAT in P. -/
theorem inP_threeSAT_of_inverter (hT : InverterTestInP) {g : Word → Word} (hg : PolyTime g)
    (hinv : InvertsOnRange xorF g) : InP SAT.ThreeSAT := by
  have h : SAT.ThreeSAT = fun w => xorF (g (ssRed w)) = ssRed w :=
    funext fun w => propext ((threeSAT_iff_mem_range w).trans
      ⟨fun hw => hinv _ hw, fun hw => ⟨_, hw⟩⟩)
  rw [h]
  exact hT g hg

/-- **P ≠ NP ⇒ `xorF` is worst-case one-way**, conditional on `PolyTime xorF` and
`PolyTime ssRed`. Cook–Levin for 3-SAT (`inP_threeSAT_iff_pEqNP`) is proved. -/
theorem worstCaseOneWay_xorF_of_not_pEqNP (hf : PolyTime xorF) (hred : PolyTime ssRed)
    (h : ¬ PEqNP) : WorstCaseOneWay xorF :=
  ⟨hf, honest_xorF, fun ⟨_, hg, hinv⟩ =>
    h (inP_threeSAT_iff_pEqNP.1 (inP_threeSAT_of_inverter (inverterTestInP hf hred) hg hinv))⟩

/-- **The subset-sum XOR map is worst-case one-way iff P ≠ NP** (single-tape model), conditional
on `PolyTime xorF`, `PolyTime ssRed` and `PreLangMachines`. Neither side is asserted. -/
theorem worstCaseOneWay_subsetSumXor_iff_not_pEqNP (hf : PolyTime xorF)
    (hred : PolyTime ssRed) (hM : PreLangMachines) : WorstCaseOneWay xorF ↔ ¬ PEqNP :=
  ⟨fun hw => not_pEqNP_of_worstCaseOneWay hM hw, worstCaseOneWay_xorF_of_not_pEqNP hf hred⟩

/-! ### Non-vacuity -/

/-- The empty formula is a 3-CNF formula and is satisfiable, so its code is in 3-SAT and
`ssRed` sends it into the range of `xorF`. -/
example : ssRed (SAT.encode []) ∈ Set.range xorF :=
  (threeSAT_iff_mem_range _).1 ⟨[], rfl, by simp [SAT.IsThreeCNF], ⟨fun _ => true, rfl⟩⟩

/-- The one-weight state `(a, x, y) = ((5), (true), 3)` is valid (`regWidth = 3` bits) and
`xorF` sends its code to the encoded target `5`. -/
example : xorF (encState ⟨1, (fun _ => 5, fun _ => true, 3)⟩) =
    encOut ⟨1, tgt (fun _ => 5) 5⟩ := by
  have h5 : (∑ _i : Fin 1, (5 : ℕ)) = 5 := by simp
  have hv : Valid ((fun _ => 5, fun _ => true, 3) : State 1) := by
    show 3 < 2 ^ Nat.size (∑ _i : Fin 1, (5 : ℕ))
    rw [h5]
    exact lt_trans (by norm_num) (Nat.lt_size_self 5)
  rw [xorF_encState hv, F_eq]
  rfl

end PNP.Machine.SSX
end

/-! ## Source file `CobhamLean/Machine/BinAdd.lean` (module `CobhamLean.Machine.BinAdd`). -/

section
/-!
# Binary addition in the single-tape machine model

`bin v` (`CobhamLean/Machine/SubsetSumXor.lean`) is the binary expansion of `v`, least
significant bit first, with `Nat.size v` bits. This file proves

* `polyTime_binAdd`: `pairWords (bin u) (bin v) ↦ bin (u + v)` is `PolyTime`;
* `polyTime_addVal`: more generally `w ↦ bin (val (pairFst w) + val (pairSnd w))`, where
  `val` reads any word as a binary number (least significant bit first);
* `polyTime_trimBits`: `l ↦ bin (val l)` (strip high zero bits).

The adder is a carry loop: the state `pairWords u (pairWords v (c :: r))` holds the remaining
bits of both summands, the carry `c` and the sum bits produced so far (most significant first);
one step consumes one bit of each summand. It is run `|w|` times with `polyTime_iterW`.
-/

namespace PNP.Machine.BinAdd

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith PNP.Machine.SSX

/-! ### Words as binary numbers -/

/-- The value of a word read in binary, least significant bit first. -/
def val : Word → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * val l

@[simp] theorem val_nil : val [] = 0 := rfl
@[simp] theorem val_cons (b : Bool) (l : Word) : val (b :: l) = b.toNat + 2 * val l := rfl

theorem val_head_tail (l : Word) : val l = (l.headD false).toNat + 2 * val l.tail := by
  cases l <;> simp

theorem val_append_singleton (l : Word) (b : Bool) :
    val (l ++ [b]) = val l + b.toNat * 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, pow_succ]; ring

theorem val_lt (l : Word) : val l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp [pow_succ] <;> omega

/-- Strip the trailing (most significant) zero bits. -/
def trim : Word → Word
  | [] => []
  | b :: l => match b, trim l with
    | false, [] => []
    | b, t => b :: t

theorem trim_cons_true (l : Word) : trim (true :: l) = true :: trim l := by
  simp only [trim]

theorem trim_cons_false (l : Word) :
    trim (false :: l) = if trim l = [] then [] else false :: trim l := by
  simp only [trim]
  cases trim l <;> simp

theorem trim_append_true (l : Word) : trim (l ++ [true]) = l ++ [true] := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [trim_cons_true, trim_cons_false, ih]

theorem trim_append_false (l : Word) : trim (l ++ [false]) = trim l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [trim_cons_true, trim_cons_false, ih]

theorem trim_reverse (m : Word) : trim m.reverse = (m.dropWhile (fun b => !b)).reverse := by
  induction m with
  | nil => rfl
  | cons b m ih =>
    cases b
    · simp [trim_append_false, ih]
    · simp [trim_append_true]

theorem bin_zero : bin 0 = [] := rfl

theorem bin_bit (b : Bool) (v : ℕ) (h : ¬ (v = 0 ∧ b = false)) :
    bin (b.toNat + 2 * v) = b :: bin v := by
  have hb : b.toNat + 2 * v = Nat.bit b v := by rw [Nat.bit_val]; ring
  have hne : Nat.bit b v ≠ 0 := by
    rw [← hb]; cases b <;> simp at h ⊢ <;> omega
  rw [hb]
  unfold bin fixedBits
  rw [Nat.size_bit hne, List.ofFn_succ]
  simp only [Fin.val_zero, Nat.testBit_bit_zero, Fin.val_succ, Nat.testBit_bit_succ]

theorem bin_eq_nil_iff (v : ℕ) : bin v = [] ↔ v = 0 := by
  simp [bin, fixedBits, Nat.size_eq_zero]

/-- `bin (val l)` strips the high zero bits of `l`. -/
theorem bin_val (l : Word) : bin (val l) = trim l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · rw [trim_cons_false, ← ih]
      by_cases h : val l = 0
      · simp [h, bin_zero]
      · rw [val_cons, bin_bit false _ (by simp [h]), if_neg (by rw [bin_eq_nil_iff]; exact h)]
    · rw [trim_cons_true, ← ih, val_cons, bin_bit true _ (by simp)]

theorem val_bin (v : ℕ) : val (bin v) = v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · rfl
    · have hv' : (v % 2 == 1).toNat + 2 * (v / 2) = v := by
        rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h] <;> omega
      rw [← hv', bin_bit _ _ (by intro h; rcases Nat.mod_two_eq_zero_or_one v with h' | h' <;>
        simp_all <;> omega), val_cons, ih _ (by omega)]

/-! ### Dropping leading zeros -/

/-- Drop one leading `false`. -/
def dropStep (x : Word) : Word := headCase x x x.tail x

theorem polyTime_dropStep : PolyTime dropStep :=
  polyTime_branchHead polyTime_id polyTime_tail polyTime_id


theorem iterate_dropStep : ∀ (x : Word) (n : ℕ), x.length ≤ n →
    iterate dropStep n x = x.dropWhile (fun b => !b)
  | [], n, _ => iterate_fixed rfl n
  | true :: y, n, _ => by rw [iterate_fixed rfl n]; simp
  | false :: y, n + 1, h => by
    simp only [iterate, dropStep, headCase, List.tail_cons]
    rw [iterate_dropStep y n (by simp at h; omega)]
    simp

theorem length_iterate_dropStep : ∀ (x : Word) (n : ℕ), (iterate dropStep n x).length ≤ x.length
  | [], n => by rw [iterate_fixed rfl n]
  | true :: y, n => by rw [iterate_fixed rfl n]
  | false :: y, 0 => le_rfl
  | false :: y, n + 1 => by
    simp only [iterate, dropStep, headCase, List.tail_cons, List.length_cons]
    have := length_iterate_dropStep y n
    omega

theorem polyTime_dropFalse : PolyTime (fun x : Word => x.dropWhile (fun b => !b)) := by
  have h := polyTime_iterW polyTime_dropStep PolynomialBound.identity (fun x u i _ => by
    have := length_iterate_dropStep x i
    simp only [length_pairWords]
    omega)
  refine polyTime_congr (fun x => ?_) (polyTime_comp h (polyTime_pair polyTime_id polyTime_id))
  simp [iterW, iterate_dropStep x x.length le_rfl]

/-- `l ↦ bin (val l)`: strip the high zero bits. -/
theorem polyTime_trimBits : PolyTime (fun l => bin (val l)) :=
  polyTime_congr (fun l => by rw [bin_val, ← List.reverse_reverse l, trim_reverse,
      List.reverse_reverse])
    (polyTime_comp polyTime_reverse (polyTime_comp polyTime_dropFalse polyTime_reverse))

/-! ### The carry loop -/

/-- The sum bit of a full adder. -/
def sumBit (x y c : Bool) : Bool := xor (xor x y) c

/-- The carry bit of a full adder. -/
def carryBit (x y c : Bool) : Bool := (x && y) || (x && c) || (y && c)

theorem full_adder (x y c : Bool) :
    x.toNat + y.toNat + c.toNat = (sumBit x y c).toNat + 2 * (carryBit x y c).toNat := by
  cases x <;> cases y <;> cases c <;> rfl

/-- First summand of a state. -/
def stU (w : Word) : Word := pairFst w
/-- Second summand of a state. -/
def stV (w : Word) : Word := pairFst (pairSnd w)
/-- Carry and output bits of a state. -/
def stA (w : Word) : Word := pairSnd (pairSnd w)

/-- One step with fixed input bits `x y c`. -/
def addStepWith (x y c : Bool) (w : Word) : Word :=
  pairWords (stU w).tail (pairWords (stV w).tail (carryBit x y c :: sumBit x y c :: (stA w).tail))

/-- One step of the carry loop. -/
def addStep (w : Word) : Word :=
  addStepWith ((stU w).headD false) ((stV w).headD false) ((stA w).headD false) w

theorem polyTime_stU : PolyTime stU := polyTime_pairFst
theorem polyTime_stV : PolyTime stV := by
  unfold stV; exact polyTime_comp polyTime_pairFst polyTime_pairSnd
theorem polyTime_stA : PolyTime stA := by
  unfold stA; exact polyTime_comp polyTime_pairSnd polyTime_pairSnd

theorem polyTime_addStepWith (x y c : Bool) : PolyTime (addStepWith x y c) :=
  polyTime_pair (polyTime_comp polyTime_tail polyTime_stU)
    (polyTime_pair (polyTime_comp polyTime_tail polyTime_stV)
      (polyTime_comp (polyTime_cons _) (polyTime_comp (polyTime_cons _)
        (polyTime_comp polyTime_tail polyTime_stA))))

theorem polyTime_addStep : PolyTime addStep :=
  polyTime_bitCase (f := fun x w => addStepWith x ((stV w).headD false) ((stA w).headD false) w)
    polyTime_stU (fun x =>
    polyTime_bitCase (f := fun y w => addStepWith x y ((stA w).headD false) w) polyTime_stV
      (fun y => polyTime_bitCase (f := fun c w => addStepWith x y c w) polyTime_stA
        (fun c => polyTime_addStepWith x y c)))

theorem length_addStep (w : Word) : (addStep w).length ≤ w.length + 4 := by
  have h1 := length_pair_le w
  have h2 := length_pair_le (pairSnd w)
  simp only [addStep, addStepWith, length_pairWords, List.length_cons, stU, stV, stA,
    List.length_tail] at *
  omega

theorem length_iterate_addStep (w : Word) :
    ∀ n, (iterate addStep n w).length ≤ w.length + 4 * n := by
  intro n
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    simp only [iterate]
    have := ih (addStep w)
    have := length_addStep w
    omega

/-- The conserved quantity of the carry loop. -/
def addInv (w : Word) : ℕ :=
  (val (stU w) + val (stV w) + ((stA w).headD false).toNat) * 2 ^ (stA w).tail.length +
    val (stA w).tail.reverse

theorem addInv_addStep (w : Word) : addInv (addStep w) = addInv w := by
  simp only [addInv, addStep, addStepWith, stU, stV, stA, pairFst_pairWords, pairSnd_pairWords,
    List.headD_cons, List.tail_cons, List.length_cons, List.reverse_cons, val_append_singleton,
    List.length_reverse]
  conv_rhs => rw [val_head_tail (pairFst w), val_head_tail (pairFst (pairSnd w))]
  have hfa := full_adder ((pairFst w).headD false) ((pairFst (pairSnd w)).headD false)
    ((pairSnd (pairSnd w)).headD false)
  rw [pow_succ]
  have key := congrArg (· * 2 ^ (List.tail (pairSnd (pairSnd w))).length) hfa
  linarith [key]

theorem tail_length_stA_iterate (w : Word) :
    ∀ n, (stA (iterate addStep n w)).tail.length = (stA w).tail.length + n := by
  intro n
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    simp only [iterate]
    rw [ih]
    simp [addStep, addStepWith, stA]
    omega

theorem addInv_iterate (w : Word) : ∀ n, addInv (iterate addStep n w) = addInv w := by
  intro n
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [iterate]; rw [ih, addInv_addStep]

/-- The initial state `pairWords x (pairWords y [false])`. -/
def addInit (w : Word) : Word := pairWords (pairFst w) (pairWords (pairSnd w) [false])

/-- The adder: run the loop `|w|` times, then read off the output bits. -/
def addW (w : Word) : Word :=
  bin (val ((stA (iterate addStep w.length (addInit w))).tail.reverse))

theorem polyTime_addW : PolyTime addW := by
  have hit := polyTime_iterW polyTime_addStep
    ((PolynomialBound.constant 5).mul PolynomialBound.identity) (fun x u i hi => by
      have := length_iterate_addStep x i
      simp only [length_pairWords]
      omega)
  have hloop : PolyTime (fun w => iterate addStep w.length (addInit w)) := by
    refine polyTime_congr (fun w => ?_)
      (polyTime_comp hit (polyTime_pair (polyTime_pair polyTime_pairFst
        (polyTime_pair polyTime_pairSnd (polyTime_const [false]))) polyTime_id))
    simp [iterW, addInit]
  unfold addW
  exact (polyTime_comp polyTime_trimBits
    (polyTime_comp polyTime_reverse (polyTime_comp polyTime_tail
    (polyTime_comp polyTime_stA hloop))))

theorem addW_eq (w : Word) : addW w = bin (val (pairFst w) + val (pairSnd w)) := by
  unfold addW
  congr 1
  have hinv := addInv_iterate (addInit w) w.length
  have hlen := tail_length_stA_iterate (addInit w) w.length
  have hx := val_lt (pairFst w)
  have hy := val_lt (pairSnd w)
  -- the summands are below `2 ^ |w|`, so the high part of the invariant vanishes
  have hsum : val (pairFst w) + val (pairSnd w) < 2 ^ w.length := by
    by_cases hw : w = []
    · have hl0 := length_pair_le w
      have h0 : w.length = 0 := by simp [hw]
      have hf0 : (pairFst w).length = 0 := by omega
      have hs0 : (pairSnd w).length = 0 := by omega
      rw [hf0] at hx
      rw [hs0] at hy
      rw [h0]
      simp at hx hy ⊢
      omega
    · have hl := length_pair_lt hw
      have h1 : 2 ^ (pairFst w).length ≤ 2 ^ (w.length - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (pairSnd w).length ≤ 2 ^ (w.length - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ w.length = 2 * 2 ^ (w.length - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
  simp only [addInv, addInit, stU, stV, stA, pairFst_pairWords, pairSnd_pairWords,
    List.headD_cons, List.tail_cons, List.length_nil, List.reverse_nil, val_nil, pow_zero,
    Bool.toNat_false, mul_one, add_zero, zero_add] at hinv hlen ⊢
  generalize iterate addStep w.length (pairWords (pairFst w) (pairWords (pairSnd w) [false])) = S
    at hinv hlen ⊢
  rw [hlen] at hinv
  generalize val (pairFst S) + val (pairFst (pairSnd S)) +
    ((pairSnd (pairSnd S)).headD false).toNat = q at hinv
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simpa using hinv
  · have : 2 ^ w.length ≤ q * 2 ^ w.length := Nat.le_mul_of_pos_left _ hq
    omega

/-- **Binary addition on arbitrary words**: `w ↦ bin (val (pairFst w) + val (pairSnd w))`. -/
theorem polyTime_addVal : PolyTime (fun w => bin (val (pairFst w) + val (pairSnd w))) :=
  polyTime_congr addW_eq polyTime_addW

/-- **Binary addition.** There is a polynomial-time map sending `pairWords (bin u) (bin v)` to
`bin (u + v)` for all `u v`. -/
theorem polyTime_binAdd : ∃ g : Word → Word, PolyTime g ∧
    ∀ u v : ℕ, g (pairWords (bin u) (bin v)) = bin (u + v) :=
  ⟨_, polyTime_addVal, fun u v => by simp [val_bin]⟩

end PNP.Machine.BinAdd
end

/-! ## Source file `CobhamLean/Machine/XorF.lean` (module `CobhamLean.Machine.XorF`). Declarations `PNP.Machine.XorF.cite`, `PNP.Machine.XorF.cite_pos`, `PNP.Machine.XorF.cite_neg`, `PNP.Machine.XorF.polyTime_cite` of this file are in `CobhamLean.Core`. -/

section
/-!
# `xorF` is polynomial-time

`PNP.Machine.SSX.xorF` (`CobhamLean/Machine/SubsetSumXor.lean`) sends the code of a valid
state `(a, x, y)` to the code of `(a, (0, 0, S_a(x)))` and every other word `w` to
`false :: w`. This file proves `polyTime_xorF : PolyTime xorF`.

The machine is a loop over the weight list `encWeights a`: the state
`pairWords rest (pairWords xs (pairWords tot (pairWords sel ok)))` holds the unread weights, the
unread selection bits, the running total `∑ a`, the running selected sum (both in binary) and a
one-bit flag. One round reads one weight, checks that it is a canonical binary number and that a
selection bit is left, and adds. Afterwards a test checks the shape of the input, that all
weights and bits were used, and that `|y| = Nat.size (∑ a)`.
-/

namespace PNP.Machine.XorF

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith PNP.Machine.SSX
  PNP.Machine.SSX.Xor PNP.Machine.BinAdd

/-! `PNP.Machine.XorF.cite`, `PNP.Machine.XorF.cite_pos`, `PNP.Machine.XorF.cite_neg`, `PNP.Machine.XorF.polyTime_cite`: in `CobhamLean.Core` (core extract of this file). -/

/-! ### The loop state -/

/-- The loop state. -/
def mk (r x t s o : Word) : Word := pairWords r (pairWords x (pairWords t (pairWords s o)))

/-- Unread weights. -/
def gR (st : Word) : Word := pairFst st
/-- Unread selection bits. -/
def gX (st : Word) : Word := pairFst (pairSnd st)
/-- Running total. -/
def gT (st : Word) : Word := pairFst (pairSnd (pairSnd st))
/-- Running selected sum. -/
def gS (st : Word) : Word := pairFst (pairSnd (pairSnd (pairSnd st)))
/-- Flag. -/
def gO (st : Word) : Word := pairSnd (pairSnd (pairSnd (pairSnd st)))

@[simp] theorem gR_mk (r x t s o : Word) : gR (mk r x t s o) = r := by simp [gR, mk]
@[simp] theorem gX_mk (r x t s o : Word) : gX (mk r x t s o) = x := by simp [gX, mk]
@[simp] theorem gT_mk (r x t s o : Word) : gT (mk r x t s o) = t := by simp [gT, mk]
@[simp] theorem gS_mk (r x t s o : Word) : gS (mk r x t s o) = s := by simp [gS, mk]
@[simp] theorem gO_mk (r x t s o : Word) : gO (mk r x t s o) = o := by simp [gO, mk]

theorem polyTime_gR : PolyTime gR := polyTime_pairFst
theorem polyTime_gX : PolyTime gX := by
  unfold gX; exact polyTime_comp polyTime_pairFst polyTime_pairSnd
theorem polyTime_gT : PolyTime gT := by
  unfold gT; exact polyTime_comp polyTime_pairFst (polyTime_comp polyTime_pairSnd polyTime_pairSnd)
theorem polyTime_gS : PolyTime gS := by
  unfold gS
  exact polyTime_comp polyTime_pairFst (polyTime_comp polyTime_pairSnd
    (polyTime_comp polyTime_pairSnd polyTime_pairSnd))
theorem polyTime_gO : PolyTime gO := by
  unfold gO
  exact polyTime_comp polyTime_pairSnd (polyTime_comp polyTime_pairSnd
    (polyTime_comp polyTime_pairSnd polyTime_pairSnd))

theorem PolyTime.mk {r x t s o : Word → Word} (hr : PolyTime r) (hx : PolyTime x)
    (ht : PolyTime t) (hs : PolyTime s) (ho : PolyTime o) :
    PolyTime (fun w => mk (r w) (x w) (t w) (s w) (o w)) :=
  polyTime_pair hr (polyTime_pair hx (polyTime_pair ht (polyTime_pair hs ho)))

/-- Binary addition of two computed words. -/
theorem PolyTime.addv {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun w => bin (val (f w) + val (g w))) :=
  polyTime_congr (fun w => by simp) (polyTime_comp polyTime_addVal (polyTime_pair hf hg))

/-- The checks of one round: the unread part is a pair whose first component is a canonical
binary number, and a selection bit is left. -/
def RoundOk (st : Word) : Prop :=
  pairWords (pairFst (gR st)) (pairSnd (gR st)) = gR st ∧
    (bin (val (pairFst (gR st))) = pairFst (gR st) ∧ [true].length ≤ (gX st).length)

theorem inP_roundOk : InP RoundOk := by
  refine inP_and (inP_eq (polyTime_pair (polyTime_comp polyTime_pairFst polyTime_gR)
    (polyTime_comp polyTime_pairSnd polyTime_gR)) polyTime_gR) (inP_and ?_ ?_)
  · exact inP_eq (polyTime_comp polyTime_trimBits (polyTime_comp polyTime_pairFst polyTime_gR))
      (polyTime_comp polyTime_pairFst polyTime_gR)
  · exact inP_length_le (polyTime_const [true]) polyTime_gX

/-- One round with the selection bit `b`. -/
noncomputable def roundWith (b : Bool) (st : Word) : Word :=
  mk (pairSnd (gR st)) (gX st).tail (bin (val (gT st) + val (pairFst (gR st))))
    (if b then bin (val (gS st) + val (pairFst (gR st))) else gS st)
    (cite (RoundOk st) (gO st) [false])

/-- One round: nothing if no weight is left. -/
noncomputable def round (st : Word) : Word :=
  headCase (gR st) st (roundWith ((gX st).headD false) st) (roundWith ((gX st).headD false) st)

theorem polyTime_roundWith (b : Bool) : PolyTime (roundWith b) := by
  have hv : PolyTime (fun st => pairFst (gR st)) := polyTime_comp polyTime_pairFst polyTime_gR
  refine PolyTime.mk (polyTime_comp polyTime_pairSnd polyTime_gR)
    (polyTime_comp polyTime_tail polyTime_gX) (PolyTime.addv polyTime_gT hv) ?_
    (polyTime_cite inP_roundOk polyTime_gO (polyTime_const [false]))
  cases b
  · exact polyTime_gS
  · exact PolyTime.addv polyTime_gS hv

theorem polyTime_round : PolyTime round := by
  have h := polyTime_bitCase (p := gX) (f := roundWith) polyTime_gX polyTime_roundWith
  exact polyTime_branchOn polyTime_gR polyTime_id h h

/-! ### Lengths -/

theorem length_bin_add (a b : Word) : (bin (val a + val b)).length ≤ a.length + b.length + 1 := by
  simp only [bin, length_fixedBits]
  apply Nat.size_le.2
  have ha := val_lt a
  have hb := val_lt b
  have h1 : 2 ^ a.length ≤ 2 ^ (a.length + b.length) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ b.length ≤ 2 ^ (a.length + b.length) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

theorem length_roundWith (b : Bool) (st : Word) : (roundWith b st).length ≤ st.length + 9 := by
  have h1 := length_pair_le st
  have h2 := length_pair_le (pairSnd st)
  have h3 := length_pair_le (pairSnd (pairSnd st))
  have h4 := length_pair_le (pairSnd (pairSnd (pairSnd st)))
  have h5 := length_pair_le (pairFst st)
  have ht := length_bin_add (gT st) (pairFst (gR st))
  have hs := length_bin_add (gS st) (pairFst (gR st))
  have ho : (cite (RoundOk st) (gO st) [false]).length ≤ (gO st).length + 1 := by
    unfold cite; split <;> simp
  have hsel : (if b then bin (val (gS st) + val (pairFst (gR st))) else gS st).length ≤
      (gS st).length + (pairFst (gR st)).length + 1 := by
    split
    · exact hs
    · omega
  simp only [roundWith, mk, pairWords_length, List.length_tail, gR, gX, gT, gS, gO] at *
  omega

theorem length_round (st : Word) : (round st).length ≤ st.length + 9 := by
  unfold round
  rcases h : gR st with _ | ⟨_ | _, _⟩ <;> simp only [headCase]
  · omega
  all_goals exact length_roundWith _ st

theorem length_iterate_round : ∀ (n : ℕ) (st : Word),
    (iterate round n st).length ≤ st.length + 9 * n
  | 0, st => by simp
  | n + 1, st => by
    simp only [iterate]
    have := length_iterate_round n (round st)
    have := length_round st
    omega

/-! ### Lists of weights -/

/-- `encVec l` followed by an arbitrary tail. -/
def encApp (l : List ℕ) (r : Word) : Word := l.foldr (fun v r => pairWords (bin v) r) r

theorem encApp_nil_right (l : List ℕ) : encApp l [] = encVec l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [encApp, encVec] at ih ⊢; rw [ih]

/-- The selected sum of a list of weights. -/
def selSum : List ℕ → Word → ℕ
  | v :: l, b :: xs => (if b then v else 0) + selSum l xs
  | _, _ => 0

theorem selSum_ofFn : ∀ {n : ℕ} (a : Fin n → ℕ) (x : Fin n → Bool),
    selSum (List.ofFn a) (List.ofFn x) = sumSel a x
  | 0, a, x => by simp [selSum, sumSel]
  | n + 1, a, x => by
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [selSum]
    rw [selSum_ofFn (fun i => a i.succ) (fun i => x i.succ)]
    simp [sumSel, Fin.sum_univ_succ]

theorem round_of_ne (st : Word) (h : gR st ≠ []) :
    round st = roundWith ((gX st).headD false) st := by
  unfold round
  rcases hr : gR st with _ | ⟨_ | _, _⟩
  · exact absurd hr h
  all_goals rfl

theorem round_of_nil (st : Word) (h : gR st = []) : round st = st := by
  unfold round; rw [h]; rfl

theorem round_mk_cons (v : ℕ) (l : List ℕ) (r : Word) (b : Bool) (xs t s o : Word) :
    round (mk (encApp (v :: l) r) (b :: xs) t s o) =
      mk (encApp l r) xs (bin (val t + v)) (if b then bin (val s + v) else s) o := by
  have hok : RoundOk (mk (encApp (v :: l) r) (b :: xs) t s o) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [gR_mk, gX_mk, encApp, List.foldr, pairFst_pairWords, pairSnd_pairWords, val_bin,
        List.length_cons, List.length_nil] <;> omega
  rw [round_of_ne _ (by simp [encApp, pairWords])]
  unfold roundWith
  rw [cite_pos hok]
  simp [encApp, val_bin]

theorem iterate_add_apply (f : Word → Word) : ∀ (m n : ℕ) (x : Word),
    iterate f (m + n) x = iterate f n (iterate f m x)
  | 0, n, x => by simp
  | m + 1, n, x => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [iterate]
    exact iterate_add_apply f m n (f x)

theorem ite_bin (b : Bool) (S v : ℕ) :
    (if b then bin (S + v) else bin S) = bin (S + if b then v else 0) := by
  cases b <;> simp

/-- **The loop on a list of weights.** -/
theorem iterate_round_encApp : ∀ (l : List ℕ) (r xs : Word) (T S : ℕ) (o : Word),
    l.length ≤ xs.length →
    iterate round l.length (mk (encApp l r) xs (bin T) (bin S) o) =
      mk r (xs.drop l.length) (bin (T + l.sum)) (bin (S + selSum l xs)) o
  | [], r, xs, T, S, o, _ => by simp [encApp, selSum]
  | v :: l, r, [], T, S, o, h => by simp at h
  | v :: l, r, b :: xs, T, S, o, h => by
    simp only [List.length_cons, iterate]
    rw [round_mk_cons, val_bin, val_bin, ite_bin,
      iterate_round_encApp l r xs (T + v) _ o (by simp at h; omega)]
    simp only [List.drop_succ_cons, List.sum_cons, selSum]
    congr 2 <;> ring

theorem encApp_append (l : List ℕ) (v : ℕ) (r : Word) :
    encApp (l ++ [v]) r = encApp l (pairWords (bin v) r) := by
  simp [encApp, List.foldr_append]

theorem selSum_append : ∀ (l : List ℕ) (X : Word) (v : ℕ), l.length < X.length →
    selSum (l ++ [v]) X = selSum l X + (if (X.drop l.length).headD false then v else 0)
  | [], b :: X, v, _ => by simp [selSum]
  | u :: l, b :: X, v, h => by
    simp only [List.cons_append, selSum, List.length_cons, List.drop_succ_cons]
    rw [selSum_append l X v (by simp at h; omega)]
    ring
  | _ :: _, [], _, h => by simp at h

/-- The loop invariant, relative to the initial weights `A` and selection bits `X`. -/
def Inv (A X st : Word) : Prop :=
  gO st = [true] → ∃ l : List ℕ, A = encApp l (gR st) ∧ l.length ≤ X.length ∧
    gX st = X.drop l.length ∧ gT st = bin l.sum ∧ gS st = bin (selSum l X)

theorem inv_round {A X st : Word} (h : Inv A X st) : Inv A X (round st) := by
  by_cases hr : gR st = []
  · rw [round_of_nil st hr]; exact h
  intro ho
  rw [round_of_ne st hr] at ho ⊢
  have ho' := ho
  unfold roundWith at ho'
  rw [gO_mk] at ho'
  by_cases hok : RoundOk st
  · rw [cite_pos hok] at ho'
    obtain ⟨l, hA, hl, hX, hT, hS⟩ := h ho'
    obtain ⟨hpair, hcan, hlen⟩ := hok
    have hlt : l.length < X.length := by
      have : 1 ≤ (X.drop l.length).length := by rw [← hX]; simpa using hlen
      simp at this; omega
    set v := pairFst (gR st)
    refine ⟨l ++ [val v], ?_, by simp; omega, ?_, ?_, ?_⟩
    · rw [encApp_append, hA, hcan]
      simp only [roundWith, gR_mk]
      rw [hpair]
    · simp only [roundWith, gX_mk, hX, List.length_append, List.length_singleton]
      rw [List.tail_drop]
    · simp only [roundWith, gT_mk, hT, val_bin, List.sum_append, List.sum_singleton]
      rfl
    · simp only [roundWith, gS_mk, hS, val_bin, hX]
      rw [selSum_append l X _ hlt, ← ite_bin]
  · rw [cite_neg hok] at ho'
    simp at ho'

theorem inv_iterate {A X : Word} : ∀ (n : ℕ) (st : Word), Inv A X st →
    Inv A X (iterate round n st)
  | 0, st, h => h
  | n + 1, st, h => inv_iterate n (round st) (inv_round h)

theorem inv_init (A X : Word) : Inv A X (mk A X [] [] [true]) := fun _ =>
  ⟨[], by simp [encApp], by simp, by simp, by simp [bin_zero], by simp [selSum, bin_zero]⟩

/-! ### The final test and the output -/

/-- The loop run `|w|` times on the weights and selection bits of `w`. -/
noncomputable def loopEnd (w : Word) : Word :=
  iterate round w.length (mk (pairFst w) (pairFst (pairSnd w)) [] [] [true])

theorem polyTime_loopEnd : PolyTime loopEnd := by
  have h := polyTime_iterW polyTime_round
    ((PolynomialBound.constant 10).mul PolynomialBound.identity) (fun x u i hi => by
      have := length_iterate_round i x
      simp only [pairWords_length]
      omega)
  refine polyTime_congr (fun w => ?_) (polyTime_comp h (polyTime_pair
    (PolyTime.mk polyTime_pairFst (polyTime_comp polyTime_pairFst polyTime_pairSnd)
      (polyTime_const []) (polyTime_const []) (polyTime_const [true])) polyTime_id))
  simp [iterW, loopEnd]

/-- `w` is the code of a valid state. -/
def Checks (w : Word) : Prop :=
  pairWords (pairFst w) (pairWords (pairFst (pairSnd w)) (pairSnd (pairSnd w))) = w ∧
    (gR (loopEnd w) = [] ∧ (gX (loopEnd w) = [] ∧ (gO (loopEnd w) = [true] ∧
      ((pairSnd (pairSnd w)).length ≤ (gT (loopEnd w)).length ∧
        (gT (loopEnd w)).length ≤ (pairSnd (pairSnd w)).length))))

theorem inP_checks : InP Checks := by
  have hY : PolyTime (fun w => pairSnd (pairSnd w)) :=
    polyTime_comp polyTime_pairSnd polyTime_pairSnd
  have hT : PolyTime (fun w => gT (loopEnd w)) := polyTime_comp polyTime_gT polyTime_loopEnd
  refine inP_and (inP_eq (polyTime_pair polyTime_pairFst (polyTime_pair
    (polyTime_comp polyTime_pairFst polyTime_pairSnd) hY)) polyTime_id) (inP_and ?_
    (inP_and ?_ (inP_and ?_ (inP_and (inP_length_le hY hT) (inP_length_le hT hY)))))
  · exact inP_eq (polyTime_comp polyTime_gR polyTime_loopEnd) (polyTime_const [])
  · exact inP_eq (polyTime_comp polyTime_gX polyTime_loopEnd) (polyTime_const [])
  · exact inP_eq (polyTime_comp polyTime_gO polyTime_loopEnd) (polyTime_const [true])

/-- `false` repeated `|x|` times. -/
def zeros (x : Word) : Word := List.replicate x.length false

theorem polyTime_zeros : PolyTime zeros := by
  have h := polyTime_comp (polyTime_flatMapAppend [false] [false])
    (polyTime_pair polyTime_id (polyTime_const []))
  refine polyTime_congr (fun x => ?_) h
  simp only [pairFst_pairWords, pairSnd_pairWords, List.append_nil, zeros]
  induction x with
  | nil => rfl
  | cons b l ih => cases b <;> simp [code, ih, List.replicate_succ]

/-- The output on a valid code. -/
noncomputable def out (w : Word) : Word :=
  true :: pairWords (pairFst w) (pairWords (zeros (pairFst (pairSnd w)))
    (pairWords (zeros (pairFst (pairSnd w))) (gS (loopEnd w))))

theorem polyTime_out : PolyTime out := by
  have hz : PolyTime (fun w => zeros (pairFst (pairSnd w))) :=
    polyTime_comp polyTime_zeros (polyTime_comp polyTime_pairFst polyTime_pairSnd)
  unfold out
  exact polyTime_comp (polyTime_cons true) (polyTime_pair polyTime_pairFst
    (polyTime_pair hz (polyTime_pair hz (polyTime_comp polyTime_gS polyTime_loopEnd))))

/-- The computable form of `xorF`. -/
noncomputable def xorC (w : Word) : Word := cite (Checks w) (out w) (false :: w)

theorem polyTime_xorC : PolyTime xorC :=
  polyTime_cite inP_checks polyTime_out (polyTime_cons false)

/-! ### Correctness -/

theorem fixedBits_val : ∀ Y : Word, fixedBits Y.length (val Y) = Y
  | [] => rfl
  | b :: Y => by
    have h := fixedBits_val Y
    unfold fixedBits at h ⊢
    rw [List.length_cons, List.ofFn_succ]
    have hb : b.toNat + 2 * val Y = Nat.bit b (val Y) := by rw [Nat.bit_val]; ring
    simp only [val_cons, hb, Fin.val_zero, Nat.testBit_bit_zero, Fin.val_succ,
      Nat.testBit_bit_succ]
    rw [h]

theorem encVec_zeros : ∀ n : ℕ, encVec (List.replicate n 0) = List.replicate n false
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, encVec, encVec_zeros n, bin_zero, pairWords]
    rfl

theorem ofFn_getElem_eq (X : Word) (n : ℕ) (h : X.length = n) :
    List.ofFn (fun i : Fin n => X[i.val]'(h ▸ i.isLt)) = X := by
  subst h; exact List.ofFn_getElem

theorem sum_ofFn_eq {n : ℕ} (a : Fin n → ℕ) : ∑ i, a i = (List.ofFn a).sum :=
  List.sum_ofFn.symm

/-- **Soundness of the test.** -/
theorem checks_sound {w : Word} (h : Checks w) :
    ∃ s : AnyState, Valid s.2 ∧ encState s = w ∧ out w = encOut ⟨s.1, F s.2⟩ := by
  obtain ⟨hshape, hR, hX0, hO, hY1, hY2⟩ := h
  unfold loopEnd at hR hX0 hO hY1 hY2
  set A := pairFst w
  set X := pairFst (pairSnd w)
  set Y := pairSnd (pairSnd w)
  obtain ⟨l, hA, hl, hX, hT, hS⟩ := inv_iterate w.length _ (inv_init A X) hO
  rw [hR, encApp_nil_right] at hA
  have hXl : X.length = l.length := by
    have := congrArg List.length (hX.symm.trans hX0)
    simp at this; omega
  let n := l.length
  let a : Fin n → ℕ := fun i => l[i.val]
  let x : Fin n → Bool := fun i => X[i.val]'(by omega)
  have ha : List.ofFn a = l := List.ofFn_getElem
  have hx : List.ofFn x = X := ofFn_getElem_eq X n hXl
  have hreg : regWidth a = Y.length := by
    unfold regWidth
    rw [sum_ofFn_eq, ha]
    have := le_antisymm hY2 hY1
    rw [← this, hT]
    simp [bin]
  refine ⟨⟨n, a, x, val Y⟩, ?_, ?_, ?_⟩
  · show val Y < 2 ^ regWidth a
    rw [hreg]; exact val_lt Y
  · simp only [encState, encWeights, ha, hx, hreg, fixedBits_val]
    rw [← hA]
    exact hshape
  · simp only [out, loopEnd, encOut, F_eq, tgt, encWeights, ha, hx]
    rw [show (List.ofFn (0 : Fin n → ℕ)) = List.replicate n 0 from List.ofFn_const n 0,
      encVec_zeros, List.ofFn_const, ← selSum_ofFn, ha, hx, hS, zeros, hXl]
    rw [← hA]

/-- **Completeness of the test.** -/
theorem checks_complete {s : AnyState} (hs : Valid s.2) : Checks (encState s) := by
  obtain ⟨n, a, x, y⟩ := s
  have hn : (List.ofFn a).length ≤ (encState ⟨n, a, x, y⟩).length := by
    have := le_length_encWeights a
    simp only [encState, length_pairWords, List.length_ofFn] at this ⊢
    omega
  have hloop : loopEnd (encState ⟨n, a, x, y⟩) =
      mk [] [] (bin (List.ofFn a).sum) (bin (selSum (List.ofFn a) (List.ofFn x))) [true] := by
    unfold loopEnd
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
    rw [hk, iterate_add_apply]
    simp only [encState, encWeights, pairFst_pairWords, pairSnd_pairWords]
    rw [← encApp_nil_right, show ([] : Word) = bin 0 from rfl,
      iterate_round_encApp _ _ _ _ _ _ (by simp)]
    simp only [List.length_ofFn, List.drop_eq_nil_of_le (le_of_eq (List.length_ofFn (f := x))),
      zero_add]
    exact iterate_fixed (round_of_nil _ (gR_mk _ _ _ _ _)) k
  have hY : (fixedBits (regWidth a) y).length = (bin (List.ofFn a).sum).length := by
    simp [bin, regWidth, sum_ofFn_eq]
  unfold Checks
  rw [hloop]
  simp only [gR_mk, gX_mk, gO_mk, gT_mk]
  refine ⟨by simp [encState], trivial, trivial, trivial, ?_, ?_⟩ <;>
    simp only [encState, pairSnd_pairWords] <;> omega

/-- `xorC` agrees with `xorF` everywhere. -/
theorem xorC_eq (w : Word) : xorC w = xorF w := by
  unfold xorC
  by_cases h : ∃ s : AnyState, Valid s.2 ∧ encState s = w
  · obtain ⟨s, hs, rfl⟩ := h
    have hc := checks_complete hs
    obtain ⟨s', hs', he, ho⟩ := checks_sound hc
    rw [cite_pos hc, ho, ← he, xorF_encState hs']
  · have hc : ¬ Checks w := fun hc => by
      obtain ⟨s', hs', he, -⟩ := checks_sound hc
      exact h ⟨s', hs', he⟩
    rw [cite_neg hc]
    unfold xorF
    rw [dite_cond_eq_false (eq_false h)]

/-- **`xorF` is polynomial-time.** -/
theorem polyTime_xorF : PolyTime xorF := polyTime_congr xorC_eq polyTime_xorC

end PNP.Machine.XorF
end

/-! ## Source file `CobhamLean/Machine/PreLang.lean` (module `CobhamLean.Machine.PreLang`). Declarations `PNP.Machine.PreLang.polynomialBound_eval`, `PNP.Machine.PreLang.polyTime_unaryPoly` of this file are in `CobhamLean.Core`. -/

section
/-!
# The prefix-preimage language: membership in NP and search-to-decision

This file proves the named hypothesis `PNP.Machine.OneWay.PreLangMachines`
(`preLangMachines`): for every polynomial-time `f` with honesty bound `p`,

* `preLang f p ∈ NP`: the verifier decodes `pairCode y w`, checks that `w` is a prefix of the
  certificate `x`, that `|x| ≤ p(|y|)` (unary evaluation of `p`), and that `f x = y`;
* a polynomial-time decider for `preLang f p` yields a polynomial-time inverter of `f`:
  `p(|y|)` rounds of bit-by-bit prefix extension (`polyTime_iterW`).

Consequences: `not_pEqNP_of_worstCaseOneWay'` (a worst-case one-way function gives
`P ≠ NP`, no hypothesis left).
-/

namespace PNP.Machine.PreLang

open Complexity PNP.Machine PNP.Machine.OneWay PNP.Machine.Pairing PNP.Machine.Arith Polynomial

/-! `PNP.Machine.PreLang.polynomialBound_eval`, `PNP.Machine.PreLang.polyTime_unaryPoly`: in `CobhamLean.Core` (core extract of this file). -/

/-! ### The self-delimiting pair code -/

theorem pairCode_eq (y w : Word) :
    pairCode y w = y.flatMap (code [true, false] [true, true]) ++ false :: w := by
  unfold pairCode
  congr 1
  congr 1
  funext b
  cases b <;> rfl

theorem polyTime_pairCode : PolyTime (fun s => pairCode (pairFst s) (pairSnd s)) := by
  have h := polyTime_comp (polyTime_flatMapAppend [true, false] [true, true])
    (polyTime_pair polyTime_pairFst (polyTime_comp (polyTime_cons false) polyTime_pairSnd))
  exact polyTime_congr (fun s => by simp [pairCode_eq]) h

theorem PolyTime.pairCode {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => OneWay.pairCode (f x) (g x)) :=
  polyTime_congr (fun x => by simp) (polyTime_comp polyTime_pairCode (polyTime_pair hf hg))

/-- One decoding step on the state `pairWords acc rest`: if `rest` starts with `1 b`, push `b`
on `acc` and drop two bits; otherwise do nothing. -/
def pcStep (st : Word) : Word :=
  headCase (pairSnd st) st st
    (headCase (pairSnd st).tail st (pairWords (false :: pairFst st) (pairSnd st).tail.tail)
      (pairWords (true :: pairFst st) (pairSnd st).tail.tail))

theorem polyTime_pcStep : PolyTime pcStep := by
  have h2 : PolyTime (fun st : Word => (pairSnd st).tail.tail) :=
    polyTime_comp (g := fun x : Word => x.tail.tail) polyTime_drop2 polyTime_pairSnd
  exact polyTime_branchOn polyTime_pairSnd polyTime_id polyTime_id
    (polyTime_branchOn (polyTime_comp polyTime_tail polyTime_pairSnd) polyTime_id
      (polyTime_pair (polyTime_comp (polyTime_cons false) polyTime_pairFst) h2)
      (polyTime_pair (polyTime_comp (polyTime_cons true) polyTime_pairFst) h2))

theorem pcStep_pair (acc rest : Word) :
    pcStep (pairWords acc rest) = match rest with
      | true :: b :: r => pairWords (b :: acc) r
      | _ => pairWords acc rest := by
  unfold pcStep
  rcases rest with _ | ⟨_ | _, _ | ⟨_ | _, r⟩⟩ <;> simp [headCase]

theorem length_pcStep (st : Word) : (pcStep st).length ≤ st.length + 1 := by
  have h := length_pair_le st
  unfold pcStep
  rcases hs : pairSnd st with _ | ⟨_ | _, _ | ⟨_ | _, r⟩⟩ <;> simp [headCase] <;>
    rw [hs] at h <;> simp at h <;> omega

theorem length_iterate_pcStep : ∀ (n : ℕ) (st : Word),
    (iterate pcStep n st).length ≤ st.length + n
  | 0, st => by simp
  | n + 1, st => by
    simp only [iterate]
    have := length_iterate_pcStep n (pcStep st)
    have := length_pcStep st
    omega

theorem iterate_pcStep_pairCode : ∀ (y w acc : Word) (n : ℕ), y.length ≤ n →
    iterate pcStep n (pairWords acc (pairCode y w)) = pairWords (y.reverse ++ acc) (false :: w)
  | [], w, acc, n, _ => by
    simp only [pairCode, List.flatMap_nil, List.nil_append, List.reverse_nil]
    exact iterate_fixed (by rw [pcStep_pair]) n
  | b :: y, w, acc, n + 1, h => by
    simp only [iterate]
    have : pcStep (pairWords acc (pairCode (b :: y) w)) = pairWords (b :: acc) (pairCode y w) := by
      rw [pcStep_pair]; simp [pairCode]
    rw [this, iterate_pcStep_pairCode y w (b :: acc) n (by simp at h; omega)]
    simp

/-- The bits encoded by a reversed accumulator. -/
def flatAcc (acc : Word) : Word := acc.reverse.flatMap (fun b => [true, b])

theorem iterate_pcStep_inv : ∀ (n : ℕ) (acc rest : Word), ∃ acc' rest',
    iterate pcStep n (pairWords acc rest) = pairWords acc' rest' ∧
      flatAcc acc' ++ rest' = flatAcc acc ++ rest
  | 0, acc, rest => ⟨acc, rest, rfl, rfl⟩
  | n + 1, acc, rest => by
    simp only [iterate]
    rw [pcStep_pair]
    match rest with
    | [] => exact iterate_pcStep_inv n acc []
    | false :: t => exact iterate_pcStep_inv n acc _
    | [true] => exact iterate_pcStep_inv n acc _
    | true :: b :: r =>
      obtain ⟨a', r', h1, h2⟩ := iterate_pcStep_inv n (b :: acc) r
      refine ⟨a', r', h1, h2.trans ?_⟩
      simp [flatAcc]

/-- The decoder state after `|s|` steps. -/
def pcFinal (s : Word) : Word := iterate pcStep s.length (pairWords [] s)

/-- First component of a pair code (`y`). -/
def pcFst (s : Word) : Word := (pairFst (pcFinal s)).reverse
/-- Second component of a pair code (`w`). -/
def pcSnd (s : Word) : Word := (pairSnd (pcFinal s)).tail
/-- `s` is a pair code: the decoder stopped at a `0`. -/
def PcOk (s : Word) : Prop := take1 (pairSnd (pcFinal s)) = [false]

theorem polyTime_pcFinal : PolyTime pcFinal := by
  have h := polyTime_iterW polyTime_pcStep (PolynomialBound.identity) (fun x u i hi => by
    have := length_iterate_pcStep i x
    simp only [pairWords_length]
    omega)
  refine polyTime_congr (fun s => ?_) (polyTime_comp h
    (polyTime_pair (polyTime_pair (polyTime_const []) polyTime_id) polyTime_id))
  simp [iterW, pcFinal]

theorem polyTime_pcFst : PolyTime pcFst := by
  unfold pcFst; exact polyTime_comp polyTime_reverse (polyTime_comp polyTime_pairFst polyTime_pcFinal)

theorem polyTime_pcSnd : PolyTime pcSnd := by
  unfold pcSnd; exact polyTime_comp polyTime_tail (polyTime_comp polyTime_pairSnd polyTime_pcFinal)

theorem inP_pcOk : InP PcOk :=
  inP_eq (polyTime_comp polyTime_take1 (polyTime_comp polyTime_pairSnd polyTime_pcFinal))
    (polyTime_const [false])

theorem pc_of_pairCode (y w : Word) :
    pcFst (pairCode y w) = y ∧ pcSnd (pairCode y w) = w ∧ PcOk (pairCode y w) := by
  have h := iterate_pcStep_pairCode y w [] (pairCode y w).length
    (by rw [length_pairCode]; omega)
  refine ⟨by simp [pcFst, pcFinal, h], by simp [pcSnd, pcFinal, h],
    by simp [PcOk, pcFinal, h, take1, headCase]⟩

theorem eq_pairCode_of_pcOk {s : Word} (h : PcOk s) : s = pairCode (pcFst s) (pcSnd s) := by
  obtain ⟨acc, rest, h1, h2⟩ := iterate_pcStep_inv s.length [] s
  unfold PcOk pcFinal at h
  unfold pcFst pcSnd pcFinal
  rw [h1] at h ⊢
  simp only [pairFst_pairWords, pairSnd_pairWords] at h ⊢
  rcases rest with _ | ⟨_ | _, r⟩ <;> simp [take1, headCase] at h
  simp only [flatAcc, List.reverse_nil, List.flatMap_nil, List.nil_append] at h2
  rw [← h2]
  simp [pairCode]

theorem pcOk_iff (s : Word) : PcOk s ↔ ∃ y w, s = pairCode y w := by
  constructor
  · intro h; exact ⟨_, _, eq_pairCode_of_pcOk h⟩
  · rintro ⟨y, w, rfl⟩; exact (pc_of_pairCode y w).2.2

/-! ### Membership in NP -/

/-- The verifier relation, on `pairWords s x`. -/
def Verifier (f : Word → Word) (p : Polynomial ℕ) (t : Word) : Prop :=
  PcOk (pairFst t) ∧
    ((pairSnd t).take (pcSnd (pairFst t)).length = pcSnd (pairFst t) ∧
    ((pairSnd t).length ≤ (List.replicate (p.eval (pcFst (pairFst t)).length) true).length ∧
    f (pairSnd t) = pcFst (pairFst t)))

theorem inP_verifier {f : Word → Word} (hf : PolyTime f) (p : Polynomial ℕ) :
    InP (Verifier f p) := by
  have hs : PolyTime (fun t => pcSnd (pairFst t)) := polyTime_comp polyTime_pcSnd polyTime_pairFst
  have hy : PolyTime (fun t => pcFst (pairFst t)) := polyTime_comp polyTime_pcFst polyTime_pairFst
  refine inP_and (inP_of_polyRed inP_pcOk ⟨pairFst, polyTime_pairFst, fun _ => Iff.rfl⟩)
    (inP_and ?_ (inP_and ?_ ?_))
  · exact inP_eq (A := fun t => (pairSnd t).take (pcSnd (pairFst t)).length)
      (polyTime_congr (fun t => by simp) (polyTime_comp polyTime_take (polyTime_pair hs
        polyTime_pairSnd))) hs
  · exact inP_length_le polyTime_pairSnd (polyTime_comp (polyTime_unaryPoly p) hy)
  · exact inP_eq (polyTime_comp hf polyTime_pairSnd) hy

theorem prefix_iff_take (w x : Word) : w <+: x ↔ x.take w.length = w :=
  ⟨fun h => List.prefix_iff_eq_take.1 h |>.symm, fun h => h ▸ List.take_prefix _ _⟩

/-- **`preLang f p ∈ NP`** for polynomial-time `f`. -/
theorem inNP_preLang {f : Word → Word} (hf : PolyTime f) (p : Polynomial ℕ) :
    InNP (preLang f p) := by
  obtain ⟨M, hM, hV⟩ := inP_verifier hf p
  obtain ⟨c, k, hck⟩ := polynomialBound_eval p
  refine ⟨M, c, k, hM, fun s => ?_⟩
  constructor
  · rintro ⟨y, w, rfl, x, hwx, hx, hfx⟩
    obtain ⟨h1, h2, h3⟩ := pc_of_pairCode y w
    refine ⟨x, ?_, (hV _).1 ?_⟩
    · have hy : y.length ≤ (pairCode y w).length := by rw [length_pairCode]; omega
      exact le_trans hx (le_trans (hck _) (powerBound_mono c k hy))
    · simp only [Verifier, pairFst_pairWords, pairSnd_pairWords, h1, h2, List.length_replicate]
      exact ⟨h3, (prefix_iff_take w x).1 hwx, hx, hfx⟩
  · rintro ⟨x, -, hacc⟩
    obtain ⟨h1, h2, h3, h4⟩ := (hV _).2 hacc
    simp only [pairFst_pairWords, pairSnd_pairWords, List.length_replicate] at h1 h2 h3 h4
    exact ⟨_, _, eq_pairCode_of_pcOk h1, x, (prefix_iff_take _ _).2 h2, h3, h4⟩

/-! ### Search to decision -/

section Search

variable (f : Word → Word) (p : Polynomial ℕ)

/-- `w` extends to a preimage of `y` of length at most `p(|y|)`. -/
def Good (y w : Word) : Prop := ∃ x, w <+: x ∧ x.length ≤ p.eval y.length ∧ f x = y

theorem preLang_pairCode (y w : Word) : preLang f p (pairCode y w) ↔ Good f p y w := by
  constructor
  · rintro ⟨y', w', h, hx⟩
    obtain ⟨rfl, rfl⟩ := pairCode_injective h
    exact hx
  · intro h; exact ⟨y, w, rfl, h⟩

/-- One round on the state `pairWords y w`, given the two answers `a`, `b` of the decider for
`w ++ [false]`, `w ++ [true]`. -/
def roundWith (a b : Bool) (st : Word) : Word :=
  if a then pairWords (pairFst st) (pairSnd st ++ [false])
  else if b then pairWords (pairFst st) (pairSnd st ++ [true]) else st

/-- The query for extending by `b`. -/
def query (b : Bool) (st : Word) : Word := pairCode (pairFst st) (pairSnd st ++ [b])

/-- One round of the search, with a decider `δ`. -/
def round (δ : Word → Word) (st : Word) : Word :=
  roundWith ((δ (query false st)).headD false) ((δ (query true st)).headD false) st

theorem polyTime_query (b : Bool) : PolyTime (query b) :=
  PolyTime.pairCode polyTime_pairFst (PolyTime.append polyTime_pairSnd (polyTime_const [b]))

theorem polyTime_roundWith (a b : Bool) : PolyTime (roundWith a b) := by
  have hext : ∀ c : Bool, PolyTime (fun st => pairWords (pairFst st) (pairSnd st ++ [c])) :=
    fun c => polyTime_pair polyTime_pairFst (PolyTime.append polyTime_pairSnd (polyTime_const [c]))
  cases a <;> cases b <;> unfold roundWith <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    first | exact hext _ | exact polyTime_id

theorem polyTime_round {δ : Word → Word} (hδ : PolyTime δ) : PolyTime (round δ) :=
  polyTime_bitCase (p := fun st => δ (query false st))
    (f := fun a st => roundWith a ((δ (query true st)).headD false) st)
    (polyTime_comp hδ (polyTime_query false)) (fun a =>
      polyTime_bitCase (p := fun st => δ (query true st)) (f := fun b st => roundWith a b st)
        (polyTime_comp hδ (polyTime_query true)) (fun b => polyTime_roundWith a b))

theorem length_round (δ : Word → Word) (st : Word) : (round δ st).length ≤ st.length + 2 := by
  have h := length_pair_le st
  unfold round roundWith
  split_ifs <;> (try simp only [pairWords_length, List.length_append, List.length_singleton])
    <;> omega

theorem length_iterate_round (δ : Word → Word) : ∀ (n : ℕ) (st : Word),
    (iterate (round δ) n st).length ≤ st.length + 2 * n
  | 0, st => by simp
  | n + 1, st => by
    simp only [iterate]
    have := length_iterate_round δ n (round δ st)
    have := length_round δ st
    omega

variable {f p}

theorem good_extend {y w : Word} (hg : Good f p y w) (hne : ¬ Good f p y (w ++ [false]))
    (hnt : ¬ Good f p y (w ++ [true])) : f w = y := by
  obtain ⟨x, ⟨t, rfl⟩, hx, hfx⟩ := hg
  rcases t with _ | ⟨b, t⟩
  · simpa using hfx
  · exfalso
    cases b
    · exact hne ⟨_, ⟨t, by simp⟩, hx, hfx⟩
    · exact hnt ⟨_, ⟨t, by simp⟩, hx, hfx⟩

/-- The search invariant after `i` rounds: `w` is good, and either it has length at least `i`
or neither one-bit extension is good (the search has stopped). -/
def Inv (y : Word) (i : ℕ) (w : Word) : Prop :=
  Good f p y w ∧ (i ≤ w.length ∨ (¬ Good f p y (w ++ [false]) ∧ ¬ Good f p y (w ++ [true])))

theorem inv_iterate {δ : Word → Word}
    (hδ : ∀ s, δ s = [@decide (preLang f p s) (Classical.propDecidable _)]) (y : Word) :
    ∀ (n i : ℕ) (w : Word), Inv (f := f) (p := p) y i w →
      ∃ w', iterate (round δ) n (pairWords y w) = pairWords y w' ∧
        Inv (f := f) (p := p) y (i + n) w'
  | 0, i, w, h => ⟨w, rfl, h⟩
  | n + 1, i, w, ⟨hg, hl⟩ => by
    simp only [iterate]
    have hq : ∀ b, (δ (query b (pairWords y w))).headD false =
        @decide (Good f p y (w ++ [b])) (Classical.propDecidable _) := by
      intro b
      rw [hδ, query, pairFst_pairWords, pairSnd_pairWords]
      simp only [List.headD_cons]
      exact decide_eq_decide.2 (preLang_pairCode f p y _)
    rw [show i + (n + 1) = i + 1 + n by omega]
    unfold round
    rw [hq, hq]
    by_cases h0 : Good f p y (w ++ [false])
    · have hl' : i ≤ w.length := by
        rcases hl with hl | hl
        · exact hl
        · exact absurd h0 hl.1
      simp only [roundWith, h0, decide_true, ite_true, pairFst_pairWords, pairSnd_pairWords]
      exact inv_iterate hδ y n (i + 1) (w ++ [false]) ⟨h0, Or.inl (by simp; omega)⟩
    · by_cases h1 : Good f p y (w ++ [true])
      · have hl' : i ≤ w.length := by
          rcases hl with hl | hl
          · exact hl
          · exact absurd h1 hl.2
        simp only [roundWith, h0, h1, decide_true, decide_false, ite_true, pairFst_pairWords,
          pairSnd_pairWords, Bool.false_eq_true, ite_false]
        exact inv_iterate hδ y n (i + 1) (w ++ [true]) ⟨h1, Or.inl (by simp; omega)⟩
      · simp only [roundWith, h0, h1, decide_false, Bool.false_eq_true, ite_false]
        exact inv_iterate hδ y n (i + 1) w ⟨hg, Or.inr ⟨h0, h1⟩⟩

theorem eq_of_inv {y w : Word} (h : Inv (f := f) (p := p) y (p.eval y.length) w) : f w = y := by
  obtain ⟨hg, hl⟩ := h
  rcases hl with hl | ⟨h0, h1⟩
  · obtain ⟨x, hwx, hx, hfx⟩ := hg
    have := hwx.eq_of_length (le_antisymm hwx.length_le (le_trans hx hl))
    rw [this]; exact hfx
  · exact good_extend hg h0 h1

/-- The inverter: `p(|y|)` rounds from `pairWords y []`, then the second component. -/
def searchInv (δ : Word → Word) (y : Word) : Word :=
  pairSnd (iterate (round δ) (p.eval y.length) (pairWords y []))

theorem searchInv_spec {δ : Word → Word}
    (hδ : ∀ s, δ s = [@decide (preLang f p s) (Classical.propDecidable _)])
    (hp : ∀ x, x.length ≤ p.eval (f x).length) : InvertsOnRange f (searchInv (p := p) δ) := by
  rintro y ⟨x, rfl⟩
  have h0 : Inv (f := f) (p := p) (f x) 0 [] :=
    ⟨⟨x, List.nil_prefix, hp x, rfl⟩, Or.inl (Nat.zero_le _)⟩
  obtain ⟨w', h1, h2⟩ := inv_iterate hδ (f x) _ 0 [] h0
  rw [Nat.zero_add] at h2
  unfold searchInv
  rw [h1, pairSnd_pairWords]
  exact eq_of_inv h2

theorem polyTime_searchInv {δ : Word → Word} (hδ : PolyTime δ) :
    PolyTime (searchInv (p := p) δ) := by
  have h := polyTime_iterW (polyTime_round hδ)
    ((PolynomialBound.constant 2).mul PolynomialBound.identity) (fun x u i hi => by
      have := length_iterate_round δ i x
      simp only [pairWords_length]
      omega)
  refine polyTime_congr (fun y => ?_) (polyTime_comp polyTime_pairSnd (polyTime_comp h
    (polyTime_pair (polyTime_pair polyTime_id (polyTime_const [])) (polyTime_unaryPoly p))))
  simp [iterW, searchInv]

end Search

/-! ### The named hypothesis, proved -/

/-- **`PreLangMachines` holds** in the single-tape model. -/
theorem preLangMachines : PreLangMachines := by
  intro f p hf hp
  refine ⟨inNP_preLang hf p, fun hP => ?_⟩
  have hδ := polyTime_indicator_of_inP hP
  exact ⟨_, polyTime_searchInv hδ, searchInv_spec (fun _ => rfl) hp⟩

/-- **A worst-case one-way function gives `P ≠ NP`**, with no hypothesis. -/
theorem not_pEqNP_of_worstCaseOneWay' {f : Word → Word} (hf : WorstCaseOneWay f) : ¬ PEqNP :=
  not_pEqNP_of_worstCaseOneWay preLangMachines hf

end PNP.Machine.PreLang
end

/-! ## Source file `CobhamLean/Machine/Witness.lean` (module `CobhamLean.Machine.Witness`). -/

section
/-!
# The witness-function hypothesis, reduced to one `PolyTime` statement and proved

`PNP.Machine.OneWay.SatWitnessMachines` asks for a SAT verifier `(M, c, k)` with two machine
facts: its witness function is polynomial-time, and, for every polynomial-time `g`, the test
`witnessFn M c k (g (true :: x)) = true :: x` is decidable in polynomial time. The second fact
follows from the first with the pairing combinator and the equality test of
`CobhamLean/Machine/Pairing.lean` (`inP_eq`, `polyTime_cons`). So the worst-case
equivalence of `CobhamLean/Machine/OneWay.lean` holds under `PreLangMachines` and the
weaker `SatWitnessPolyTime`.

`SatWitnessPolyTime` is then proved (`satWitnessPolyTime`): for every polynomial-time machine
`M`, `witnessFn M c k` is polynomial-time (`polyTime_witnessFn`). The program decodes the pair
code (`PreLang.pcFst`, `PreLang.pcSnd`, `PreLang.PcOk`), checks the length bound by unary
evaluation of `c (n + 1)^k`, runs `M` on `pairWords x w` (the language `Accepts M` is in `P` by
definition), and chooses the output with `Arith.polyTime_ite`.
-/

namespace PNP.Machine.OneWay

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith PNP.Machine.PreLang

/-- Some verifier `(M, c, k)` of SAT has a polynomial-time witness function. Formerly a named
hypothesis; proved below as `satWitnessPolyTime`. -/
def SatWitnessPolyTime : Prop :=
  ∃ (M : Machine) (c k : Nat), SatVerifier M c k ∧ PolyTime (witnessFn M c k)

/-- `SatWitnessPolyTime` implies `SatWitnessMachines`: the inverter test is an equality of two
polynomial-time maps. -/
theorem satWitnessMachines_of_polyTime (h : SatWitnessPolyTime) : SatWitnessMachines := by
  obtain ⟨M, c, k, hV, hW⟩ := h
  exact ⟨M, c, k, hV, hW, fun g hg =>
    inP_eq (A := fun x => witnessFn M c k (g (true :: x))) (B := fun x => true :: x)
      (polyTime_comp hW (polyTime_comp hg (polyTime_cons true))) (polyTime_cons true)⟩

/-- **Worst-case equivalence in the single-tape model**, conditional on `PreLangMachines` and
`SatWitnessPolyTime`. Neither side is asserted. -/
theorem not_pEqNP_iff_exists_worstCaseOneWay_of_polyTime (hM : PreLangMachines)
    (hW : SatWitnessPolyTime) : ¬ PEqNP ↔ ∃ f, WorstCaseOneWay f :=
  not_pEqNP_iff_exists_worstCaseOneWay hM (satWitnessMachines_of_polyTime hW)

/-! ### The witness function is polynomial-time -/

/-- The test made by the witness function, on the decoded pair code: `s` is a pair code
`pairCode x w`, `|w| ≤ c (|x| + 1)^k`, and `M` accepts `pairWords x w`. -/
def WitnessValid (M : Machine) (c k : Nat) (s : Word) : Prop :=
  PcOk s ∧ ((pcSnd s).length ≤ (List.replicate (powerBound c k (pcFst s).length) true).length ∧
    Accepts M (pairWords (pcFst s) (pcSnd s)))

theorem inP_witnessValid {M : Machine} (hM : PolynomialTimeMachine M) (c k : Nat) :
    InP (WitnessValid M c k) := by
  have hb : PolyTime (fun s => List.replicate (powerBound c k (pcFst s).length) true) :=
    polyTime_congr (fun s => by simp only [powerBound_eq_eval])
      (polyTime_comp (polyTime_unaryPoly (Polynomial.C c * (Polynomial.X + 1) ^ k))
        polyTime_pcFst)
  exact inP_and inP_pcOk (inP_and (inP_length_le polyTime_pcSnd hb)
    (inP_of_polyRed ⟨M, hM, fun _ => Iff.rfl⟩
      ⟨fun s => pairWords (pcFst s) (pcSnd s), polyTime_pair polyTime_pcFst polyTime_pcSnd,
        fun _ => Iff.rfl⟩))

theorem witnessFn_eq_ite (M : Machine) (c k : Nat) (s : Word) :
    witnessFn M c k s = @ite _ (WitnessValid M c k s) (Classical.propDecidable _)
      (true :: pcFst s) (false :: s) := by
  by_cases hs : ∃ x w, s = pairCode x w ∧ w.length ≤ powerBound c k x.length ∧
      Accepts M (pairWords x w)
  · obtain ⟨x, w, rfl, hw, hA⟩ := hs
    obtain ⟨h1, h2, h3⟩ := pc_of_pairCode x w
    have hv : WitnessValid M c k (pairCode x w) := by
      simp only [WitnessValid, h1, h2, List.length_replicate]
      exact ⟨h3, hw, hA⟩
    rw [witnessFn_pairCode hw hA, ite_eq_left hv, h1]
  · have hv : ¬ WitnessValid M c k s := by
      rintro ⟨h1, h2, h3⟩
      rw [List.length_replicate] at h2
      exact hs ⟨_, _, eq_pairCode_of_pcOk h1, h2, h3⟩
    rw [ite_eq_right hv]
    unfold witnessFn
    rw [dite_eq_right hs]

/-- **The witness function of a polynomial-time verifier is polynomial-time.** -/
theorem polyTime_witnessFn {M : Machine} (hM : PolynomialTimeMachine M) (c k : Nat) :
    PolyTime (witnessFn M c k) :=
  polyTime_congr (fun s => (witnessFn_eq_ite M c k s).symm)
    (polyTime_ite (inP_witnessValid hM c k) (polyTime_comp (polyTime_cons true) polyTime_pcFst)
      (polyTime_cons false))

/-- **`SatWitnessPolyTime` holds**, for the verifier of `Complexity.sat_inNP`
(`Complexity.satVerifierMachine`, `c = k = 1`). -/
theorem satWitnessPolyTime : SatWitnessPolyTime := by
  obtain ⟨M, c, k, hM, hSAT⟩ := sat_inNP
  exact ⟨M, c, k, ⟨hM, hSAT⟩, polyTime_witnessFn hM c k⟩

/-- **`SatWitnessMachines` holds.** -/
theorem satWitnessMachines : SatWitnessMachines :=
  satWitnessMachines_of_polyTime satWitnessPolyTime

end PNP.Machine.OneWay
end

/-! ## Source file `CobhamLean/Machine/SSRedSpec.lean` (module `CobhamLean.Machine.SSRedSpec`). -/

section
/-!
# A machine-friendly reduction 3-SAT → range of `xorF`

`PNP.Machine.SSX.ssRed` numbers the variables of a formula through `List.dedup`. For a machine
that is awkward, so this file uses a variant `ssRed₂`: before the digit reduction the formula
`φ` (code `w`) is replaced by

`psi φ V = (toF8 φ).reverse ++ [[(0,+),(0,−)], …, [(V−1,+),(V−1,−)]]`, with `V = |w|`.

The added clauses are tautologies, so `psi φ V` is satisfiable iff `φ` is, and it is still a
3-CNF formula. Every variable of `φ` is below `|w|` (indices are unary), so the variables of
`psi φ V` in `dedup` order are exactly `0, …, V − 1` (`vars_psi`), and every weight is an
explicit base-8 numeral (`ofFn_ssWeights_psi`, `ssTarget_psi`).

Main results: `threeSAT_iff_mem_range₂` (`w ∈ 3-SAT ↔ ssRed₂ w ∈ range xorF`) and the explicit
form of the instance.
-/

namespace PNP.Machine.SSR

open Complexity PNP.Machine PNP.Machine.SSX PNP.Machine.SSX.Xor PNP.Machine.SSX.Reduction
  PNP.Machine.SSX.F8 PNP.Machine.BinAdd Finset

/-! ### The padded formula -/

/-- The tautologies `x_v ∨ ¬ x_v` for `v < V`. -/
def taut (V : ℕ) : F8.CNF := (List.range V).map (fun v => [(v, true), (v, false)])

/-- The padded formula. -/
def psi (φ : SAT.CNF) (V : ℕ) : F8.CNF := (toF8 φ).reverse ++ taut V

theorem satisfiable_psi (φ : SAT.CNF) (V : ℕ) : (psi φ V).Satisfiable ↔ SAT.Satisfiable φ := by
  rw [← satisfiable_toF8]
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨σ, fun C hC => h C (List.mem_append_left _ (List.mem_reverse.2 hC))⟩
  · rintro ⟨σ, h⟩
    refine ⟨σ, fun C hC => ?_⟩
    rcases List.mem_append.1 hC with hC | hC
    · exact h C (List.mem_reverse.1 hC)
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hC
      cases hv : σ v
      · exact ⟨(v, false), by simp, hv⟩
      · exact ⟨(v, true), by simp, hv⟩

theorem three_psi {φ : SAT.CNF} (h : SAT.IsThreeCNF φ) (V : ℕ) :
    ∀ C ∈ psi φ V, C.length ≤ 3 := by
  intro C hC
  rcases List.mem_append.1 hC with hC | hC
  · exact three_toF8 h C (List.mem_reverse.1 hC)
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hC
    simp

/-! ### The reduction -/

/-- **The machine-friendly reduction.** The code `w` of a 3-CNF formula `φ` goes to the encoded
digit-reduction target of `psi φ |w|`; every other word to the unsolvable target `1` with no
weights. -/
noncomputable def ssRed₂ (w : Word) : Word :=
  @dite _ (∃ φ : SAT.CNF, SAT.encode φ = w ∧ SAT.IsThreeCNF φ) (Classical.propDecidable _)
    (fun h => encOut ⟨ssSize (psi h.choose w.length),
      tgt (ssWeights (psi h.choose w.length)) (ssTarget (psi h.choose w.length))⟩)
    (fun _ => encOut ⟨0, tgt (fun _ => 0) 1⟩)

theorem ssRed₂_of_encode {φ : SAT.CNF} (h3 : SAT.IsThreeCNF φ) :
    ssRed₂ (SAT.encode φ) = encOut ⟨ssSize (psi φ (SAT.encode φ).length),
      tgt (ssWeights (psi φ (SAT.encode φ).length)) (ssTarget (psi φ (SAT.encode φ).length))⟩ := by
  have h : ∃ ψ : SAT.CNF, SAT.encode ψ = SAT.encode φ ∧ SAT.IsThreeCNF ψ := ⟨φ, rfl, h3⟩
  unfold ssRed₂
  rw [dite_cond_eq_true (eq_true h)]
  rw [SAT.encode_injective _ _ h.choose_spec.1]

theorem ssRed₂_of_not {w : Word} (h : ¬ ∃ φ : SAT.CNF, SAT.encode φ = w ∧ SAT.IsThreeCNF φ) :
    ssRed₂ w = encOut ⟨0, tgt (fun _ => 0) 1⟩ := by
  unfold ssRed₂
  exact dite_eq_right_of_eq_false (eq_false h) ▸ rfl

/-- **3-SAT reduces to inverting `xorF`**, through `ssRed₂`. -/
theorem threeSAT_iff_mem_range₂ (w : Word) : SAT.ThreeSAT w ↔ ssRed₂ w ∈ Set.range xorF := by
  by_cases h : ∃ φ : SAT.CNF, SAT.encode φ = w ∧ SAT.IsThreeCNF φ
  · obtain ⟨φ, rfl, h3⟩ := h
    rw [ssRed₂_of_encode h3, mem_range_xorF_iff, SAT.ThreeSAT_encode_iff]
    have hs := satisfiable_iff_subsetSum (psi φ (SAT.encode φ).length) (three_psi h3 _)
    rw [satisfiable_psi] at hs
    rw [show (∃ x, sumSel (ssWeights (psi φ (SAT.encode φ).length)) x =
      ssTarget (psi φ (SAT.encode φ).length)) ↔ SAT.Satisfiable φ from hs.symm]
    exact ⟨fun h => h.2, fun hs => ⟨h3, hs⟩⟩
  · rw [ssRed₂_of_not h, mem_range_xorF_iff]
    constructor
    · rintro ⟨φ, he, h3, -⟩
      exact absurd ⟨φ, he, h3⟩ h
    · rintro ⟨x, hx⟩
      simp [sumSel] at hx

/-! ### Variables of the padded formula -/

theorem dedup_pairs : ∀ (a n : ℕ),
    ((List.range' a n).flatMap (fun v => [v, v])).dedup = List.range' a n
  | a, 0 => rfl
  | a, n + 1 => by
    rw [List.range'_succ, List.flatMap_cons]
    have ih := dedup_pairs (a + 1) n
    simp only [List.cons_append, List.nil_append]
    rw [List.dedup_cons_of_mem (List.mem_cons_self), List.dedup_cons_of_notMem, ih]
    simp only [List.mem_flatMap, List.mem_range', List.mem_cons, List.not_mem_nil, or_false,
      not_exists, not_and]
    intro x _ _
    omega

theorem union_eq_of_subset : ∀ (l₁ l₂ : List ℕ), (∀ x ∈ l₁, x ∈ l₂) → l₁ ∪ l₂ = l₂
  | [], l₂, _ => rfl
  | a :: l₁, l₂, h => by
    rw [List.cons_union, union_eq_of_subset l₁ l₂ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    exact List.insert_of_mem (h a List.mem_cons_self)

/-- Every variable of the formula is below `V`. -/
def VarsBelow (φ : SAT.CNF) (V : ℕ) : Prop := ∀ C ∈ φ, ∀ l ∈ C, l.var < V

theorem vars_psi {φ : SAT.CNF} {V : ℕ} (hV : VarsBelow φ V) : vars (psi φ V) = List.range V := by
  unfold vars psi
  rw [List.flatten_append, List.map_append, List.dedup_append]
  have ht : ((taut V).flatten.map Prod.fst) = (List.range' 0 V).flatMap (fun v => [v, v]) := by
    simp [taut, List.range_eq_range', List.flatMap, List.map_flatten]
    rfl
  rw [ht, dedup_pairs, ← List.range_eq_range']
  apply union_eq_of_subset
  intro x hx
  simp only [List.mem_map, List.mem_flatten, List.mem_reverse, toF8] at hx
  obtain ⟨l, ⟨C, ⟨D, hD, rfl⟩, hl⟩, rfl⟩ := hx
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact List.mem_range.2 (hV D hD l' hl')

theorem numVars_psi {φ : SAT.CNF} {V : ℕ} (hV : VarsBelow φ V) : numVars (psi φ V) = V := by
  rw [numVars, vars_psi hV, List.length_range]

theorem length_psi (φ : SAT.CNF) (V : ℕ) : (psi φ V).length = φ.length + V := by
  simp [psi, taut, toF8]

theorem idxOf_range {V v : ℕ} : (List.range V).idxOf v = if v < V then v else V := by
  split
  · rename_i h
    have := (List.nodup_range (n := V)).idxOf_getElem v (by simpa using h)
    simpa using this
  · rename_i h
    rw [List.idxOf_eq_length (by simpa using h), List.length_range]

/-! ### Base-8 numerals as bit strings -/

/-- The three low bits of a digit. -/
def bits3 (d : ℕ) : Word := [d.testBit 0, d.testBit 1, d.testBit 2]

/-- The value of a digit list in base 8 (least significant digit first). -/
def val8 : List ℕ → ℕ
  | [] => 0
  | d :: l => d + 8 * val8 l

theorem val_append (l₁ l₂ : Word) : val (l₁ ++ l₂) = val l₁ + 2 ^ l₁.length * val l₂ := by
  induction l₁ with
  | nil => simp
  | cons b l ih => simp [ih, pow_succ]; ring

theorem val_bits3 {d : ℕ} (hd : d < 8) : val (bits3 d) = d := by
  interval_cases d <;> rfl

theorem val_flatMap_bits3 : ∀ (l : List ℕ), (∀ d ∈ l, d < 8) → val (l.flatMap bits3) = val8 l
  | [], _ => rfl
  | d :: l, h => by
    rw [List.flatMap_cons, val_append, val_bits3 (h d List.mem_cons_self),
      val_flatMap_bits3 l (fun e he => h e (List.mem_cons_of_mem _ he))]
    simp [bits3, val8]

theorem val8_append (l₁ l₂ : List ℕ) : val8 (l₁ ++ l₂) = val8 l₁ + 8 ^ l₁.length * val8 l₂ := by
  induction l₁ with
  | nil => simp [val8]
  | cons d l ih => simp [val8, ih, pow_succ]; ring

theorem sum_range_eq_val8 (f : ℕ → ℕ) : ∀ n : ℕ,
    ∑ k ∈ range n, f k * 8 ^ k = val8 ((List.range n).map f)
  | 0 => by simp [val8]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_eq_val8 f n, List.range_succ, List.map_append,
      val8_append]
    simp [val8]
    ring

/-! ### The weights and the target of the padded formula -/

/-- Occurrences of the literal `(i, s)` in a clause. -/
def matchCount (i : ℕ) (s : Bool) (C : F8.Clause) : ℕ :=
  C.countP (fun l => decide (l.1 = i ∧ l.2 = s))

/-- The indicator digits of position `i` among `V` positions. -/
def unitDigits (V i : ℕ) : List ℕ := (List.range V).map (fun k => if k = i then 1 else 0)

/-- The base-8 digits of the variable weight `(i, s)`. -/
def digitsV (F : F8.CNF) (V i : ℕ) (s : Bool) : List ℕ :=
  unitDigits V i ++ F.map (matchCount i s) ++ unitDigits V i

/-- The base-8 digits of the target. -/
def digitsT (V m : ℕ) : List ℕ := List.replicate V 1 ++ List.replicate (m + V) 3

theorem map_range_getD (F : F8.CNF) (g : F8.Clause → ℕ) :
    (List.range F.length).map (fun j => g (F.getD j [])) = F.map g := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp at h1
  simp [List.getElem?_eq_getElem h1]

theorem ofFn_eq_map_range' {α : Type} : ∀ (n : ℕ) (G : ℕ → α),
    List.ofFn (fun i : Fin n => G i.val) = (List.range n).map G := by
  intro n G
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp

theorem pairs_map_range {α : Type} (g : ℕ → α) : ∀ n : ℕ,
    (List.range (n * 2)).map g = (List.range n).flatMap (fun i => [g (2 * i), g (2 * i + 1)])
  | 0 => rfl
  | n + 1 => by
    rw [show (n + 1) * 2 = n * 2 + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.range_succ, List.map_append, List.map_append, pairs_map_range g n, List.flatMap_append]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, List.cons_append, List.nil_append]
    congr 3 <;> ring

theorem idxEquiv_castAdd (φ : F8.CNF) (x : Fin (numVars φ * 2)) :
    idxEquiv φ (Fin.castAdd (φ.length * 2) x) = .inl (x.divNat, finTwoEquiv x.modNat) := by
  show (Equiv.sumCongr _ _) (finSumFinEquiv.symm (Fin.castAdd _ x)) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem idxEquiv_natAdd (φ : F8.CNF) (y : Fin (φ.length * 2)) :
    idxEquiv φ (Fin.natAdd (numVars φ * 2) y) = .inr (y.divNat, finTwoEquiv y.modNat) := by
  show (Equiv.sumCongr _ _) (finSumFinEquiv.symm (Fin.natAdd _ y)) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

section Explicit

variable {φ : SAT.CNF} {V : ℕ} (hV : VarsBelow φ V)
include hV

theorem litMatch_psi (e : Fin (numVars (psi φ V)) × Bool) (l : F8.Literal) :
    litMatch (psi φ V) e l = decide (l.1 = e.1.val ∧ l.2 = e.2) := by
  unfold litMatch
  have he : e.1.val < V := lt_of_lt_of_eq e.1.isLt (numVars_psi hV)
  rw [vars_psi hV, idxOf_range]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    split at h1
    · exact h1
    · omega
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [if_pos (h1 ▸ he)]
    exact h1

theorem getD_psi_left (j : ℕ) (hj : j < φ.length) :
    (psi φ V).getD j [] = ((toF8 φ).reverse).getD j [] := by
  unfold psi
  rw [List.getD_eq_getElem _ _ (by simp [toF8]; omega),
    List.getD_eq_getElem _ _ (by simp [toF8]; omega), List.getElem_append_left]

theorem getD_psi_right (v : ℕ) (hv : v < V) :
    (psi φ V).getD (φ.length + v) [] = [(v, true), (v, false)] := by
  unfold psi
  rw [List.getD_eq_getElem _ _ (by simp [toF8, taut]; omega), List.getElem_append_right
    (by simp [toF8])]
  simp [taut, toF8]

theorem weight_inl_psi (e : Fin (numVars (psi φ V)) × Bool) :
    weight (psi φ V) (.inl e) = val8 (digitsV (toF8 φ).reverse V e.1.val e.2) := by
  have he : e.1.val < V := lt_of_lt_of_eq e.1.isLt (numVars_psi hV)
  have hn := numVars_psi hV
  have hnd : numDigits (psi φ V) = V + (φ.length + V) := by
    rw [numDigits, numVars_psi hV, length_psi]
  unfold weight
  rw [show base = 8 from rfl, hnd, sum_range_eq_val8, List.range_add, List.range_add]
  congr 1
  simp only [List.map_append, List.map_map, digitsV, unitDigits, List.append_assoc]
  congr 1
  · apply List.map_congr_left
    intro k hk
    have hk := List.mem_range.1 hk
    simp only [Function.comp, digit]
    by_cases h : k = e.1.val
    · simp [h]
    · rw [if_neg h, if_neg h, if_neg (by rw [hn]; omega)]
  · congr 1
    · rw [← map_range_getD (toF8 φ).reverse (matchCount e.1.val e.2)]
      rw [show (toF8 φ).reverse.length = φ.length by simp [toF8]]
      apply List.map_congr_left
      intro j hj
      have hj := List.mem_range.1 hj
      simp only [Function.comp, digit]
      have hs : V + j - numVars (psi φ V) = j := by rw [hn]; omega
      rw [if_neg (by omega), if_pos (by rw [hn]; omega), hs, getD_psi_left hV j hj, matchCount]
      congr 1
      funext l
      exact litMatch_psi hV e l
    · apply List.map_congr_left
      intro v hv
      have hv := List.mem_range.1 hv
      simp only [Function.comp, digit]
      have hs : V + (φ.length + v) - numVars (psi φ V) = φ.length + v := by rw [hn]; omega
      rw [if_neg (by omega), if_pos (by rw [hn]; omega), hs, getD_psi_right hV v hv]
      simp only [List.countP_cons, List.countP_nil, litMatch_psi hV e]
      cases e.2 <;> by_cases hve : v = e.1.val <;> simp [hve]

theorem weight_inr_psi (e : Fin (psi φ V).length × Bool) :
    weight (psi φ V) (.inr e) = 8 ^ (V + e.1.val) := by
  have hn := numVars_psi hV
  have : numVars (psi φ V) + e.1.val < numDigits (psi φ V) := by
    have := e.1.isLt
    rw [numDigits]; omega
  unfold weight digit
  rw [show base = 8 from rfl]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' _ _ (fun k => 8 ^ k), if_pos (Finset.mem_range.2 this), hn]

theorem target_psi : target (psi φ V) = val8 (digitsT V φ.length) := by
  unfold target targetDigit
  rw [show base = 8 from rfl, numDigits, numVars_psi hV, length_psi, sum_range_eq_val8,
    List.range_add]
  congr 1
  simp only [List.map_append, List.map_map, digitsT]
  congr 1
  · rw [List.eq_replicate_iff]
    refine ⟨by simp, ?_⟩
    intro b hb
    simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨k, hk, rfl⟩ := hb
    simp [hk]
  · rw [List.eq_replicate_iff]
    refine ⟨by simp, ?_⟩
    intro b hb
    simp only [List.mem_map, List.mem_range, Function.comp] at hb
    obtain ⟨k, hk, rfl⟩ := hb
    simp

/-- **The weights of the padded formula**, in index order. -/
theorem ofFn_ssWeights_psi :
    List.ofFn (ssWeights (psi φ V)) =
      (List.range V).flatMap (fun i => [val8 (digitsV (toF8 φ).reverse V i false),
        val8 (digitsV (toF8 φ).reverse V i true)]) ++
      (List.range (φ.length + V)).flatMap (fun j => [8 ^ (V + j), 8 ^ (V + j)]) := by
  have hn := numVars_psi hV
  unfold ssWeights ssSize
  rw [List.ofFn_add]
  congr 1
  · have key : ∀ x : Fin (numVars (psi φ V) * 2),
        weight (psi φ V) (idxEquiv (psi φ V) (Fin.castLE (Nat.le_add_right _ _) x)) =
          val8 (digitsV (toF8 φ).reverse V (x.val / 2) (x.val % 2 == 1)) := by
      intro x
      change weight _ (idxEquiv _ (Fin.castAdd _ x)) = _
      rw [idxEquiv_castAdd, weight_inl_psi hV]
      congr 2
      all_goals (try simp only [finTwoEquiv, Equiv.coe_fn_mk, Fin.modNat])
      all_goals (rcases Nat.mod_two_eq_zero_or_one x.val with h | h <;> simp [h, Fin.ext_iff])
    refine (congrArg List.ofFn (funext key)).trans ?_
    rw [ofFn_eq_map_range' (numVars (psi φ V) * 2)
      (fun x => val8 (digitsV (toF8 φ).reverse V (x / 2) (x % 2 == 1))), hn, pairs_map_range]
    congr 1
    funext i
    have h1 : 2 * i / 2 = i := by omega
    have h2 : (2 * i + 1) / 2 = i := by omega
    have h3 : 2 * i % 2 = 0 := by omega
    have h4 : (2 * i + 1) % 2 = 1 := by omega
    simp [h1, h2, h3, h4]
  · have key : ∀ y : Fin ((psi φ V).length * 2),
        weight (psi φ V) (idxEquiv (psi φ V) (Fin.natAdd _ y)) = 8 ^ (V + y.val / 2) := by
      intro y
      rw [idxEquiv_natAdd, weight_inr_psi hV]
      rfl
    refine (congrArg List.ofFn (funext key)).trans ?_
    rw [ofFn_eq_map_range' ((psi φ V).length * 2) (fun y => 8 ^ (V + y / 2)), length_psi,
      pairs_map_range]
    congr 1
    funext j
    have h1 : 2 * j / 2 = j := by omega
    have h2 : (2 * j + 1) / 2 = j := by omega
    simp [h1, h2]

theorem ssTarget_psi : ssTarget (psi φ V) = val8 (digitsT V φ.length) := target_psi hV

end Explicit

end PNP.Machine.SSR
end

/-! ## Source file `CobhamLean/Machine/SSRedParse.lean` (module `CobhamLean.Machine.SSRedParse`). Declarations `PNP.Machine.SSR.rdN`, `PNP.Machine.SSR.rdN_writeNat`, `PNP.Machine.SSR.rdLit`, `PNP.Machine.SSR.rdLit_encode`, `PNP.Machine.SSR.rdLits`, `PNP.Machine.SSR.rdLits_encode`, `PNP.Machine.SSR.length_rdLits`, `PNP.Machine.SSR.rdClause`, `PNP.Machine.SSR.rdClause_encode`, `PNP.Machine.SSR.rdClauses`, `PNP.Machine.SSR.rdClauses_encode`, `PNP.Machine.SSR.three_rdClauses`, `PNP.Machine.SSR.length_rdClauses`, `PNP.Machine.SSR.parse`, `PNP.Machine.SSR.parse_encode`, `PNP.Machine.SSR.three_parse`, `PNP.Machine.SSR.length_parse`, `PNP.Machine.SSR.valid_iff`, `PNP.Machine.SSR.length_writeNat` of this file are in `CobhamLean.Core`. -/

section
/-!
# A total parser for codes of 3-CNF formulas

`parse w` reads a word as the code of a formula with at most three literals per clause; it is
total (missing bits read as `0`, longer clauses are cut to three literals). It inverts
`SAT.encode` on 3-CNF formulas (`parse_encode`) and always returns a 3-CNF formula, so
`w` is the code of a 3-CNF formula iff `SAT.encode (parse w) = w` (`valid_iff`).
Also: every variable of `φ` is below `|SAT.encode φ|` (`varsBelow_encode`).
-/

namespace PNP.Machine.SSR

open Complexity PNP.Machine PNP.Machine.SSX

/-! `PNP.Machine.SSR.rdN`, `PNP.Machine.SSR.rdN_writeNat`, `PNP.Machine.SSR.rdLit`, `PNP.Machine.SSR.rdLit_encode`, `PNP.Machine.SSR.rdLits`, `PNP.Machine.SSR.rdLits_encode`, `PNP.Machine.SSR.length_rdLits`, `PNP.Machine.SSR.rdClause`, `PNP.Machine.SSR.rdClause_encode`, `PNP.Machine.SSR.rdClauses`, `PNP.Machine.SSR.rdClauses_encode`, `PNP.Machine.SSR.three_rdClauses`, `PNP.Machine.SSR.length_rdClauses`, `PNP.Machine.SSR.parse`, `PNP.Machine.SSR.parse_encode`, `PNP.Machine.SSR.three_parse`, `PNP.Machine.SSR.length_parse`, `PNP.Machine.SSR.valid_iff`, `PNP.Machine.SSR.length_writeNat`: in `CobhamLean.Core` (core extract of this file). -/

/-! ### Variables are below the code length -/

theorem infix_writeValues {α : Type} (enc : α → Word) {x : α} :
    ∀ {xs : List α}, x ∈ xs → enc x <:+: SAT.writeValues enc xs
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨[], SAT.writeValues enc ys, by simp [SAT.writeValues]⟩
    · obtain ⟨s, t, hst⟩ := infix_writeValues enc h
      exact ⟨enc y ++ s, t, by simp [SAT.writeValues, ← hst]⟩

theorem varsBelow_encode (φ : SAT.CNF) : VarsBelow φ (SAT.encode φ).length := by
  intro C hC l hl
  have h1 := (infix_writeValues SAT.encodeLiteral hl).length_le
  have h2 := (infix_writeValues SAT.encodeClause hC).length_le
  have h3 : (SAT.encodeLiteral l).length = l.var + 2 := by
    simp [SAT.encodeLiteral, length_writeNat]
  have h4 : (SAT.writeValues SAT.encodeLiteral C).length ≤ (SAT.encodeClause C).length := by
    simp [SAT.encodeClause, SAT.writeList]
  have h5 : (SAT.writeValues SAT.encodeClause φ).length ≤ (SAT.encode φ).length := by
    simp [SAT.encode, SAT.writeList]
  omega

end PNP.Machine.SSR
end

/-! ## Source file `CobhamLean/Machine/SSRedBits.lean` (module `CobhamLean.Machine.SSRedBits`). Declarations `PNP.Machine.SSR.ones` of this file are in `CobhamLean.Core`. -/

section
/-!
# The reduction `ssRed₂` at the bit level

`outBits φ V` writes the instance of `psi φ V` bit by bit: every weight is a block of
three-bit digits, trimmed by `bin ∘ val`. On the code `w` of a 3-CNF formula,
`ssRed₂ w = outBits (parse w) |w|` (`ssRed₂_eq_outBits`), and
`ssRed₂ = cite (SAT.encode (parse w) = w) (outBits (parse w) |w|) junk` everywhere
(`ssRed₂_eq_cite`).
-/

namespace PNP.Machine.SSR

open Complexity PNP.Machine PNP.Machine.SSX PNP.Machine.SSX.Xor PNP.Machine.SSX.Reduction
  PNP.Machine.SSX.F8 PNP.Machine.BinAdd PNP.Machine.Arith PNP.Machine.XorF

/-! `PNP.Machine.SSR.ones`: in `CobhamLean.Core` (core extract of this file). -/

/-- `k` copies of the block `c`. -/
def blk (k : ℕ) (c : Word) : Word := (ones k).flatMap (code [] c)

theorem blk_zero (c : Word) : blk 0 c = [] := rfl

theorem blk_succ (k : ℕ) (c : Word) : blk (k + 1) c = c ++ blk k c := by
  simp [blk, ones, List.replicate_succ, code]

theorem blk_eq (k : ℕ) (c : Word) : blk k c = (List.replicate k c).flatten := by
  induction k with
  | zero => rfl
  | succ k ih => rw [blk_succ, ih, List.replicate_succ, List.flatten_cons]

theorem blk_add (a b : ℕ) (c : Word) : blk (a + b) c = blk a c ++ blk b c := by
  rw [blk_eq, blk_eq, blk_eq, List.replicate_add, List.flatten_append]

theorem length_blk (k : ℕ) (c : Word) : (blk k c).length = k * c.length := by
  induction k with
  | zero => simp [blk_zero]
  | succ k ih => rw [blk_succ, List.length_append, ih]; ring

theorem val_blk_zero (k : ℕ) : val (blk k [false, false, false]) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [blk_succ]; simp [ih]

/-- Occurrences of the literal `(i, s)` in a clause. -/
def litCount (i : ℕ) (s : Bool) (C : SAT.Clause) : ℕ :=
  C.countP (fun l => decide (l.var = i ∧ l.positive = s))

/-- The bits of the indicator digits of position `i` among `V`. -/
def unitBits (V i : ℕ) : Word :=
  blk i [false, false, false] ++ [true, false, false] ++ blk (V - 1 - i) [false, false, false]

/-- The bits of the clause digits of the variable weight `(i, s)`. -/
def midBits (φ : SAT.CNF) (i : ℕ) (s : Bool) : Word :=
  φ.reverse.flatMap (fun C => bits3 (litCount i s C))

/-- One entry of an `encVec` list. -/
def item (x : Word) : Word := pairWords x []

/-- The entry of the variable weight `(i, s)`. -/
def varItem (φ : SAT.CNF) (V i : ℕ) (s : Bool) : Word :=
  item (bin (val (unitBits V i ++ midBits φ i s ++ unitBits V i)))

/-- The entry of a slack weight `8 ^ (V + j)`. -/
def slackItem (V j : ℕ) : Word := item (blk (V + j) [false, false, false] ++ [true])

/-- All weight entries. -/
def wBits (φ : SAT.CNF) (V : ℕ) : Word :=
  (List.range V).flatMap (fun i => varItem φ V i false ++ varItem φ V i true) ++
    (List.range (φ.length + V)).flatMap (fun j => slackItem V j ++ slackItem V j)

/-- The target. -/
def tBits (V m : ℕ) : Word := bin (val (blk V [true, false, false] ++ blk (m + V) [true, true, false]))

/-- **The instance of `psi φ V`, bit by bit.** -/
def outBits (φ : SAT.CNF) (V : ℕ) : Word :=
  true :: pairWords (wBits φ V)
    (pairWords (List.replicate (V * 2 + (φ.length + V) * 2) false)
      (pairWords (List.replicate (V * 2 + (φ.length + V) * 2) false) (tBits V φ.length)))

/-! ### From numbers to bits -/

theorem encVec_eq (l : List ℕ) : encVec l = l.flatMap (fun v => item (bin v)) := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [encVec, ih, item, pairWords]

theorem encVec_replicate_zero (n : ℕ) : encVec (List.replicate n 0) = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, encVec, ih, bin_zero, pairWords]

theorem bin_eight_pow (k : ℕ) : bin (8 ^ k) = blk k [false, false, false] ++ [true] := by
  rw [← trim_append_true, ← bin_val, val_append, val_blk_zero, length_blk]
  simp only [List.length_cons, List.length_nil, val_cons, val_nil, Bool.toNat_true, zero_add,
    mul_zero, add_zero, mul_one]
  rw [mul_comm k 3, pow_mul]
  norm_num

theorem flatMap_bits3_replicate (k d : ℕ) :
    (List.replicate k d).flatMap bits3 = blk k (bits3 d) := by
  rw [List.flatMap_replicate, blk_eq]

theorem unitDigits_eq {V i : ℕ} (h : i < V) :
    unitDigits V i = List.replicate i 0 ++ 1 :: List.replicate (V - 1 - i) 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, V = i + 1 + d := ⟨V - 1 - i, by omega⟩
  rw [show i + 1 + d - 1 - i = d by omega]
  unfold unitDigits
  rw [List.range_add, List.range_succ, List.map_append, List.map_append]
  simp only [List.map_cons, List.map_nil, if_true, List.append_assoc, List.cons_append,
    List.nil_append, List.map_map]
  congr 1
  · rw [List.eq_replicate_iff]
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
    simp [Nat.ne_of_lt (List.mem_range.1 hk)]
  · congr 1
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hb
    show (if i + 1 + k = i then 1 else 0) = 0
    rw [if_neg (by omega)]

theorem flatMap_unitDigits {V i : ℕ} (h : i < V) :
    (unitDigits V i).flatMap bits3 = unitBits V i := by
  rw [unitDigits_eq h, List.flatMap_append, List.flatMap_cons, flatMap_bits3_replicate,
    flatMap_bits3_replicate]
  simp only [unitBits, List.append_assoc]
  rfl

theorem flatMap_matchCount (φ : SAT.CNF) (i : ℕ) (s : Bool) :
    ((toF8 φ).reverse.map (matchCount i s)).flatMap bits3 = midBits φ i s := by
  unfold midBits toF8
  rw [← List.map_reverse, List.map_map, List.flatMap_map]
  congr 1
  funext C
  simp [matchCount, litCount, Function.comp]
  rfl

theorem digitsV_lt {φ : SAT.CNF} (h3 : SAT.IsThreeCNF φ) (V i : ℕ) (s : Bool) :
    ∀ d ∈ digitsV (toF8 φ).reverse V i s, d < 8 := by
  intro d hd
  simp only [digitsV, List.mem_append, unitDigits, List.mem_map] at hd
  rcases hd with (⟨k, -, rfl⟩ | ⟨C, hC, rfl⟩) | ⟨k, -, rfl⟩
  · split <;> omega
  · have := three_toF8 h3 C (List.mem_reverse.1 hC)
    have := List.countP_le_length (p := fun l : F8.Literal => decide (l.1 = i ∧ l.2 = s)) (l := C)
    unfold matchCount; omega
  · split <;> omega

theorem bin_val8_digitsV {φ : SAT.CNF} (h3 : SAT.IsThreeCNF φ) {V i : ℕ} (hi : i < V)
    (s : Bool) :
    bin (val8 (digitsV (toF8 φ).reverse V i s)) =
      bin (val (unitBits V i ++ midBits φ i s ++ unitBits V i)) := by
  rw [← val_flatMap_bits3 _ (digitsV_lt h3 V i s)]
  congr 2
  unfold digitsV
  rw [List.flatMap_append, List.flatMap_append, flatMap_unitDigits hi, flatMap_matchCount]

theorem bin_target (V m : ℕ) : bin (val8 (digitsT V m)) = tBits V m := by
  rw [← val_flatMap_bits3]
  · unfold digitsT tBits
    rw [List.flatMap_append, flatMap_bits3_replicate, flatMap_bits3_replicate]
    rfl
  · intro d hd
    simp only [digitsT, List.mem_append, List.mem_replicate] at hd
    omega

/-! ### The bit-level form of `ssRed₂` -/

theorem encOut_tgt (n : ℕ) (a : Fin n → ℕ) (t : ℕ) :
    encOut ⟨n, tgt a t⟩ = true :: pairWords (encWeights a)
      (pairWords (encWeights (0 : Fin n → ℕ)) (pairWords (List.ofFn fun _ : Fin n => false)
        (bin t))) := rfl

theorem encWeights_zero (n : ℕ) : encWeights (0 : Fin n → ℕ) = List.replicate n false := by
  unfold encWeights
  rw [show (List.ofFn (0 : Fin n → ℕ)) = List.replicate n 0 from List.ofFn_const n 0,
    encVec_replicate_zero]

theorem encWeights_psi {φ : SAT.CNF} (h3 : SAT.IsThreeCNF φ) {V : ℕ} (hV : VarsBelow φ V) :
    encWeights (ssWeights (psi φ V)) = wBits φ V := by
  unfold encWeights
  rw [encVec_eq, ofFn_ssWeights_psi hV, List.flatMap_append, List.flatMap_assoc,
    List.flatMap_assoc]
  unfold wBits
  congr 1
  · apply List.flatMap_congr
    intro i hi
    have hi := List.mem_range.1 hi
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, varItem]
    rw [bin_val8_digitsV h3 hi, bin_val8_digitsV h3 hi]
  · apply List.flatMap_congr
    intro j _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, slackItem, bin_eight_pow]

theorem ssRed₂_eq_outBits {φ : SAT.CNF} (h3 : SAT.IsThreeCNF φ) :
    ssRed₂ (SAT.encode φ) = outBits φ (SAT.encode φ).length := by
  have hV := varsBelow_encode φ
  have hsz : ssSize (psi φ (SAT.encode φ).length) =
      (SAT.encode φ).length * 2 + (φ.length + (SAT.encode φ).length) * 2 := by
    rw [ssSize, numVars_psi hV, length_psi]
  rw [ssRed₂_of_encode h3, encOut_tgt, encWeights_psi h3 hV, encWeights_zero, List.ofFn_const,
    hsz, ssTarget_psi hV, bin_target]
  rfl

/-- The output on words that are not codes of 3-CNF formulas. -/
def junk : Word := encOut ⟨0, tgt (fun _ => 0) 1⟩

theorem ssRed₂_eq_cite (w : Word) :
    ssRed₂ w = cite (SAT.encode (parse w) = w) (outBits (parse w) w.length) junk := by
  by_cases h : SAT.encode (parse w) = w
  · rw [cite_pos h]
    obtain ⟨φ, rfl, h3⟩ := (valid_iff w).2 h
    rw [ssRed₂_eq_outBits h3, parse_encode h3]
  · rw [cite_neg h, ssRed₂_of_not (fun h' => h ((valid_iff w).1 h'))]
    rfl

end PNP.Machine.SSR
end

/-! ## Source file `CobhamLean/Machine/SSRedMachine.lean` (module `CobhamLean.Machine.SSRedMachine`). Declarations `PNP.Machine.SSR.rdN_fst_le`, `PNP.Machine.SSR.rdN_snd_le`, `PNP.Machine.SSR.rdLit_snd_le`, `PNP.Machine.SSR.rdLit_var_le`, `PNP.Machine.SSR.rdLits_snd_le`, `PNP.Machine.SSR.rdLits_var_le`, `PNP.Machine.SSR.rdClause_snd_le`, `PNP.Machine.SSR.rdClause_fst_length`, `PNP.Machine.SSR.rdClause_var_le`, `PNP.Machine.SSR.length_writeValues_le`, `PNP.Machine.SSR.length_encodeClause_rdClause`, `PNP.Machine.SSR.writeNat_eq`, `PNP.Machine.SSR.nOnes`, `PNP.Machine.SSR.polyTime_nOnes`, `PNP.Machine.SSR.polyTime_nRest`, `PNP.Machine.SSR.litSign`, `PNP.Machine.SSR.polyTime_litSign`, `PNP.Machine.SSR.litVar`, `PNP.Machine.SSR.polyTime_litVar`, `PNP.Machine.SSR.polyTime_litRest`, `PNP.Machine.SSR.encodeLiteral_rdLit`, `PNP.Machine.SSR.litE`, `PNP.Machine.SSR.polyTime_litE`, `PNP.Machine.SSR.iterate_litE`, `PNP.Machine.SSR.clauseE`, `PNP.Machine.SSR.clauseE_eq`, `PNP.Machine.SSR.polyTime_clauseE`, `PNP.Machine.SSR.canonStep`, `PNP.Machine.SSR.iterate_canonStep`, `PNP.Machine.SSR.polyTime_canonLoop`, `PNP.Machine.SSR.polyTime_canon`, `PNP.Machine.SSR.inP_valid`, `PNP.Machine.SSR.ones_inj` of this file are in `CobhamLean.Core`. -/

section
/-!
# Machines for the parser

* `polyTime_canon`: `w ↦ SAT.encode (parse w)` is polynomial-time, so the syntax check
  "`w` codes a 3-CNF formula" is in P (`inP_valid`);
* `polyTime_midW`: the clause digits `midBits (parse w) i s` of a variable weight.
-/

namespace PNP.Machine.SSR

open Complexity PNP.Machine PNP.Machine.SSX PNP.Machine.BinAdd PNP.Machine.Arith
  PNP.Machine.XorF PNP.Machine.Loops PNP.Machine.Pairing

/-! `PNP.Machine.SSR.rdN_fst_le`, `PNP.Machine.SSR.rdN_snd_le`, `PNP.Machine.SSR.rdLit_snd_le`, `PNP.Machine.SSR.rdLit_var_le`, `PNP.Machine.SSR.rdLits_snd_le`, `PNP.Machine.SSR.rdLits_var_le`, `PNP.Machine.SSR.rdClause_snd_le`, `PNP.Machine.SSR.rdClause_fst_length`, `PNP.Machine.SSR.rdClause_var_le`, `PNP.Machine.SSR.length_writeValues_le`, `PNP.Machine.SSR.length_encodeClause_rdClause`, `PNP.Machine.SSR.writeNat_eq`, `PNP.Machine.SSR.nOnes`, `PNP.Machine.SSR.polyTime_nOnes`, `PNP.Machine.SSR.polyTime_nRest`, `PNP.Machine.SSR.litSign`, `PNP.Machine.SSR.polyTime_litSign`, `PNP.Machine.SSR.litVar`, `PNP.Machine.SSR.polyTime_litVar`, `PNP.Machine.SSR.polyTime_litRest`, `PNP.Machine.SSR.encodeLiteral_rdLit`, `PNP.Machine.SSR.litE`, `PNP.Machine.SSR.polyTime_litE`, `PNP.Machine.SSR.iterate_litE`, `PNP.Machine.SSR.clauseE`, `PNP.Machine.SSR.clauseE_eq`, `PNP.Machine.SSR.polyTime_clauseE`, `PNP.Machine.SSR.canonStep`, `PNP.Machine.SSR.iterate_canonStep`, `PNP.Machine.SSR.polyTime_canonLoop`, `PNP.Machine.SSR.polyTime_canon`, `PNP.Machine.SSR.inP_valid`, `PNP.Machine.SSR.ones_inj`: in `CobhamLean.Core` (core extract of this file). -/

/-! ### Counting the occurrences of a literal -/

/-- Occurrences in `C` of the literal coded by the parameter `p = (1^i, [s])`. -/
def litCountP (p : Word) (C : SAT.Clause) : ℕ :=
  C.countP (fun l => decide (ones l.var = pairFst p ∧ [l.positive] = pairSnd p))

theorem litCountP_eq (i : ℕ) (s : Bool) (C : SAT.Clause) :
    litCountP (pairWords (ones i) [s]) C = litCount i s C := by
  unfold litCountP litCount
  congr 1
  funext l
  simp only [pairFst_pairWords, pairSnd_pairWords, ones_inj, List.cons.injEq, and_true]

/-- The match test of `litC`. -/
def LitMatch (t : Word) : Prop :=
  litVar (pairSnd (pairSnd t)) = pairFst (pairFst t) ∧
    litSign (pairSnd (pairSnd t)) = pairSnd (pairFst t)

/-- Read one literal, count it if it matches: state `(p, (count, rest))`. -/
noncomputable def litC (t : Word) : Word :=
  pairWords (pairFst t) (pairWords (cite (LitMatch t) (true :: pairFst (pairSnd t))
    (pairFst (pairSnd t))) (rdLit (pairSnd (pairSnd t))).2)

theorem inP_litMatch : InP LitMatch :=
  inP_and (inP_eq (polyTime_comp polyTime_litVar (polyTime_comp polyTime_pairSnd polyTime_pairSnd))
      (polyTime_comp polyTime_pairFst polyTime_pairFst))
    (inP_eq (polyTime_comp polyTime_litSign (polyTime_comp polyTime_pairSnd polyTime_pairSnd))
      (polyTime_comp polyTime_pairSnd polyTime_pairFst))

theorem polyTime_litC : PolyTime litC :=
  polyTime_pair polyTime_pairFst (polyTime_pair
    (polyTime_cite inP_litMatch (polyTime_comp (polyTime_cons true)
      (polyTime_comp polyTime_pairFst polyTime_pairSnd))
      (polyTime_comp polyTime_pairFst polyTime_pairSnd))
    (polyTime_comp (g := fun r => (rdLit r).2) (f := fun t => pairSnd (pairSnd t))
      polyTime_litRest (polyTime_comp polyTime_pairSnd polyTime_pairSnd)))

theorem iterate_litC : ∀ (k : ℕ) (p c r : Word),
    iterate litC k (pairWords p (pairWords c r)) =
      pairWords p (pairWords (ones (litCountP p (rdLits k r).1) ++ c) (rdLits k r).2)
  | 0, p, c, r => by simp [rdLits, litCountP, ones]
  | k + 1, p, c, r => by
    simp only [iterate]
    by_cases h : LitMatch (pairWords p (pairWords c r))
    · have h' : ones (rdLit r).1.var = pairFst p ∧ [(rdLit r).1.positive] = pairSnd p := by
        simpa [LitMatch, litVar, litSign, rdLit] using h
      rw [show litC (pairWords p (pairWords c r)) = pairWords p (pairWords (true :: c)
        (rdLit r).2) by simp [litC, cite_pos h], iterate_litC k]
      simp only [rdLits, litCountP, List.countP_cons, h', and_self, decide_true, if_true]
      simp [ones, List.replicate_succ']
    · have h' : ¬ (ones (rdLit r).1.var = pairFst p ∧ [(rdLit r).1.positive] = pairSnd p) := by
        simpa [LitMatch, litVar, litSign, rdLit] using h
      rw [show litC (pairWords p (pairWords c r)) = pairWords p (pairWords c
        (rdLit r).2) by simp [litC, cite_neg h], iterate_litC k]
      simp only [rdLits, litCountP, List.countP_cons, h', decide_false]
      simp

/-- Read one clause, counting the matching literals: `(p, (1^count, rest))`. -/
noncomputable def clauseC (t : Word) : Word :=
  iterate litC (min (nOnes (pairSnd t)).length 3)
    (pairWords (pairFst t) (pairWords [] (rdN (pairSnd t)).2))

theorem clauseC_eq (t : Word) :
    clauseC t = pairWords (pairFst t) (pairWords (ones (litCountP (pairFst t)
      (rdClause (pairSnd t)).1)) (rdClause (pairSnd t)).2) := by
  unfold clauseC
  rw [iterate_litC]
  simp [nOnes, ones, rdClause]

theorem polyTime_clauseC : PolyTime clauseC :=
  polyTime_iterateMin polyTime_litC (polyTime_comp polyTime_nOnes polyTime_pairSnd)
    (polyTime_pair polyTime_pairFst (polyTime_pair (polyTime_const [])
      (polyTime_comp (g := fun r => (rdN r).2) (f := pairSnd) polyTime_nRest polyTime_pairSnd))) 3

/-- A unary count up to three, as three bits. -/
noncomputable def u3 (c : Word) : Word :=
  cite (c.length ≤ (ones 0).length) [false, false, false]
    (cite (c.length ≤ (ones 1).length) [true, false, false]
      (cite (c.length ≤ (ones 2).length) [false, true, false] [true, true, false]))

theorem polyTime_u3 : PolyTime u3 :=
  polyTime_cite (inP_length_le polyTime_id (polyTime_const _)) (polyTime_const _)
    (polyTime_cite (inP_length_le polyTime_id (polyTime_const _)) (polyTime_const _)
      (polyTime_cite (inP_length_le polyTime_id (polyTime_const _)) (polyTime_const _)
        (polyTime_const _)))

theorem length_u3 (c : Word) : (u3 c).length = 3 := by
  unfold u3 cite
  split_ifs <;> rfl

theorem u3_eq {c : Word} (h : c.length ≤ 3) : u3 c = bits3 c.length := by
  unfold u3
  have : c.length = 0 ∨ c.length = 1 ∨ c.length = 2 ∨ c.length = 3 := by omega
  rcases this with h0 | h0 | h0 | h0
  · rw [cite_pos (by simp [ones, h0]), h0]; rfl
  · rw [cite_neg (by simp [ones, h0]), cite_pos (by simp [ones, h0]), h0]; rfl
  · rw [cite_neg (by simp [ones, h0]), cite_neg (by simp [ones, h0]),
      cite_pos (by simp [ones, h0]), h0]; rfl
  · rw [cite_neg (by simp [ones, h0]), cite_neg (by simp [ones, h0]),
      cite_neg (by simp [ones, h0]), h0]; rfl

/-- The clause loop of the counting. -/
noncomputable def countStep : Word → Word :=
  accStep (guard0 (fun a => pairWords (pairFst a) (pairSnd (pairSnd (clauseC a)))))
    (fun s => u3 (pairFst (pairSnd (clauseC (pairFst s)))) ++ pairSnd s)

theorem iterate_countStep : ∀ (k : ℕ) (p r acc : Word),
    iterate countStep k (pairWords (pairWords p r) acc) =
      pairWords (pairWords p (rdClauses k r).2)
        ((rdClauses k r).1.reverse.flatMap (fun C => bits3 (litCountP p C)) ++ acc)
  | 0, p, r, acc => by simp [rdClauses]
  | k + 1, p, r, acc => by
    simp only [iterate]
    have hle : (ones (litCountP p (rdClause r).1)).length ≤ 3 := by
      have := rdClause_fst_length r
      have := List.countP_le_length (l := (rdClause r).1)
        (p := fun l => decide (ones l.var = pairFst p ∧ [l.positive] = pairSnd p))
      unfold litCountP at *
      unfold ones at *
      rw [List.length_replicate]
      omega
    rw [show countStep (pairWords (pairWords p r) acc) = pairWords (pairWords p (rdClause r).2)
        (bits3 (litCountP p (rdClause r).1) ++ acc) by
      simp only [countStep, accStep, guard0_pairWords, clauseC_eq, pairFst_pairWords,
        pairSnd_pairWords, u3_eq hle]
      simp [ones], iterate_countStep k]
    simp [rdClauses, List.flatMap_append]

theorem polyTime_countLoop : PolyTime (iterW countStep) :=
  polyTime_accLoop (q := fun _ => 3)
    (polyTime_guard0 (polyTime_pair polyTime_pairFst
      (polyTime_comp polyTime_pairSnd (polyTime_comp polyTime_pairSnd polyTime_clauseC))))
    (PolyTime.append (polyTime_comp polyTime_u3 (polyTime_comp polyTime_pairFst
      (polyTime_comp polyTime_pairSnd (polyTime_comp polyTime_clauseC polyTime_pairFst))))
      polyTime_pairSnd)
    (fun a => length_guard0_le (fun a => by
        rw [clauseC_eq]; simpa using rdClause_snd_le (pairSnd a))
      (fun a => by simp) (fun a => by simp) a)
    (PolynomialBound.constant 3) (fun _ _ _ => le_rfl)
    (fun s => by rw [List.length_append, length_u3]; omega)

/-- The clause digits of a variable weight: `pairWords p w ↦ midBits`. -/
noncomputable def midW (y : Word) : Word :=
  pairSnd (iterW countStep (pairWords (pairWords (pairWords (pairFst y) (rdN (pairSnd y)).2) [])
    (nOnes (pairSnd y))))

theorem midW_eq (i : ℕ) (s : Bool) (w : Word) :
    midW (pairWords (pairWords (ones i) [s]) w) = midBits (parse w) i s := by
  simp only [midW, iterW, pairFst_pairWords, pairSnd_pairWords, nOnes, ones,
    List.length_replicate, iterate_countStep, List.append_nil]
  unfold midBits parse
  congr 1
  funext C
  rw [← ones, litCountP_eq]

theorem polyTime_midW : PolyTime midW := by
  unfold midW
  exact polyTime_comp polyTime_pairSnd (polyTime_comp polyTime_countLoop
    (polyTime_pair (polyTime_pair (polyTime_pair polyTime_pairFst
      (polyTime_comp (g := fun r => (rdN r).2) (f := pairSnd) polyTime_nRest polyTime_pairSnd))
      (polyTime_const [])) (polyTime_comp polyTime_nOnes polyTime_pairSnd)))

end PNP.Machine.SSR
end

/-! ## Source file `CobhamLean/Machine/SSRedOut.lean` (module `CobhamLean.Machine.SSRedOut`). -/

section
/-!
# The reduction `ssRed₂` is polynomial-time

The weight entries are written by two `polyTime_flatMapRange` loops (variable weights, slack
weights), the target and the zero blocks by unary loops; `polyTime_outBits` assembles them,
and `polyTime_ssRed₂` adds the syntax check (`inP_valid`).
-/

namespace PNP.Machine.SSR

open Complexity PNP.Machine PNP.Machine.SSX PNP.Machine.BinAdd PNP.Machine.Arith
  PNP.Machine.XorF PNP.Machine.Loops PNP.Machine.Pairing

theorem polyTime_blk {f : Word → Word} (hf : PolyTime f) (c : Word) :
    PolyTime (fun x => blk (f x).length c) :=
  polyTime_congr (fun x => by simp [blk, ones])
    (polyTime_comp (polyTime_flatMapAppend [] c)
      (polyTime_pair (polyTime_comp polyTime_unaryLength hf) (polyTime_const [])))

theorem polyTime_item {f : Word → Word} (hf : PolyTime f) : PolyTime (fun x => item (f x)) :=
  polyTime_pair hf (polyTime_const [])

theorem length_item (x : Word) : (item x).length = 2 * x.length + 1 := by
  simp [item]

theorem length_trim_le : ∀ l : Word, (trim l).length ≤ l.length
  | [] => le_rfl
  | b :: l => by
    have := length_trim_le l
    unfold trim
    split <;> simp_all <;> omega

theorem length_bin_val_le (l : Word) : (bin (val l)).length ≤ l.length := by
  rw [bin_val]; exact length_trim_le l

theorem length_midBits (φ : SAT.CNF) (i : ℕ) (s : Bool) :
    (midBits φ i s).length = 3 * φ.length := by
  unfold midBits
  rw [← List.length_reverse (as := φ)]
  induction φ.reverse with
  | nil => rfl
  | cons C l ih => simp [List.flatMap_cons, ih, bits3]; ring

theorem length_parse_le (w : Word) : (parse w).length ≤ w.length := by
  rw [length_parse]; exact (List.takeWhile_sublist _).length_le

theorem length_unitBits (V i : ℕ) : (unitBits V i).length ≤ 3 * i + 3 * V + 3 := by
  simp [unitBits, length_blk]; omega

/-! ### Variable weights -/

/-- The indicator part, from `pairWords w 1^i`. -/
def unitM (y : Word) : Word :=
  blk (pairSnd y).length [false, false, false] ++ [true, false, false] ++
    blk ((ones (pairFst y).length).drop (pairSnd y).length).tail.length [false, false, false]

theorem polyTime_unitM : PolyTime unitM :=
  PolyTime.append (PolyTime.append (polyTime_blk polyTime_pairSnd _) (polyTime_const _))
    (polyTime_blk (polyTime_comp polyTime_tail (PolyTime.drop polyTime_pairSnd
      (polyTime_comp polyTime_unaryLength polyTime_pairFst))) _)

theorem unitM_eq (w : Word) (i : ℕ) : unitM (pairWords w (ones i)) = unitBits w.length i := by
  simp only [unitM, pairFst_pairWords, pairSnd_pairWords, ones, List.length_replicate,
    List.drop_replicate, List.tail_replicate, unitBits]
  rw [Nat.sub_right_comm]

/-- One variable-weight entry, from `pairWords w 1^i`. -/
noncomputable def varM1 (s : Bool) (y : Word) : Word :=
  item (bin (val (unitM y ++ midW (pairWords (pairWords (pairSnd y) [s]) (pairFst y)) ++ unitM y)))

/-- The two entries of variable `i`. -/
noncomputable def varM (y : Word) : Word := varM1 false y ++ varM1 true y

theorem polyTime_varM1 (s : Bool) : PolyTime (varM1 s) :=
  polyTime_item (polyTime_comp polyTime_trimBits (PolyTime.append (PolyTime.append polyTime_unitM
    (polyTime_comp polyTime_midW (polyTime_pair (polyTime_pair polyTime_pairSnd
      (polyTime_const [s])) polyTime_pairFst))) polyTime_unitM))

theorem polyTime_varM : PolyTime varM := PolyTime.append (polyTime_varM1 false) (polyTime_varM1 true)

theorem varM_eq (w : Word) (i : ℕ) :
    varM (pairWords w (ones i)) =
      varItem (parse w) w.length i false ++ varItem (parse w) w.length i true := by
  simp only [varM, varM1, pairFst_pairWords, pairSnd_pairWords, unitM_eq, midW_eq, varItem]

theorem length_varM (w : Word) (i : ℕ) :
    (varM (pairWords w (ones i))).length ≤ 36 * (w.length + i) + 26 := by
  rw [varM_eq]
  have hp := length_parse_le w
  have key : ∀ s, (varItem (parse w) w.length i s).length ≤ 18 * (w.length + i) + 13 := by
    intro s
    unfold varItem
    rw [length_item]
    have h1 := length_bin_val_le (unitBits w.length i ++ midBits (parse w) i s ++
      unitBits w.length i)
    have h2 := length_unitBits w.length i
    have h3 := length_midBits (parse w) i s
    simp only [List.length_append] at h1
    omega
  rw [List.length_append]
  have := key false
  have := key true
  omega

/-! ### Slack weights -/

/-- One slack entry (twice), from `pairWords w 1^j`. -/
def slackM (y : Word) : Word :=
  item (blk (List.replicate (pairFst y).length true ++ pairSnd y).length [false, false, false] ++
    [true]) ++
  item (blk (List.replicate (pairFst y).length true ++ pairSnd y).length [false, false, false] ++
    [true])

theorem polyTime_slackM : PolyTime slackM := by
  have h : PolyTime (fun y => item (blk (List.replicate (pairFst y).length true ++
      pairSnd y).length [false, false, false] ++ [true])) :=
    polyTime_item (PolyTime.append (polyTime_blk (PolyTime.append
      (polyTime_comp polyTime_unaryLength polyTime_pairFst) polyTime_pairSnd) _)
      (polyTime_const _))
  exact PolyTime.append h h

theorem slackM_eq (w : Word) (j : ℕ) :
    slackM (pairWords w (ones j)) = slackItem w.length j ++ slackItem w.length j := by
  simp [slackM, slackItem, ones]

theorem length_slackM (w : Word) (j : ℕ) :
    (slackM (pairWords w (ones j))).length ≤ 12 * (w.length + j) + 6 := by
  rw [slackM_eq]
  simp [slackItem, length_item, length_blk]
  omega

/-! ### Assembly -/

/-- All weight entries. -/
noncomputable def wM (x : Word) : Word :=
  (List.range x.length).flatMap (fun k => varM (pairWords x (List.replicate k true))) ++
    (List.range (nOnes x ++ x).length).flatMap
      (fun k => slackM (pairWords x (List.replicate k true)))

theorem polyTime_wM : PolyTime wM :=
  PolyTime.append
    (polyTime_flatMapRange polyTime_varM polyTime_id (q := fun n => 36 * n + 26)
      ((PolynomialBound.constant 36).mul PolynomialBound.identity |>.add
        (PolynomialBound.constant 26))
      (fun m n h => by simp only; omega) (fun x k => length_varM x k))
    (polyTime_flatMapRange polyTime_slackM (PolyTime.append polyTime_nOnes polyTime_id)
      (q := fun n => 12 * n + 6)
      ((PolynomialBound.constant 12).mul PolynomialBound.identity |>.add
        (PolynomialBound.constant 6))
      (fun m n h => by simp only; omega) (fun x k => length_slackM x k))

theorem length_nOnes_append (x : Word) :
    (nOnes x ++ x).length = (parse x).length + x.length := by
  simp [nOnes, ones, parse, length_rdClauses]

theorem wM_eq (x : Word) : wM x = wBits (parse x) x.length := by
  unfold wM wBits
  rw [length_nOnes_append]
  exact congrArg₂ (· ++ ·) (List.flatMap_congr (fun k _ => varM_eq x k))
    (List.flatMap_congr (fun k _ => slackM_eq x k))

/-- The zero blocks. -/
def zM (x : Word) : Word := blk x.length [false, false] ++ blk (nOnes x ++ x).length [false, false]

theorem zM_eq (x : Word) :
    zM x = List.replicate (x.length * 2 + ((parse x).length + x.length) * 2) false := by
  unfold zM
  rw [length_nOnes_append, blk_eq, blk_eq, show [false, false] = List.replicate 2 false from rfl,
    List.flatten_replicate_replicate, List.flatten_replicate_replicate, List.replicate_add]

/-- The target. -/
def tM (x : Word) : Word :=
  bin (val (blk x.length [true, false, false] ++ blk (nOnes x ++ x).length [true, true, false]))

theorem tM_eq (x : Word) : tM x = tBits x.length (parse x).length := by
  unfold tM tBits
  rw [length_nOnes_append]

/-- The whole instance. -/
noncomputable def outM (x : Word) : Word :=
  true :: pairWords (wM x) (pairWords (zM x) (pairWords (zM x) (tM x)))

theorem outM_eq (x : Word) : outM x = outBits (parse x) x.length := by
  unfold outM outBits
  rw [wM_eq, zM_eq, tM_eq]

theorem polyTime_outM : PolyTime outM := by
  have hz : PolyTime zM :=
    PolyTime.append (polyTime_blk polyTime_id _)
      (polyTime_blk (PolyTime.append polyTime_nOnes polyTime_id) _)
  have ht : PolyTime tM := by
    unfold tM
    exact polyTime_comp polyTime_trimBits (PolyTime.append (polyTime_blk polyTime_id _)
      (polyTime_blk (PolyTime.append polyTime_nOnes polyTime_id) _))
  unfold outM
  exact polyTime_comp (polyTime_cons true)
    (polyTime_pair polyTime_wM (polyTime_pair hz (polyTime_pair hz ht)))

/-- **The machine-friendly reduction 3-SAT → range of `xorF` is polynomial-time.** -/
theorem polyTime_ssRed₂ : PolyTime ssRed₂ :=
  polyTime_congr (fun w => by rw [ssRed₂_eq_cite, outM_eq])
    (polyTime_cite inP_valid polyTime_outM (polyTime_const junk))

end PNP.Machine.SSR
end

/-! ## Source file `CobhamLean/Machine/SubsetSumXorFinal.lean` (module `CobhamLean.Machine.SubsetSumXorFinal`). -/

section
/-!
# The subset-sum XOR map: the final equivalence with fewer hypotheses

The hypotheses of `PNP.Machine.SSX.worstCaseOneWay_subsetSumXor_iff_not_pEqNP` are discharged:

* `PolyTime xorF` is `PNP.Machine.XorF.polyTime_xorF`;
* `PreLangMachines` is `PNP.Machine.PreLang.preLangMachines`;
* in place of `PolyTime ssRed` (whose variable renumbering uses `List.dedup`), the reduction
  `PNP.Machine.SSR.ssRed₂` (padded formula, variables `0, …, |w| − 1`) is proved
  polynomial-time (`PNP.Machine.SSR.polyTime_ssRed₂`) and correct
  (`PNP.Machine.SSR.threeSAT_iff_mem_range₂`).

So `worstCaseOneWay_subsetSumXor_iff_not_pEqNP''` has no hypotheses. With
`PNP.Machine.OneWay.satWitnessPolyTime` (`CobhamLean/Machine/Witness.lean`), the general
equivalence `PNP.Machine.OneWay.not_pEqNP_iff_exists_worstCaseOneWay''` has none either. Both
are equivalences; neither `P = NP` nor `P ≠ NP` is asserted.
-/

namespace PNP.Machine.SSX

open Complexity PNP.Machine PNP.Machine.OneWay

/-- **The subset-sum XOR map is worst-case one-way iff P ≠ NP** (single-tape model), conditional
only on `PolyTime ssRed`. -/
theorem worstCaseOneWay_subsetSumXor_iff_not_pEqNP' (hred : PolyTime ssRed) :
    WorstCaseOneWay xorF ↔ ¬ PEqNP :=
  worstCaseOneWay_subsetSumXor_iff_not_pEqNP XorF.polyTime_xorF hred PreLang.preLangMachines

/-- **A worst-case one-way `xorF` gives `P ≠ NP`**, unconditionally. -/
theorem not_pEqNP_of_worstCaseOneWay_xorF (h : WorstCaseOneWay xorF) : ¬ PEqNP :=
  PreLang.not_pEqNP_of_worstCaseOneWay' h

/-- **`P ≠ NP` makes `xorF` worst-case one-way**, unconditionally: an inverter `g` decides
3-SAT through `ssRed₂`. -/
theorem worstCaseOneWay_xorF_of_not_pEqNP' (h : ¬ PEqNP) : WorstCaseOneWay xorF := by
  refine ⟨XorF.polyTime_xorF, honest_xorF, fun ⟨g, hg, hinv⟩ => h (inP_threeSAT_iff_pEqNP.1 ?_)⟩
  have hL : SAT.ThreeSAT = fun w => xorF (g (SSR.ssRed₂ w)) = SSR.ssRed₂ w :=
    funext fun w => propext ((SSR.threeSAT_iff_mem_range₂ w).trans
      ⟨fun hw => hinv _ hw, fun hw => ⟨_, hw⟩⟩)
  rw [hL]
  exact Pairing.inP_eq (polyTime_comp XorF.polyTime_xorF (polyTime_comp hg SSR.polyTime_ssRed₂))
    SSR.polyTime_ssRed₂

/-- **The subset-sum XOR map is worst-case one-way iff P ≠ NP** (single-tape model), with no
hypotheses. -/
theorem worstCaseOneWay_subsetSumXor_iff_not_pEqNP'' : WorstCaseOneWay xorF ↔ ¬ PEqNP :=
  ⟨not_pEqNP_of_worstCaseOneWay_xorF, worstCaseOneWay_xorF_of_not_pEqNP'⟩

end PNP.Machine.SSX

namespace PNP.Machine.OneWay

/-- **P ≠ NP iff a worst-case one-way function exists** (single-tape model), conditional only
on `SatWitnessPolyTime`. -/
theorem not_pEqNP_iff_exists_worstCaseOneWay' (hW : SatWitnessPolyTime) :
    ¬ PEqNP ↔ ∃ f, WorstCaseOneWay f :=
  not_pEqNP_iff_exists_worstCaseOneWay_of_polyTime PreLang.preLangMachines hW

/-- **P ≠ NP iff a worst-case one-way function exists** (single-tape model), with no
hypotheses: `PreLangMachines` is `PreLang.preLangMachines` and `SatWitnessPolyTime` is
`satWitnessPolyTime`. Neither side is asserted. -/
theorem not_pEqNP_iff_exists_worstCaseOneWay'' : ¬ PEqNP ↔ ∃ f, WorstCaseOneWay f :=
  not_pEqNP_iff_exists_worstCaseOneWay' satWitnessPolyTime

end PNP.Machine.OneWay
end

/-! ## Source file `CobhamLean/Machine/CobhamPNP.lean` (module `CobhamLean.Machine.CobhamPNP`). Declarations `PNP.Machine.CobhamFP.inP_iff_cobham`, `PNP.Machine.CobhamFP.inP_iff_cobham'` of this file are in `CobhamLean.Core`. -/

section
/-!
# Machine-free restatements of `P`, `P = NP` and worst-case one-wayness

With Cobham's theorem `PNP.Machine.CobhamFP.cobham_iff_polyTime : Cobham f ↔ PolyTime f`
(`Machine/CobhamConverse.lean`), every statement about `PolyTime` in the vendored single-tape
machine model can be read without machines. This file records the restatements:

* `inP_iff_cobham`: `L ∈ P` iff the one-bit indicator `x ↦ [decide (L x)]` (the encoding of
  `PNP.Machine.inP_iff_polyTime_indicator`) is in Cobham's class;
* `pEqNP_iff_cobham_sat`: `P = NP` iff the indicator of SAT is in Cobham's class;
* `worstCaseOneWay_iff_cobham`: `WorstCaseOneWay f` iff `f` is in Cobham's class, honest, and
  has no inverter on its range in Cobham's class;
* `worstCaseOneWay_xorF_iff_no_cobham_inverter`: `xorF` is worst-case one-way iff no function
  in Cobham's class inverts `xorF` on its range; with
  `not_pEqNP_iff_no_cobham_inverter_xorF` and `not_pEqNP_iff_exists_cobham_oneWay`.

In each, the right-hand side mentions only `Cobham`, the language or function, `Honest`
(a polynomial length bound, no time bound) and `InvertsOnRange`. Neither `P = NP` nor
`P ≠ NP` is asserted.
-/

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.OneWay

/-! `PNP.Machine.CobhamFP.inP_iff_cobham`, `PNP.Machine.CobhamFP.inP_iff_cobham'`: in `CobhamLean.Core` (core extract of this file). -/

/-- **P = NP iff the indicator of SAT is Cobham-definable** (Cook–Levin,
`PNP.Machine.inP_sat_iff_pEqNP`). -/
theorem pEqNP_iff_cobham_sat :
    PEqNP ↔ Cobham (fun x => [@decide (SAT.SAT x) (Classical.propDecidable _)]) :=
  inP_sat_iff_pEqNP.symm.trans (inP_iff_cobham _)

/-- **Worst-case one-wayness without machines**: `f` is Cobham-definable and honest, and no
Cobham-definable function inverts `f` on its range. -/
theorem worstCaseOneWay_iff_cobham (f : Word → Word) :
    WorstCaseOneWay f ↔
      Cobham f ∧ Honest f ∧ ¬ ∃ g, Cobham g ∧ InvertsOnRange f g := by
  simp only [WorstCaseOneWay, cobham_iff_polyTime]

/-- **`xorF` is worst-case one-way iff it has no Cobham-definable inverter** on its range
(`PolyTime xorF` and `Honest xorF` are proved, so only the inverter clause remains). -/
theorem worstCaseOneWay_xorF_iff_no_cobham_inverter :
    WorstCaseOneWay SSX.xorF ↔ ¬ ∃ g, Cobham g ∧ InvertsOnRange SSX.xorF g := by
  rw [worstCaseOneWay_iff_cobham]
  exact ⟨fun h => h.2.2, fun h =>
    ⟨cobham_iff_polyTime.2 XorF.polyTime_xorF, SSX.honest_xorF, h⟩⟩

/-- **P ≠ NP iff no Cobham-definable function inverts `xorF` on its range**
(`PNP.Machine.SSX.worstCaseOneWay_subsetSumXor_iff_not_pEqNP''`). -/
theorem not_pEqNP_iff_no_cobham_inverter_xorF :
    ¬ PEqNP ↔ ¬ ∃ g, Cobham g ∧ InvertsOnRange SSX.xorF g :=
  SSX.worstCaseOneWay_subsetSumXor_iff_not_pEqNP''.symm.trans
    worstCaseOneWay_xorF_iff_no_cobham_inverter

/-- **P ≠ NP iff some Cobham-definable honest function has no Cobham-definable inverter**
(`PNP.Machine.OneWay.not_pEqNP_iff_exists_worstCaseOneWay''`). -/
theorem not_pEqNP_iff_exists_cobham_oneWay :
    ¬ PEqNP ↔ ∃ f, Cobham f ∧ Honest f ∧ ¬ ∃ g, Cobham g ∧ InvertsOnRange f g := by
  rw [not_pEqNP_iff_exists_worstCaseOneWay'']
  simp only [worstCaseOneWay_iff_cobham]

end PNP.Machine.CobhamFP
end

/-! ## Source file `CobhamLean/Machine/CobhamLevin.lean` (module `CobhamLean.Machine.CobhamLevin`). -/

section
/-!
# Clocked Levin search in Cobham's class

For constants `C K`, the clocked Levin search `levin C K` reads a word `φ` (a SAT instance in
the vendored encoding), takes the global budget `T = C * |φ| ^ K + C`, and for each program
index `i < Nat.size T` runs the machine `decodeMachine (wordOfNat i)` on `φ` for
`T / 2 ^ (i + 1)` steps (Levin's share `2^{-(i+1)}`; the shares sum to at most `T`). The output
tape of a run that halts is a candidate certificate, checked with the vendored SAT verifier
`Complexity.SATVerifier.verify`. The value is `[true]` if some candidate is accepted and
`[false]` otherwise.

Proved here, without any hypothesis:

* `levin_sound`: `levin C K φ = [true] → SAT φ` (the verifier is sound), so
  `levin_correct_iff`: `levin C K` decides SAT iff it accepts every satisfiable instance;
* `satB`, `satB_eq_true_iff`: a computable decision procedure for SAT (brute force over the
  certificates of length `≤ |φ|`), and `levinCheck C K φ : Bool`, which is `true` iff
  `levin C K φ = satBit φ` (`levinCheck_eq_true_iff`);
* `finite_refutation`: `levin C K` fails to decide SAT iff `levinCheck C K φ = false` for one
  word `φ`: a failure of a fixed `(C, K)` is witnessed by one finite, evaluable instance.

Proved conditional on the clock theorem `Cobham (levin C K)` (stated as `LevinClockTheorem`,
not proved in this file):

* `pEqNP_of_levin_correct`: a correct `levin C K` gives `PEqNP`;
* `pEqNP_iff_exists_levin_of`: T2, from `LevinClockTheorem` and `LevinOptimality`.

`LevinClockTheorem` (T1) and `LevinOptimality` (the hard direction of T2) are `Prop`-valued
definitions only; neither is asserted.
-/

namespace PNP.Machine.CobhamFP.Levin

open Complexity PNP.Machine

/-! ### Program words and their machines -/

/-- The lengths of the maximal `true`-blocks of a word, read as a list of numbers. -/
def blocks (w : Word) : List ℕ := (w.splitOn false).map List.length

/-- Symbol with code `e` (mod 4). -/
def decodeSymbol (e : ℕ) : Symbol :=
  match e % 4 with
  | 0 => .blank
  | 1 => .bit false
  | 2 => .bit true
  | _ => .sep

/-- Move with code `e` (mod 3). -/
def decodeMove (e : ℕ) : Move :=
  match e % 3 with
  | 0 => .left
  | 1 => .stay
  | _ => .right

/-- Instruction with code `e` for a machine with `n + 1` states: even codes halt (decision
`e / 2` odd), odd codes write `decodeSymbol (e / 2)`, move `decodeMove (e / 8)` and enter
state `e / 24 mod (n + 1)`. -/
def decodeInstr (n e : ℕ) : Instruction (n + 1) :=
  if e % 2 = 0 then .halt (e / 2 % 2 = 1)
  else .step (decodeSymbol (e / 2)) (decodeMove (e / 8)) ⟨e / 24 % (n + 1), Nat.mod_lt _ (by omega)⟩

/-- Index of a symbol in the code table. -/
def symIndex : Symbol → ℕ
  | .blank => 0
  | .bit false => 1
  | .bit true => 2
  | .sep => 3

/-- The machine coded by a word: blocks `n, s, e₀, e₁, …` give `n + 1` states, start state
`s mod (n + 1)`, and instruction `decodeInstr n e_{4 q + symIndex a}` for state `q` and
scanned symbol `a` (missing entries read as `0`, i.e. `halt false`). Every word codes a
machine. -/
def decodeMachine (w : Word) : Machine :=
  let l := blocks w
  let n := l.headD 0
  { states := n
    start := ⟨l.getD 1 0 % (n + 1), Nat.mod_lt _ (by omega)⟩
    code := fun q a => decodeInstr n (l.getD (2 + 4 * q.val + symIndex a) 0) }

/-! ### The clocked Levin search -/

/-- The global budget `C * n ^ K + C`. -/
def budget (C K n : ℕ) : ℕ := C * n ^ K + C

/-- The run of program `i` on `φ` with `fuel` steps, checked by the SAT verifier: `true` iff
the machine halts within `fuel` steps and its output is an accepted certificate. -/
def tryProgram (φ : Word) (fuel i : ℕ) : Bool :=
  match runInput (decodeMachine (wordOfNat i)) fuel φ with
  | some (_, t) => SATVerifier.verify φ t.output
  | none => false

/-- **Clocked Levin search** `L_{C,K}`: under the budget `T = C |φ|^K + C`, program `i`
(for `i < Nat.size T`) gets `T / 2^(i+1)` steps; the value is `[true]` iff some program's
output is a certificate accepted by `SATVerifier.verify`. -/
def levin (C K : ℕ) (φ : Word) : Word :=
  let T := budget C K φ.length
  [(List.range (Nat.size T)).any fun i => tryProgram φ (T / 2 ^ (i + 1)) i]

/-! ### Soundness -/

theorem sat_of_tryProgram {φ : Word} {fuel i : ℕ} (h : tryProgram φ fuel i = true) :
    SAT.SAT φ := by
  unfold tryProgram at h
  split at h
  · exact SATVerifier.verify_sound h
  · exact absurd h (by simp)

/-- **Soundness**: if the clocked search accepts, the instance is satisfiable. -/
theorem levin_sound {C K : ℕ} {φ : Word} (h : levin C K φ = [true]) : SAT.SAT φ := by
  simp only [levin, List.cons.injEq, and_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨i, -, hi⟩ := h
  exact sat_of_tryProgram hi

theorem levin_eq_false_of_not_sat {C K : ℕ} {φ : Word} (h : ¬ SAT.SAT φ) :
    levin C K φ = [false] := by
  have : ¬ levin C K φ = [true] := fun h' => h (levin_sound h')
  simp only [levin, List.cons.injEq, and_true] at this ⊢
  simpa using this

/-- `levin C K` decides SAT iff it accepts every satisfiable instance. -/
theorem levin_correct_iff (C K : ℕ) :
    (∀ φ, levin C K φ = satBit φ) ↔ ∀ φ, SAT.SAT φ → levin C K φ = [true] := by
  constructor
  · intro h φ hφ
    rw [h φ, satBit]
    simp [hφ]
  · intro h φ
    by_cases hφ : SAT.SAT φ
    · rw [h φ hφ, satBit]
      simp [hφ]
    · rw [levin_eq_false_of_not_sat hφ, satBit]
      simp [hφ]

/-! ### A computable decision procedure for SAT, and the finite check -/

/-- All words of length `k`. -/
def wordsOfLength : ℕ → List Word
  | 0 => [[]]
  | k + 1 => (wordsOfLength k).flatMap fun w => [false :: w, true :: w]

theorem mem_wordsOfLength {w : Word} : ∀ {k : ℕ}, w ∈ wordsOfLength k ↔ w.length = k
  | 0 => by cases w <;> simp [wordsOfLength]
  | k + 1 => by
    cases w with
    | nil => simp [wordsOfLength]
    | cons b w =>
      have ih := @mem_wordsOfLength w k
      cases b <;> simp [wordsOfLength, ih]

/-- Brute-force SAT: some word of length `≤ |φ|` is a certificate accepted by `verify`. -/
def satB (φ : Word) : Bool :=
  (List.range (φ.length + 1)).any fun k => (wordsOfLength k).any (SATVerifier.verify φ)

theorem satB_eq_true_iff (φ : Word) : satB φ = true ↔ SAT.SAT φ := by
  rw [SATVerifier.SAT_iff_exists_certificate]
  simp only [satB, List.any_eq_true, List.mem_range, mem_wordsOfLength]
  constructor
  · rintro ⟨k, hk, w, hw, hv⟩
    exact ⟨w, by omega, hv⟩
  · rintro ⟨w, hw, hv⟩
    exact ⟨w.length, by omega, w, rfl, hv⟩

theorem satBit_eq (φ : Word) : satBit φ = [satB φ] := by
  rw [satBit]
  by_cases h : SAT.SAT φ
  · simp [h, (satB_eq_true_iff φ).2 h]
  · have : satB φ = false := by
      cases hb : satB φ
      · rfl
      · exact absurd ((satB_eq_true_iff φ).1 hb) h
    simp [h, this]

/-- The check of one instance, as a computable Boolean. -/
def levinCheck (C K : ℕ) (φ : Word) : Bool := levin C K φ == [satB φ]

theorem levinCheck_eq_true_iff (C K : ℕ) (φ : Word) :
    levinCheck C K φ = true ↔ levin C K φ = satBit φ := by
  rw [satBit_eq, levinCheck, beq_iff_eq]

/-- **Finite refutation** (T3): `levin C K` fails to decide SAT iff one instance `φ` fails
the computable check `levinCheck C K φ`. -/
theorem finite_refutation (C K : ℕ) :
    ¬ (∀ φ, levin C K φ = satBit φ) ↔ ∃ φ, levinCheck C K φ = false := by
  simp only [not_forall, ← levinCheck_eq_true_iff, Bool.not_eq_true]

/-- The classical form of T3. -/
theorem not_forall_levin_iff (C K : ℕ) :
    ¬ (∀ φ, levin C K φ = satBit φ) ↔ ∃ φ, levin C K φ ≠ satBit φ := not_forall

/-! ### The open statements and the conditional corollaries -/

/-- **T1, the clock theorem (stated, not proved here).** Every clocked Levin search is in
Cobham's class. Planned proof: a polynomial-time clocked universal interpreter for
`decodeMachine`, transferred with `cobham_iff_polyTime`. -/
def LevinClockTheorem : Prop := ∀ C K, Cobham (levin C K)

/-- **The hard direction of T2 (stated, not proved here).** -/
def LevinOptimality : Prop := PEqNP → ∃ C K, ∀ φ, levin C K φ = satBit φ

/-- A correct clocked Levin search in Cobham's class gives `P = NP`. -/
theorem pEqNP_of_levin_correct {C K : ℕ} (hC : Cobham (levin C K))
    (h : ∀ φ, levin C K φ = satBit φ) : PEqNP :=
  pEqNP_iff_cobham_sat.2 (hC.congr fun φ => by rw [h φ, satBit])

/-- The easy direction of T2, conditional on the clock theorem. -/
theorem pEqNP_of_exists_levin (hT1 : LevinClockTheorem)
    (h : ∃ C K, ∀ φ, levin C K φ = satBit φ) : PEqNP := by
  obtain ⟨C, K, hCK⟩ := h
  exact pEqNP_of_levin_correct (hT1 C K) hCK

/-- T2, conditional on the clock theorem and the optimality statement. -/
theorem pEqNP_iff_exists_levin_of (hT1 : LevinClockTheorem) (hT2 : LevinOptimality) :
    PEqNP ↔ ∃ C K, ∀ φ, levin C K φ = satBit φ :=
  ⟨hT2, pEqNP_of_exists_levin hT1⟩

/-- **The existential collapse bound says nothing.** From `LevinOptimality`, some constants
work under the premise `PEqNP` (case on `PEqNP`: if it fails, any constants do), so an
existential bound on the constants yields no finite test. -/
theorem exists_collapse_bound_of (hT2 : LevinOptimality) :
    ∃ C₀ K₀, PEqNP → ∀ φ, levin C₀ K₀ φ = satBit φ := by
  by_cases hP : PEqNP
  · obtain ⟨C, K, h⟩ := hT2 hP
    exact ⟨C, K, fun _ => h⟩
  · exact ⟨0, 0, fun h => absurd h hP⟩

end PNP.Machine.CobhamFP.Levin
end

/-! ## Source file `CobhamLean/Machine/CobhamTerm.lean` (module `CobhamLean.Machine.CobhamTerm`). -/

section
/-!
# Syntactic terms for Cobham's class and their universal evaluator

This file is the first stage of the clock theorem for Levin search in Cobham's class: a
syntax of Cobham programs and its evaluator, as word functions.

* `WTerm`: one constructor per constructor of `Cobham`. The recursion constructor
  `WTerm.lrn g h₀ h₁ k` carries no proof of the length side condition.
* `WTerm.eval`: the evaluator. The recursion constructor is evaluated with the *clamped*
  rule `clampRec`: every value of the recursion, including the base value, is truncated to
  the length of the bounding function `k` at that point. The clamped recursion satisfies the
  side condition by construction (`length_clampRec_le`), so it is an instance of
  `Cobham.lrn` (`cobham_clampRec`); whenever the side condition already holds, clamping
  changes nothing (`clampRec_eq_recNotation`).
* `cobham_eval : Cobham t.eval` and `exists_wterm_of_cobham : Cobham f → ∃ t, t.eval = f`,
  hence `cobham_iff_exists_wterm : Cobham f ↔ ∃ t, t.eval = f`: Cobham's class is exactly
  the range of the evaluator.
* `WTerm.encode : WTerm → Word`, a prefix code with four bits per node, its decoder
  `WTerm.decode` and `decode_encode`; the enumeration `WTerm.ofNat i` (decode the `i`-th word
  `Levin.wordOfNat i`) and its surjectivity `ofNat_surjective`, through the surjectivity of
  `Levin.wordOfNat` (`wordOfNat_surjective`).
-/

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith PNP.Machine.Loops

/-! ### Clamped limited recursion on notation -/

/-- The clamped recursion satisfies the length side condition of `Cobham.lrn`. -/
theorem length_clampRec_le (g h₀ h₁ k : Word → Word) (x y : Word) :
    (clampRec g h₀ h₁ k y x).length ≤ (k (pairWords x y)).length := by
  rcases x with _ | ⟨_ | _, x⟩ <;>
  simp [clampRec, recNotation, clampG, clampH, pairFst_pairWords, pairSnd_pairWords]

/-- If the side condition holds, clamping changes nothing. -/
theorem clampRec_eq_recNotation {g h₀ h₁ k : Word → Word}
    (hb : ∀ x y, (recNotation g h₀ h₁ y x).length ≤ (k (pairWords x y)).length) (y : Word) :
    ∀ x, clampRec g h₀ h₁ k y x = recNotation g h₀ h₁ y x
  | [] => List.take_of_length_le (hb [] y)
  | false :: x => by
    have ih := clampRec_eq_recNotation hb y x
    simp only [clampRec] at ih ⊢
    simp only [recNotation, clampH, pairFst_pairWords, pairSnd_pairWords, ih]
    exact List.take_of_length_le (hb (false :: x) y)
  | true :: x => by
    have ih := clampRec_eq_recNotation hb y x
    simp only [clampRec] at ih ⊢
    simp only [recNotation, clampH, pairFst_pairWords, pairSnd_pairWords, ih]
    exact List.take_of_length_le (hb (true :: x) y)

theorem cobham_clampG {g k : Word → Word} (hg : Cobham g) (hk : Cobham k) :
    Cobham (clampG g k) := by
  rw [cobham_iff_polyTime] at hg hk ⊢
  exact PolyTime.take (polyTime_comp hk (polyTime_pair (polyTime_const []) polyTime_id)) hg

theorem cobham_clampH (b : Bool) {h k : Word → Word} (hh : Cobham h) (hk : Cobham k) :
    Cobham (clampH b h k) := by
  rw [cobham_iff_polyTime] at hh hk ⊢
  exact PolyTime.take (polyTime_comp hk (polyTime_pair
    (polyTime_comp (polyTime_cons b) polyTime_pairFst)
    (polyTime_comp polyTime_pairFst polyTime_pairSnd))) hh

/-- **Clamped recursion is a special case of `Cobham.lrn`.** -/
theorem cobham_clampRec {g h₀ h₁ k : Word → Word} (hg : Cobham g) (hh₀ : Cobham h₀)
    (hh₁ : Cobham h₁) (hk : Cobham k) :
    Cobham fun w => clampRec g h₀ h₁ k (pairSnd w) (pairFst w) :=
  Cobham.lrn (cobham_clampG hg hk) (cobham_clampH false hh₀ hk) (cobham_clampH true hh₁ hk) hk
    (length_clampRec_le g h₀ h₁ k)

/-! ### Terms and the evaluator -/

namespace WTerm

end WTerm

/-- Every term evaluates to a function in Cobham's class. -/
theorem cobham_eval (t : WTerm) : Cobham t.eval := by
  induction t with
  | id => exact Cobham.id
  | nil => exact Cobham.nil
  | cons b => exact Cobham.cons b
  | fst => exact Cobham.fst
  | snd => exact Cobham.snd
  | smash => exact Cobham.smash
  | comp f g hf hg => exact Cobham.comp (f := f.eval) (g := g.eval) hf hg
  | pair f g hf hg => exact Cobham.pair (f := f.eval) (g := g.eval) hf hg
  | lrn g h₀ h₁ k hg hh₀ hh₁ hk =>
    exact cobham_clampRec (g := g.eval) (h₀ := h₀.eval) (h₁ := h₁.eval) (k := k.eval) hg hh₀ hh₁ hk

/-- Every function in Cobham's class is the value of a term. -/
theorem exists_wterm_of_cobham {f : Word → Word} (hf : Cobham f) : ∃ t : WTerm, t.eval = f := by
  induction hf with
  | id => exact ⟨.id, rfl⟩
  | nil => exact ⟨.nil, rfl⟩
  | cons b => exact ⟨.cons b, rfl⟩
  | fst => exact ⟨.fst, rfl⟩
  | snd => exact ⟨.snd, rfl⟩
  | smash => exact ⟨.smash, rfl⟩
  | comp _ _ ihf ihg =>
    obtain ⟨tf, rfl⟩ := ihf
    obtain ⟨tg, rfl⟩ := ihg
    exact ⟨.comp tf tg, rfl⟩
  | pair _ _ ihf ihg =>
    obtain ⟨tf, rfl⟩ := ihf
    obtain ⟨tg, rfl⟩ := ihg
    exact ⟨.pair tf tg, rfl⟩
  | lrn _ _ _ _ hb ihg ihh₀ ihh₁ ihk =>
    obtain ⟨tg, rfl⟩ := ihg
    obtain ⟨th₀, rfl⟩ := ihh₀
    obtain ⟨th₁, rfl⟩ := ihh₁
    obtain ⟨tk, rfl⟩ := ihk
    refine ⟨.lrn tg th₀ th₁ tk, funext fun w => ?_⟩
    exact clampRec_eq_recNotation hb _ _

/-- **Cobham's class is the range of the universal evaluator.** -/
theorem cobham_iff_exists_wterm {f : Word → Word} : Cobham f ↔ ∃ t : WTerm, t.eval = f :=
  ⟨exists_wterm_of_cobham, fun ⟨t, ht⟩ => ht ▸ cobham_eval t⟩

/-! ### Encoding and decoding -/

namespace WTerm

/-- Number of nodes. -/
def size : WTerm → ℕ
  | comp f g => f.size + g.size + 1
  | pair f g => f.size + g.size + 1
  | lrn g h₀ h₁ k => g.size + h₀.size + h₁.size + k.size + 1
  | _ => 1

theorem one_le_size (t : WTerm) : 1 ≤ t.size := by
  cases t <;> simp [size]

/-- Prefix code, four tag bits per node, children in order. -/
def encode : WTerm → Word
  | id => [false, false, false, false]
  | nil => [false, false, false, true]
  | cons false => [false, false, true, false]
  | cons true => [false, false, true, true]
  | fst => [false, true, false, false]
  | snd => [false, true, false, true]
  | smash => [false, true, true, false]
  | comp f g => [false, true, true, true] ++ f.encode ++ g.encode
  | pair f g => [true, false, false, false] ++ f.encode ++ g.encode
  | lrn g h₀ h₁ k => [true, false, false, true] ++ g.encode ++ h₀.encode ++ h₁.encode ++ k.encode

theorem length_encode (t : WTerm) : t.encode.length = 4 * t.size := by
  induction t with
  | cons b => cases b <;> rfl
  | comp f g ihf ihg => simp [encode, size, ihf, ihg]; ring
  | pair f g ihf ihg => simp [encode, size, ihf, ihg]; ring
  | lrn g h₀ h₁ k ihg ih₀ ih₁ ihk => simp [encode, size, ihg, ih₀, ih₁, ihk]; ring
  | _ => rfl

theorem decodeAux_encode_append (t : WTerm) :
    ∀ (n : ℕ) (r : Word), t.size ≤ n → decodeAux n (t.encode ++ r) = some (t, r) := by
  induction t with
  | cons b =>
    intro n r hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [size] at hn; omega⟩
    cases b <;> rfl
  | comp f g ihf ihg =>
    intro n r hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [size] at hn; omega⟩
    simp only [size] at hn
    simp only [encode, List.append_assoc, List.cons_append, List.nil_append, decodeAux]
    rw [ihf n _ (by omega)]
    simp only [Option.bind_some]
    rw [ihg n _ (by omega)]
    rfl
  | pair f g ihf ihg =>
    intro n r hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [size] at hn; omega⟩
    simp only [size] at hn
    simp only [encode, List.append_assoc, List.cons_append, List.nil_append, decodeAux]
    rw [ihf n _ (by omega)]
    simp only [Option.bind_some]
    rw [ihg n _ (by omega)]
    rfl
  | lrn g h₀ h₁ k ihg ih₀ ih₁ ihk =>
    intro n r hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [size] at hn; omega⟩
    simp only [size] at hn
    simp only [encode, List.append_assoc, List.cons_append, List.nil_append, decodeAux]
    rw [ihg n _ (by omega)]
    simp only [Option.bind_some]
    rw [ih₀ n _ (by omega)]
    simp only [Option.bind_some]
    rw [ih₁ n _ (by omega)]
    simp only [Option.bind_some]
    rw [ihk n _ (by omega)]
    rfl
  | _ =>
    intro n r hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [size] at hn; omega⟩
    rfl

theorem decode_encode (t : WTerm) : decode t.encode = some t := by
  have h := decodeAux_encode_append t t.encode.length [] (by rw [length_encode]; omega)
  rw [List.append_nil] at h
  simp [decode, h]

theorem encode_injective : Function.Injective encode := fun s t h => by
  have := decode_encode s
  rw [h, decode_encode] at this
  exact (Option.some.inj this).symm

end WTerm

/-! ### Enumeration of terms -/

/-- The inverse of `Levin.wordOfNat`, shifted by one: the number whose binary digits (least
significant first) are `w` followed by a leading one. -/
def natOfWord : Word → ℕ
  | [] => 1
  | b :: w => Nat.bit b (natOfWord w)

theorem natOfWord_pos : ∀ w : Word, 0 < natOfWord w
  | [] => Nat.one_pos
  | b :: w => by
    have := natOfWord_pos w
    cases b <;> simp [natOfWord, Nat.bit, this]

theorem bits_natOfWord : ∀ w : Word, (natOfWord w).bits = w ++ [true]
  | [] => Nat.one_bits
  | b :: w => by
    rw [natOfWord, Nat.bits_append_bit _ _ (fun h => absurd h (natOfWord_pos w).ne'),
      bits_natOfWord w]
    rfl

theorem wordOfNat_natOfWord (w : Word) : Levin.wordOfNat (natOfWord w - 1) = w := by
  simp only [Levin.wordOfNat, Nat.sub_add_cancel (natOfWord_pos w), bits_natOfWord,
    List.dropLast_concat]

/-- `Levin.wordOfNat` enumerates all words. -/
theorem wordOfNat_surjective : Function.Surjective Levin.wordOfNat :=
  fun w => ⟨natOfWord w - 1, wordOfNat_natOfWord w⟩

namespace WTerm

theorem ofNat_natOfWord_encode (t : WTerm) : ofNat (natOfWord t.encode - 1) = t := by
  simp [ofNat, wordOfNat_natOfWord, decode_encode]

/-- Every term occurs in the enumeration. -/
theorem ofNat_surjective : Function.Surjective ofNat :=
  fun t => ⟨_, ofNat_natOfWord_encode t⟩

end WTerm

/-- Cobham's class is the range of `i ↦ (WTerm.ofNat i).eval`. -/
theorem cobham_iff_exists_nat {f : Word → Word} : Cobham f ↔ ∃ i : ℕ, (WTerm.ofNat i).eval = f := by
  rw [cobham_iff_exists_wterm]
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨i, hi⟩ := WTerm.ofNat_surjective t
    exact ⟨i, hi ▸ rfl⟩
  · rintro ⟨i, hi⟩
    exact ⟨_, hi⟩

end PNP.Machine.CobhamFP
end

/-! ## Source file `CobhamLean/Machine/CobhamTermClock.lean` (module `CobhamLean.Machine.CobhamTermClock`). -/

section
/-!
# A step-clocked universal evaluator for Cobham programs

`WTerm.evalClock n t x : Option Word` evaluates the term `t` on `x` with nesting fuel `n`:
each constructor consumes one unit of fuel and passes the rest to its subterms, and the
clamped recursion `clampRec` is run bit by bit (`recOpt`), each call of a subterm receiving
the remaining fuel. Running out of fuel returns `none`.

* `evalClock_sound`: a value returned by the clocked evaluator is the value of `eval`.
* `WTerm.cost t x`: the fuel the evaluation of `t` on `x` needs, computed from the values of
  the subterms at the points where they are called.
* `evalClock_complete`: with fuel at least `cost t x` the clocked evaluator returns
  `some (t.eval x)`.

Fuel here bounds the nesting depth of calls, not the length of the computation; that
`(t, x, n) ↦ evalClock n t x` is polynomial-time in a suitable unary clock is the remaining
lemma of the clock theorem and is not proved here.
-/

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing

/-! ### Recursion on notation with partial step functions -/

/-- `recNotation` with partial base and step functions. -/
def recOpt (G H₀ H₁ : Word → Option Word) (y : Word) : Word → Option Word
  | [] => G y
  | false :: x => (recOpt G H₀ H₁ y x).bind fun a => H₀ (pairWords x (pairWords y a))
  | true :: x => (recOpt G H₀ H₁ y x).bind fun a => H₁ (pairWords x (pairWords y a))

/-- Partial version of `clampG`. -/
def clampGO (G K : Word → Option Word) (y : Word) : Option Word :=
  (G y).bind fun a => (K (pairWords [] y)).map fun c => a.take c.length

/-- Partial version of `clampH`. -/
def clampHO (b : Bool) (H K : Word → Option Word) (z : Word) : Option Word :=
  (H z).bind fun a =>
    (K (pairWords (b :: pairFst z) (pairFst (pairSnd z)))).map fun c => a.take c.length

/-- A partial function `F` is sound for `f`: every value it returns is the value of `f`. -/
def SoundFor (F : Word → Option Word) (f : Word → Word) : Prop := ∀ x v, F x = some v → v = f x

theorem SoundFor.clampGO {G K : Word → Option Word} {g k : Word → Word} (hG : SoundFor G g)
    (hK : SoundFor K k) : SoundFor (clampGO G K) (clampG g k) := by
  intro y v h
  simp only [CobhamFP.clampGO, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, c, hc, rfl⟩ := h
  rw [hG _ _ ha, hK _ _ hc]
  rfl

theorem SoundFor.clampHO (b : Bool) {H K : Word → Option Word} {h k : Word → Word}
    (hH : SoundFor H h) (hK : SoundFor K k) : SoundFor (clampHO b H K) (clampH b h k) := by
  intro z v hz
  simp only [CobhamFP.clampHO, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hz
  obtain ⟨a, ha, c, hc, rfl⟩ := hz
  rw [hH _ _ ha, hK _ _ hc]
  rfl

theorem recOpt_sound {G H₀ H₁ : Word → Option Word} {g h₀ h₁ : Word → Word}
    (hG : SoundFor G g) (hH₀ : SoundFor H₀ h₀) (hH₁ : SoundFor H₁ h₁) (y : Word) :
    ∀ x v, recOpt G H₀ H₁ y x = some v → v = recNotation g h₀ h₁ y x
  | [], v, h => hG _ _ h
  | false :: x, v, h => by
    simp only [recOpt, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, h⟩ := h
    rw [hH₀ _ _ h, recOpt_sound hG hH₀ hH₁ y x a ha]
    rfl
  | true :: x, v, h => by
    simp only [recOpt, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, h⟩ := h
    rw [hH₁ _ _ h, recOpt_sound hG hH₀ hH₁ y x a ha]
    rfl

namespace WTerm

/-! ### The clocked evaluator -/

/-- The clocked evaluator: fuel `n`, each constructor uses one unit. -/
def evalClock : ℕ → WTerm → Word → Option Word
  | 0, _, _ => none
  | _ + 1, id, x => some x
  | _ + 1, nil, _ => some []
  | _ + 1, cons b, x => some (b :: x)
  | _ + 1, fst, x => some (pairFst x)
  | _ + 1, snd, x => some (pairSnd x)
  | _ + 1, smash, x => some (CobhamFP.smash x)
  | n + 1, comp f g, x => (evalClock n g x).bind (evalClock n f)
  | n + 1, pair f g, x =>
    (evalClock n f x).bind fun a => (evalClock n g x).map fun c => pairWords a c
  | n + 1, lrn g h₀ h₁ k, w =>
    recOpt (clampGO (evalClock n g) (evalClock n k))
      (clampHO false (evalClock n h₀) (evalClock n k))
      (clampHO true (evalClock n h₁) (evalClock n k)) (pairSnd w) (pairFst w)

/-- **Soundness**: a value returned by the clocked evaluator is the value of `eval`. -/
theorem evalClock_sound : ∀ (n : ℕ) (t : WTerm), SoundFor (evalClock n t) t.eval
  | 0, _, _, _, h => by simp [evalClock] at h
  | _ + 1, id, _, _, h => by simp [evalClock] at h; subst h; rfl
  | _ + 1, nil, _, _, h => by simp [evalClock] at h; subst h; rfl
  | _ + 1, cons _, _, _, h => by simp [evalClock] at h; subst h; rfl
  | _ + 1, fst, _, _, h => by simp [evalClock] at h; subst h; rfl
  | _ + 1, snd, _, _, h => by simp [evalClock] at h; subst h; rfl
  | _ + 1, smash, _, _, h => by simp [evalClock] at h; subst h; rfl
  | n + 1, comp f g, x, v, h => by
    simp only [evalClock, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, h⟩ := h
    rw [evalClock_sound n f _ _ h, evalClock_sound n g _ _ ha]
    rfl
  | n + 1, pair f g, x, v, h => by
    simp only [evalClock, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, c, hc, rfl⟩ := h
    rw [evalClock_sound n f _ _ ha, evalClock_sound n g _ _ hc]
    rfl
  | n + 1, lrn g h₀ h₁ k, w, v, h => by
    have hk := evalClock_sound n k
    exact recOpt_sound ((evalClock_sound n g).clampGO hk)
      ((evalClock_sound n h₀).clampHO false hk) ((evalClock_sound n h₁).clampHO true hk) _ _ _ h

/-! ### Cost -/

/-- Fuel needed by the clamped recursion: the maximum of the costs of the base function, the
step functions and the bound at every point where they are called. `F` is the value of the
clamped recursion. -/
def lrnCost (cg ch₀ ch₁ ck : Word → ℕ) (F : Word → Word → Word) (y : Word) : Word → ℕ
  | [] => max (cg y) (ck (pairWords [] y))
  | false :: x => max (lrnCost cg ch₀ ch₁ ck F y x)
      (max (ch₀ (pairWords x (pairWords y (F y x)))) (ck (pairWords (false :: x) y)))
  | true :: x => max (lrnCost cg ch₀ ch₁ ck F y x)
      (max (ch₁ (pairWords x (pairWords y (F y x)))) (ck (pairWords (true :: x) y)))

/-- Fuel needed to evaluate `t` on `x`. -/
def cost : WTerm → Word → ℕ
  | comp f g, x => max (g.cost x) (f.cost (g.eval x)) + 1
  | pair f g, x => max (f.cost x) (g.cost x) + 1
  | lrn g h₀ h₁ k, w =>
    lrnCost g.cost h₀.cost h₁.cost k.cost (clampRec g.eval h₀.eval h₁.eval k.eval)
      (pairSnd w) (pairFst w) + 1
  | _, _ => 1

theorem clampRec_false (g h₀ h₁ k : Word → Word) (y x : Word) :
    clampRec g h₀ h₁ k y (false :: x) =
      (h₀ (pairWords x (pairWords y (clampRec g h₀ h₁ k y x)))).take
        (k (pairWords (false :: x) y)).length := by
  simp only [clampRec, recNotation, clampH, pairFst_pairWords, pairSnd_pairWords]

theorem clampRec_true (g h₀ h₁ k : Word → Word) (y x : Word) :
    clampRec g h₀ h₁ k y (true :: x) =
      (h₁ (pairWords x (pairWords y (clampRec g h₀ h₁ k y x)))).take
        (k (pairWords (true :: x) y)).length := by
  simp only [clampRec, recNotation, clampH, pairFst_pairWords, pairSnd_pairWords]

theorem recOpt_complete {G H₀ H₁ K : Word → Option Word} {g h₀ h₁ k : Word → Word}
    {cg ch₀ ch₁ ck : Word → ℕ} {m : ℕ}
    (hG : ∀ x, cg x ≤ m → G x = some (g x)) (hH₀ : ∀ x, ch₀ x ≤ m → H₀ x = some (h₀ x))
    (hH₁ : ∀ x, ch₁ x ≤ m → H₁ x = some (h₁ x)) (hK : ∀ x, ck x ≤ m → K x = some (k x))
    (y : Word) : ∀ x, lrnCost cg ch₀ ch₁ ck (clampRec g h₀ h₁ k) y x ≤ m →
      recOpt (clampGO G K) (clampHO false H₀ K) (clampHO true H₁ K) y x =
        some (clampRec g h₀ h₁ k y x)
  | [], hm => by
    simp only [lrnCost, max_le_iff] at hm
    simp only [recOpt, clampGO, hG _ hm.1, hK _ hm.2, Option.bind_some, Option.map_some]
    rfl
  | false :: x, hm => by
    simp only [lrnCost, max_le_iff] at hm
    simp only [recOpt, recOpt_complete hG hH₀ hH₁ hK y x hm.1, Option.bind_some, clampHO,
      hH₀ _ hm.2.1, pairFst_pairWords, pairSnd_pairWords, hK _ hm.2.2, Option.map_some,
      clampRec_false]
  | true :: x, hm => by
    simp only [lrnCost, max_le_iff] at hm
    simp only [recOpt, recOpt_complete hG hH₀ hH₁ hK y x hm.1, Option.bind_some, clampHO,
      hH₁ _ hm.2.1, pairFst_pairWords, pairSnd_pairWords, hK _ hm.2.2, Option.map_some,
      clampRec_true]

/-- **Completeness**: with fuel at least `cost t x` the clocked evaluator returns the value of
`eval`. -/
theorem evalClock_complete (t : WTerm) :
    ∀ (n : ℕ) (x : Word), t.cost x ≤ n → evalClock n t x = some (t.eval x) := by
  induction t with
  | comp f g ihf ihg =>
    intro n x hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [cost] at hn; omega⟩
    simp only [cost, Nat.add_le_add_iff_right, max_le_iff] at hn
    simp only [evalClock, ihg n x hn.1, Option.bind_some, ihf n (g.eval x) hn.2]
    rfl
  | pair f g ihf ihg =>
    intro n x hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [cost] at hn; omega⟩
    simp only [cost, Nat.add_le_add_iff_right, max_le_iff] at hn
    simp only [evalClock, ihf n x hn.1, ihg n x hn.2, Option.bind_some,
      Option.map_some]
    rfl
  | lrn g h₀ h₁ k ihg ih₀ ih₁ ihk =>
    intro n w hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [cost] at hn; omega⟩
    simp only [cost] at hn
    exact recOpt_complete (fun x hx => ihg n x hx) (fun x hx => ih₀ n x hx)
      (fun x hx => ih₁ n x hx) (fun x hx => ihk n x hx) _ _ (by omega)
  | _ =>
    intro n x hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [cost] at hn; omega⟩
    rfl

/-- The clocked evaluator agrees with `eval` exactly when it returns a value. -/
theorem evalClock_eq_some_iff (n : ℕ) (t : WTerm) (x v : Word) :
    evalClock n t x = some v ↔ evalClock n t x ≠ none ∧ v = t.eval x := by
  constructor
  · intro h
    exact ⟨by simp [h], evalClock_sound n t x v h⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp h
    rw [hu, evalClock_sound n t x u hu]

end WTerm

end PNP.Machine.CobhamFP
end

/-! ## Source file `CobhamLean/Machine/CobhamTermStep.lean` (module `CobhamLean.Machine.CobhamTermStep`). -/

section
/-!
# A step-counting clocked evaluator for Cobham programs

`WTerm.evalClock` (in `Machine/CobhamTermClock.lean`) uses fuel for the nesting depth of
calls, which does not bound the length of a computation. This file gives an evaluator whose
fuel is a total budget of primitive work, threaded through the computation.

* `WTerm.run t x n : Option (Word × ℕ)`: evaluate `t` on `x` with budget `n`, returning the
  value and the unspent budget. Every call of a node is charged `1 + |input|`; a base
  function is also charged the length of its value, a pair the length of the pair; every
  round of a limited recursion is charged `1` on top of the costs of its step function and of
  its bound.
* `WTerm.stepCost t x`: the total charge, and the exact description
  `run_eq : t.run x n = (tick (t.stepCost x) n).map (t.eval x, ·)`: the run succeeds iff the
  budget covers the cost, and then returns the value of `eval` and the exact remainder.
* `WTerm.evalSteps fuel t x : Option Word` with `evalSteps_sound`, `evalSteps_complete`,
  `evalSteps_eq_none_iff`.
* `length_eval_le_stepCost`, `length_lt_stepCost`: the cost dominates the lengths of the input
  and of the value.
* `exists_stepCost_le_powerBound`: for each fixed term the cost is bounded by
  `powerBound c e |x|`, the bound shape of `PolyTime`.
-/

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith

/-! ### Budgets -/

theorem tick_bind_tick {β : Type} (a b n : ℕ) (k : ℕ → Option β) :
    (tick a n).bind (fun m => (tick b m).bind k) = (tick (a + b) n).bind k := by
  unfold tick
  by_cases ha : a ≤ n
  · by_cases hb : b ≤ n - a
    · rw [ite_eq_left ha, ite_eq_left (by omega)]
      simp only [Option.bind_some, ite_eq_left hb, Nat.sub_sub]
    · rw [ite_eq_left ha, ite_eq_right (by omega)]
      simp only [Option.bind_some, ite_eq_right hb, Option.bind_none]
  · rw [ite_eq_right ha, ite_eq_right (by omega)]
    rfl

theorem tick_bind_tick_map {β : Type} (a b n : ℕ) (g : ℕ → β) :
    (tick a n).bind (fun m => (tick b m).map g) = (tick (a + b) n).map g := by
  unfold tick
  by_cases ha : a ≤ n
  · by_cases hb : b ≤ n - a
    · rw [ite_eq_left ha, ite_eq_left (by omega)]
      simp only [Option.bind_some, ite_eq_left hb, Nat.sub_sub, Option.map_some]
    · rw [ite_eq_left ha, ite_eq_right (by omega)]
      simp only [Option.bind_some, ite_eq_right hb, Option.map_none]
  · rw [ite_eq_right ha, ite_eq_right (by omega)]
    rfl

theorem tick_map_bind {β : Type} (a n : ℕ) (v : Word) (k : Word × ℕ → Option β) :
    ((tick a n).map fun m => (v, m)).bind k = (tick a n).bind fun m => k (v, m) := by
  cases tick a n <;> rfl

/-- `F` computes `f` at cost `c`: it succeeds iff the budget covers `c x`, and then returns
`f x` and the remainder. -/
def ExactFor (F : Clocked) (f : Word → Word) (c : Word → ℕ) : Prop :=
  ∀ x n, F x n = (tick (c x) n).map fun m => (f x, m)

/-! ### Clocked limited recursion -/

/-- Cost of the clocked clamped recursion; `F` is the value of the recursion. -/
def lrnSteps (cg ch₀ ch₁ ck : Word → ℕ) (F : Word → Word → Word) (y : Word) : Word → ℕ
  | [] => cg y + ck (pairWords [] y)
  | b :: x => lrnSteps cg ch₀ ch₁ ck F y x +
      (1 + ((cond b ch₁ ch₀) (pairWords x (pairWords y (F y x))) + ck (pairWords (b :: x) y)))

theorem clampRec_cons (g h₀ h₁ k : Word → Word) (y : Word) (b : Bool) (x : Word) :
    clampRec g h₀ h₁ k y (b :: x) =
      ((cond b h₁ h₀) (pairWords x (pairWords y (clampRec g h₀ h₁ k y x)))).take
        (k (pairWords (b :: x) y)).length := by
  cases b
  · exact WTerm.clampRec_false g h₀ h₁ k y x
  · exact WTerm.clampRec_true g h₀ h₁ k y x

theorem clampStep_exact {K : Clocked} {k : Word → Word} {ck : Word → ℕ} (hK : ExactFor K k ck)
    (z v : Word) (m : ℕ) :
    clampStep K z (v, m) = (tick (ck z) m).map fun r => (v.take (k z).length, r) := by
  simp only [clampStep, hK z m, Option.map_map]
  rfl

theorem recSteps_exact {G H₀ H₁ K : Clocked} {g h₀ h₁ k : Word → Word}
    {cg ch₀ ch₁ ck : Word → ℕ} (hG : ExactFor G g cg) (hH₀ : ExactFor H₀ h₀ ch₀)
    (hH₁ : ExactFor H₁ h₁ ch₁) (hK : ExactFor K k ck) (y : Word) :
    ∀ x n, recSteps G H₀ H₁ K y x n =
      (tick (lrnSteps cg ch₀ ch₁ ck (clampRec g h₀ h₁ k) y x) n).map
        fun m => (clampRec g h₀ h₁ k y x, m)
  | [], n => by
    simp only [recSteps, hG y n, tick_map_bind, clampStep_exact hK, tick_bind_tick_map,
      lrnSteps]
    rfl
  | b :: x, n => by
    have hH : ExactFor (cond b H₁ H₀) (cond b h₁ h₀) (cond b ch₁ ch₀) := by
      cases b
      · exact hH₀
      · exact hH₁
    simp only [recSteps, recSteps_exact hG hH₀ hH₁ hK y x n, tick_map_bind, hH _ _,
      clampStep_exact hK, tick_bind_tick_map, lrnSteps, clampRec_cons]

namespace WTerm

/-! ### The step-counting evaluator -/

/-- Total work of evaluating `t` on `x`, as charged by `run`. -/
def stepCost : WTerm → Word → ℕ
  | comp f g, x => 1 + x.length + (g.stepCost x + f.stepCost (g.eval x))
  | pair f g, x => 1 + x.length +
      (f.stepCost x + (g.stepCost x + (pairWords (f.eval x) (g.eval x)).length))
  | lrn g h₀ h₁ k, w => 1 + w.length +
      lrnSteps g.stepCost h₀.stepCost h₁.stepCost k.stepCost
        (clampRec g.eval h₀.eval h₁.eval k.eval) (pairSnd w) (pairFst w)
  | t, x => 1 + x.length + (t.eval x).length

theorem exactFor_leaf (f : Word → Word) :
    ExactFor (leaf f) f (fun x => 1 + x.length + (f x).length) := fun _ _ => rfl

/-- **Exact description of the run**: it succeeds iff the budget covers `stepCost`, and then
returns the value of `eval` with the exact remainder. -/
theorem run_eq (t : WTerm) : ExactFor t.run t.eval t.stepCost := by
  induction t with
  | id => exact exactFor_leaf _
  | nil => exact exactFor_leaf _
  | cons b => exact exactFor_leaf _
  | fst => exact exactFor_leaf _
  | snd => exact exactFor_leaf _
  | smash => exact exactFor_leaf _
  | comp f g ihf ihg =>
    intro x n
    simp only [run, ihg x, tick_map_bind, ihf (g.eval x), tick_bind_tick_map]
    rfl
  | pair f g ihf ihg =>
    intro x n
    simp only [run, ihf x, ihg x, tick_map_bind, tick_bind_tick_map]
    rfl
  | lrn g h₀ h₁ k ihg ih₀ ih₁ ihk =>
    intro w n
    simp only [run, recSteps_exact ihg ih₀ ih₁ ihk, tick_bind_tick_map]
    rfl

theorem evalSteps_eq (fuel : ℕ) (t : WTerm) (x : Word) :
    evalSteps fuel t x = if t.stepCost x ≤ fuel then some (t.eval x) else none := by
  simp only [evalSteps, run_eq t x fuel, tick, Option.map_map]
  split_ifs <;> rfl

/-- **Soundness**: a value returned by `evalSteps` is the value of `eval`. -/
theorem evalSteps_sound {fuel : ℕ} {t : WTerm} {x v : Word} (h : evalSteps fuel t x = some v) :
    v = t.eval x := by
  rw [evalSteps_eq] at h
  split_ifs at h
  exact (Option.some.inj h).symm

/-- **Completeness**: with budget at least `stepCost t x`, `evalSteps` returns `eval`. -/
theorem evalSteps_complete {fuel : ℕ} {t : WTerm} {x : Word} (h : t.stepCost x ≤ fuel) :
    evalSteps fuel t x = some (t.eval x) := by
  rw [evalSteps_eq, ite_eq_left h]

theorem evalSteps_eq_none_iff (fuel : ℕ) (t : WTerm) (x : Word) :
    evalSteps fuel t x = none ↔ fuel < t.stepCost x := by
  rw [evalSteps_eq]
  split_ifs with h <;> simp <;> omega

/-! ### The cost dominates lengths -/

theorem length_lt_stepCost (t : WTerm) (x : Word) : x.length < t.stepCost x := by
  cases t <;> simp only [stepCost] <;> omega

theorem le_lrnSteps_last (cg ch₀ ch₁ ck : Word → ℕ) (F : Word → Word → Word) (y : Word) :
    ∀ x, ck (pairWords x y) ≤ lrnSteps cg ch₀ ch₁ ck F y x
  | [] => by simp only [lrnSteps]; omega
  | b :: x => by simp only [lrnSteps]; omega

/-- Each recursion round costs at least one unit. -/
theorem length_le_lrnSteps (cg ch₀ ch₁ ck : Word → ℕ) (F : Word → Word → Word) (y : Word) :
    ∀ x, x.length ≤ lrnSteps cg ch₀ ch₁ ck F y x
  | [] => Nat.zero_le _
  | b :: x => by
    have := length_le_lrnSteps cg ch₀ ch₁ ck F y x
    simp only [lrnSteps, List.length_cons]
    omega

theorem length_eval_le_stepCost (t : WTerm) : ∀ x, (t.eval x).length ≤ t.stepCost x := by
  induction t with
  | comp f g ihf _ =>
    intro x
    have := ihf (g.eval x)
    simp only [stepCost, eval]
    omega
  | pair f g =>
    intro x
    simp only [stepCost, eval]
    omega
  | lrn g h₀ h₁ k _ _ _ ihk =>
    intro w
    have h1 := length_clampRec_le g.eval h₀.eval h₁.eval k.eval (pairFst w) (pairSnd w)
    have h2 := ihk (pairWords (pairFst w) (pairSnd w))
    have h3 := le_lrnSteps_last g.stepCost h₀.stepCost h₁.stepCost k.stepCost
      (clampRec g.eval h₀.eval h₁.eval k.eval) (pairSnd w) (pairFst w)
    simp only [stepCost, eval]
    omega
  | _ => intro x; simp only [stepCost]; omega

/-! ### Polynomial bound on the cost of a fixed term -/

/-- A cost bound of the shape used by `PolyTime`. -/
def CostBound (c : Word → ℕ) : Prop := ∃ a e, ∀ x, c x ≤ powerBound a e x.length

theorem CostBound.of_polynomialBound {c : Word → ℕ} {B : ℕ → ℕ} (hB : PolynomialBound B)
    (h : ∀ x, c x ≤ B x.length) : CostBound c := by
  obtain ⟨a, e, hB⟩ := hB
  exact ⟨a, e, fun x => (h x).trans (hB _)⟩

theorem base_costBound (f : Word → Word)
    (hf : ∀ x, (f x).length ≤ 1 + x.length + x.length * x.length) :
    CostBound fun x => 1 + x.length + (f x).length :=
  CostBound.of_polynomialBound (B := fun n => 2 + 2 * n + n * n)
    ((((PolynomialBound.constant 2).add ((PolynomialBound.constant 2).mul
      PolynomialBound.identity))).add (PolynomialBound.identity.mul PolynomialBound.identity))
    fun x => by have := hf x; omega

theorem lrnSteps_le {cg ch₀ ch₁ ck : Word → ℕ} {g h₀ h₁ k : Word → Word} {B : ℕ → ℕ} {n : ℕ}
    {y : Word} (hy : y.length ≤ n)
    (hg : cg y ≤ B n)
    (hh₀ : ∀ x, x.length < n → ∀ a, a.length ≤ (k (pairWords x y)).length →
      ch₀ (pairWords x (pairWords y a)) ≤ B n)
    (hh₁ : ∀ x, x.length < n → ∀ a, a.length ≤ (k (pairWords x y)).length →
      ch₁ (pairWords x (pairWords y a)) ≤ B n)
    (hk : ∀ x, x.length ≤ n → ck (pairWords x y) ≤ B n) :
    ∀ x, x.length ≤ n →
      lrnSteps cg ch₀ ch₁ ck (clampRec g h₀ h₁ k) y x ≤ (x.length + 1) * (3 * B n + 1)
  | [], _ => by
    have := hk [] (Nat.zero_le _)
    simp only [lrnSteps, List.length_nil]
    omega
  | b :: x, hx => by
    simp only [List.length_cons] at hx
    have ih := lrnSteps_le (g := g) (h₀ := h₀) (h₁ := h₁) hy hg hh₀ hh₁ hk x (by omega)
    have hF := length_clampRec_le g h₀ h₁ k x y
    have hc : (cond b ch₁ ch₀) (pairWords x (pairWords y (clampRec g h₀ h₁ k y x))) ≤ B n := by
      cases b
      · exact hh₀ x (by omega) _ hF
      · exact hh₁ x (by omega) _ hF
    have hk' := hk (b :: x) (by simp only [List.length_cons]; omega)
    simp only [lrnSteps, List.length_cons]
    nlinarith

/-- **Polynomial cost bound**: for each fixed term `t`, the work of evaluating `t` on `x` is
at most `powerBound a e |x|` for constants `a`, `e` depending on `t`. -/
theorem exists_stepCost_le_powerBound (t : WTerm) : CostBound t.stepCost := by
  induction t with
  | comp f g ihf ihg =>
    obtain ⟨a₁, e₁, hf⟩ := ihf
    obtain ⟨a₂, e₂, hg⟩ := ihg
    refine CostBound.of_polynomialBound (B := fun n => 1 + n + (powerBound a₂ e₂ n +
      powerBound a₁ e₁ (powerBound a₂ e₂ n)))
      ((((PolynomialBound.constant 1).add PolynomialBound.identity).add
        ((PolynomialBound.power a₂ e₂).add
          ((PolynomialBound.power a₁ e₁).comp (PolynomialBound.power a₂ e₂))))) ?_
    intro x
    have h1 := hf (g.eval x)
    have h2 := hg x
    have h3 := powerBound_mono a₁ e₁ ((length_eval_le_stepCost g x).trans h2)
    simp only [stepCost]
    omega
  | pair f g ihf ihg =>
    obtain ⟨a₁, e₁, hf⟩ := ihf
    obtain ⟨a₂, e₂, hg⟩ := ihg
    refine CostBound.of_polynomialBound (B := fun n => 1 + n + 3 * (powerBound a₁ e₁ n +
      powerBound a₂ e₂ n))
      (((PolynomialBound.constant 1).add PolynomialBound.identity).add
        ((PolynomialBound.constant 3).mul
          ((PolynomialBound.power a₁ e₁).add (PolynomialBound.power a₂ e₂)))) ?_
    intro x
    have h1 := hf x
    have h2 := hg x
    have h3 := length_eval_le_stepCost f x
    have h4 := length_eval_le_stepCost g x
    have h5 := length_lt_stepCost g x
    simp only [stepCost, pairWords_length]
    omega
  | lrn g h₀ h₁ k ihg ih₀ ih₁ ihk =>
    obtain ⟨ag, eg, hg⟩ := ihg
    obtain ⟨a₀, e₀, hh₀⟩ := ih₀
    obtain ⟨a₁, e₁, hh₁⟩ := ih₁
    obtain ⟨ak, ek, hk⟩ := ihk
    -- `K n` bounds `k` on pairs of two words of length `≤ n`; `M n` bounds the step inputs.
    let K : ℕ → ℕ := fun n => powerBound ak ek (3 * n + 1)
    let M : ℕ → ℕ := fun n => 4 * n + 2 + K n
    let B : ℕ → ℕ := fun n => powerBound ag eg n + powerBound a₀ e₀ (M n) +
      powerBound a₁ e₁ (M n) + K n
    have hK : PolynomialBound K := (PolynomialBound.power ak ek).comp
      (((PolynomialBound.constant 3).mul PolynomialBound.identity).add
        (PolynomialBound.constant 1))
    have hM : PolynomialBound M :=
      (((PolynomialBound.constant 4).mul PolynomialBound.identity).add
        (PolynomialBound.constant 2)).add hK
    have hB : PolynomialBound B :=
      (((PolynomialBound.power ag eg).add ((PolynomialBound.power a₀ e₀).comp hM)).add
        ((PolynomialBound.power a₁ e₁).comp hM)).add hK
    refine CostBound.of_polynomialBound (B := fun n => 1 + n + (n + 1) * (3 * B n + 1))
      (((PolynomialBound.constant 1).add PolynomialBound.identity).add
        ((PolynomialBound.identity.add (PolynomialBound.constant 1)).mul
          (((PolynomialBound.constant 3).mul hB).add (PolynomialBound.constant 1)))) ?_
    intro w
    simp only [stepCost]
    have hlen := length_pair_le w
    set n := w.length
    set x := pairFst w
    set y := pairSnd w
    have hpk : ∀ u : Word, u.length ≤ n → k.stepCost (pairWords u y) ≤ K n := fun u hu =>
      (hk _).trans (powerBound_mono ak ek (by simp only [pairWords_length]; omega))
    have hstep : ∀ u : Word, u.length < n → ∀ a : Word,
        a.length ≤ (k.eval (pairWords u y)).length →
        (pairWords u (pairWords y a)).length ≤ M n := fun u hu a ha => by
      have := (length_eval_le_stepCost k _).trans (hpk u hu.le)
      simp only [pairWords_length, M]
      omega
    have hL := lrnSteps_le (cg := g.stepCost) (ch₀ := h₀.stepCost) (ch₁ := h₁.stepCost)
      (ck := k.stepCost) (g := g.eval) (h₀ := h₀.eval) (h₁ := h₁.eval) (k := k.eval)
      (B := B) (n := n) (y := y) (by omega)
      (by
        have := (hg y).trans (powerBound_mono ag eg (show y.length ≤ n by omega))
        simp only [B]
        omega)
      (fun u hu a ha => by
        have := (hh₀ _).trans (powerBound_mono a₀ e₀ (hstep u hu a ha))
        simp only [B]
        omega)
      (fun u hu a ha => by
        have := (hh₁ _).trans (powerBound_mono a₁ e₁ (hstep u hu a ha))
        simp only [B]
        omega)
      (fun u hu => by
        have := hpk u hu
        simp only [B]
        omega)
      x (by omega)
    have hx : (x.length + 1) * (3 * B n + 1) ≤ (n + 1) * (3 * B n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  | id =>
    refine base_costBound _ fun x => ?_
    simp only [eval]
    nlinarith
  | nil =>
    refine base_costBound _ fun x => ?_
    simp only [eval, List.length_nil]
    omega
  | cons b =>
    refine base_costBound _ fun x => ?_
    simp only [eval, List.length_cons]
    nlinarith
  | fst =>
    refine base_costBound _ fun x => ?_
    have := length_pair_le x
    simp only [eval]
    nlinarith
  | snd =>
    refine base_costBound _ fun x => ?_
    have := length_pair_le x
    simp only [eval]
    nlinarith
  | smash =>
    refine base_costBound _ fun x => ?_
    have := length_pair_le x
    have := Nat.mul_le_mul (show (pairFst x).length ≤ x.length by omega)
      (show (pairSnd x).length ≤ x.length by omega)
    simp only [eval, CobhamFP.smash, List.length_replicate]
    omega

end WTerm

end PNP.Machine.CobhamFP
end

/-! ## Source file `CobhamLean/Machine/SafeRec.lean` (module `CobhamLean.Machine.SafeRec`). -/

section
/-!
# Bellantoni–Cook safe recursion inside Cobham's class

A two-tier term language for Bellantoni–Cook safe recursion, its evaluator, the Bellantoni–Cook bounding lemma, and the translation into `Cobham`
with no length hypothesis.

* `SafeTerm n s`: terms with `n` normal and `s` safe arguments, with constructors
  `zero : (0;0)`, `s0, s1, p : (0;1)`, `cnd : (0;4)` (`headCase`),
  `proj n s i : (n;s)` (normal arguments first), `scomp h rs ts` (each `rs j : (n;0)`, each
  `ts j : (n;s)`, `h : (k;l)`), and `srec g h₀ h₁ : (n+1;s)` for `g : (n;s)`,
  `h_b : (n+1;s+1)`, with `f([], x̄; ȳ) = g(x̄; ȳ)` and
  `f(b :: y, x̄; ȳ) = h_b(y, x̄; ȳ, f(y, x̄; ȳ))` (the recursion value is the last safe argument).
* `length_eval_le` (**bounding lemma**): `|t(x̄; ȳ)| ≤ C (Σ |xᵢ| + 1) ^ D + max |yⱼ|`.
* `cobham_eval_comp`: substituting Cobham functions for all arguments gives a Cobham function;
  each `srec` becomes one `Cobham.lrn` whose bound `padW` (built from `smash`) is supplied by
  the bounding lemma, so no side condition is left as a hypothesis.
* `safe_to_cobham : Cobham (evalW t)`, where `evalW` decodes the packed argument tuple
  (`encTuple`: `[]`, `a₀`, or `pairWords a₀ (rest)`), and
  `exists_cobham_eval`.
* The examples `unaryLen` and `append`, with `cobham_unaryLen` and
  `cobham_append`.

Reference: S. Bellantoni and S. Cook, *A new recursion-theoretic characterization of the
polytime functions*, Computational Complexity 2 (1992). S. Heraud and D. Nowak, *A formalization of
polytime functions*, ITP 2011, formalize both characterizations in Coq and prove them equal.
-/

namespace PNP.Machine.CobhamFP.SafeRec
open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith


/-! ### Length bookkeeping -/

/-- Total length of the normal arguments. -/
def sumLen {n : ℕ} (xs : Fin n → Word) : ℕ := ∑ i, (xs i).length

/-- Largest length of a safe argument (`0` when there is none). -/
def maxLen {s : ℕ} (ys : Fin s → Word) : ℕ := Finset.univ.sup fun j => (ys j).length

/-- The polynomial bound `C (N + 1) ^ D`. -/
def bnd (C D N : ℕ) : ℕ := C * (N + 1) ^ D

theorem le_maxLen {s : ℕ} (ys : Fin s → Word) (j : Fin s) : (ys j).length ≤ maxLen ys :=
  Finset.le_sup (f := fun j => (ys j).length) (Finset.mem_univ j)

theorem maxLen_le {s : ℕ} {ys : Fin s → Word} {M : ℕ} (h : ∀ j, (ys j).length ≤ M) :
    maxLen ys ≤ M :=
  Finset.sup_le fun j _ => h j

theorem le_sumLen {n : ℕ} (xs : Fin n → Word) (i : Fin n) : (xs i).length ≤ sumLen xs :=
  Finset.single_le_sum (f := fun i => (xs i).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

theorem sumLen_cons {n : ℕ} (y : Word) (xs : Fin n → Word) :
    sumLen (Fin.cons y xs : Fin (n + 1) → Word) = y.length + sumLen xs := by
  simp [sumLen, Fin.sum_univ_succ]

theorem sumLen_succ {n : ℕ} (xs : Fin (n + 1) → Word) :
    sumLen xs = (xs 0).length + sumLen (Fin.tail xs) := by
  simp [sumLen, Fin.sum_univ_succ, Fin.tail]

theorem maxLen_snoc_le {s : ℕ} (ys : Fin s → Word) (a : Word) :
    maxLen (Fin.snoc ys a : Fin (s + 1) → Word) ≤ max (maxLen ys) a.length := by
  apply maxLen_le
  intro j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp
  · simp only [Fin.snoc_castSucc]
    exact le_max_of_le_left (le_maxLen ys j)

theorem bnd_mono {C D N M : ℕ} (h : N ≤ M) : bnd C D N ≤ bnd C D M :=
  Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) D)

theorem bnd_mono_right {C D D' N : ℕ} (h : D ≤ D') : bnd C D N ≤ bnd C D' N :=
  Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) h)

theorem bnd_mono_left {C C' D N : ℕ} (h : C ≤ C') : bnd C D N ≤ bnd C' D N :=
  Nat.mul_le_mul_right _ h

theorem bnd_add (C₁ D₁ C₂ D₂ N : ℕ) :
    bnd C₁ D₁ N + bnd C₂ D₂ N ≤ bnd (C₁ + C₂) (max D₁ D₂) N := by
  have h1 := bnd_mono_right (C := C₁) (N := N) (le_max_left D₁ D₂)
  have h2 := bnd_mono_right (C := C₂) (N := N) (le_max_right D₁ D₂)
  simp only [bnd, Nat.add_mul] at *
  omega

theorem one_le_pow_succ (N D : ℕ) : 1 ≤ (N + 1) ^ D := Nat.one_le_pow _ _ (by omega)

theorem bnd_comp (C₁ D₁ C₂ D₂ N : ℕ) :
    bnd C₁ D₁ (bnd C₂ D₂ N) ≤ bnd (C₁ * (C₂ + 1) ^ D₁) (D₂ * D₁) N := by
  have h : bnd C₂ D₂ N + 1 ≤ (C₂ + 1) * (N + 1) ^ D₂ := by
    have := one_le_pow_succ N D₂
    simp only [bnd, Nat.add_mul, Nat.one_mul]
    omega
  simp only [bnd]
  calc C₁ * (C₂ * (N + 1) ^ D₂ + 1) ^ D₁ ≤ C₁ * ((C₂ + 1) * (N + 1) ^ D₂) ^ D₁ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = C₁ * (C₂ + 1) ^ D₁ * (N + 1) ^ (D₂ * D₁) := by rw [mul_pow, ← pow_mul]; ring

theorem mul_bnd_le (C D N : ℕ) : N * bnd C D N ≤ bnd C (D + 1) N := by
  simp only [bnd, pow_succ]
  nlinarith [Nat.zero_le (C * (N + 1) ^ D)]

theorem le_bnd_one (N : ℕ) : N ≤ bnd 1 1 N := by simp [bnd]

theorem sum_bnd_le {k : ℕ} (C D : Fin k → ℕ) (N : ℕ) :
    ∑ j, bnd (C j) (D j) N ≤ bnd (∑ j, C j) (Finset.univ.sup D) N := by
  simp only [bnd, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ j)))

theorem bnd_le_sum {k : ℕ} (C D : Fin k → ℕ) (N : ℕ) (j : Fin k) :
    bnd (C j) (D j) N ≤ bnd (∑ j, C j) (Finset.univ.sup D) N :=
  le_trans (Finset.single_le_sum (f := fun j => bnd (C j) (D j) N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (sum_bnd_le C D N)

/-! ### The Bellantoni–Cook bounding lemma -/

theorem length_srecFold_le (G : Word) (H : Bool → Word → Word → Word) (Bg M : ℕ)
    (q : ℕ → ℕ) (hq : Monotone q) (hG : G.length ≤ Bg + M)
    (hH : ∀ b y acc, (H b y acc).length ≤ q y.length + max M acc.length) :
    ∀ y, (srecFold G H y).length ≤ Bg + y.length * q y.length + M
  | [] => by simpa [srecFold] using hG
  | b :: y => by
    have ih := length_srecFold_le G H Bg M q hq hG hH y
    have h1 := hH b y (srecFold G H y)
    have h2 : q y.length ≤ q (y.length + 1) := hq (by omega)
    have h3 : y.length * q y.length ≤ y.length * q (y.length + 1) := Nat.mul_le_mul_left _ h2
    simp only [srecFold, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **Bellantoni–Cook bounding lemma.** For every safe term `t` there are `C, D` with
`|t(x̄; ȳ)| ≤ C (Σ |xᵢ| + 1) ^ D + max |yⱼ|`. -/
theorem length_eval_le : ∀ {n s : ℕ} (t : SafeTerm n s), ∃ C D : ℕ,
    ∀ xs ys, (eval t xs ys).length ≤ bnd C D (sumLen xs) + maxLen ys
  | _, _, .zero => ⟨0, 0, fun _ _ => by simp [eval]⟩
  | _, _, .s0 => ⟨1, 0, fun _ ys => by
      have := le_maxLen ys 0
      simp [eval, bnd]; omega⟩
  | _, _, .s1 => ⟨1, 0, fun _ ys => by
      have := le_maxLen ys 0
      simp [eval, bnd]; omega⟩
  | _, _, .p => ⟨0, 0, fun _ ys => by
      have := le_maxLen ys 0
      simp [eval, bnd]; omega⟩
  | _, _, .cnd => ⟨0, 0, fun _ ys => by
      have h1 := le_maxLen ys 1
      have h2 := le_maxLen ys 2
      have h3 := le_maxLen ys 3
      simp only [eval, bnd, Nat.zero_mul, Nat.zero_add]
      rcases ys 0 with _ | ⟨_ | _, _⟩ <;> simp [headCase] <;> assumption⟩
  | _, _, .proj n s i => ⟨1, 1, fun xs ys => by
      simp only [eval, bnd, Nat.one_mul, pow_one]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; have := le_sumLen xs i; omega
      · rw [Fin.append_right]; have := le_maxLen ys j; omega⟩
  | _, _, .scomp h rs ts => by
      obtain ⟨Ch, Dh, hh⟩ := length_eval_le h
      choose Cr Dr hr using fun j => length_eval_le (rs j)
      choose Ct Dt ht using fun j => length_eval_le (ts j)
      refine ⟨Ch * ((∑ j, Cr j) + 1) ^ Dh + ∑ j, Ct j,
        max (Finset.univ.sup Dr * Dh) (Finset.univ.sup Dt), fun xs ys => ?_⟩
      have hA : sumLen (fun j => eval (rs j) xs Fin.elim0) ≤
          bnd (∑ j, Cr j) (Finset.univ.sup Dr) (sumLen xs) := by
        refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_bnd_le Cr Dr (sumLen xs))
        show (eval (rs j) xs Fin.elim0).length ≤ _
        have := hr j xs Fin.elim0
        have h0 : maxLen (Fin.elim0 : Fin 0 → Word) = 0 := by simp [maxLen]
        omega
      have hB : maxLen (fun j => eval (ts j) xs ys) ≤
          bnd (∑ j, Ct j) (Finset.univ.sup Dt) (sumLen xs) + maxLen ys :=
        maxLen_le fun j => le_trans (ht j xs ys)
          (Nat.add_le_add_right (bnd_le_sum Ct Dt (sumLen xs) j) _)
      have h1 := hh (fun j => eval (rs j) xs Fin.elim0) (fun j => eval (ts j) xs ys)
      have h2 := bnd_mono (C := Ch) (D := Dh) hA
      have h3 := bnd_comp Ch Dh (∑ j, Cr j) (Finset.univ.sup Dr) (sumLen xs)
      have h4 := bnd_add (Ch * ((∑ j, Cr j) + 1) ^ Dh) (Finset.univ.sup Dr * Dh)
        (∑ j, Ct j) (Finset.univ.sup Dt) (sumLen xs)
      simp only [eval]
      omega
  | _, _, .srec g h₀ h₁ => by
      obtain ⟨Cg, Dg, hg⟩ := length_eval_le g
      obtain ⟨C₀, D₀, h0⟩ := length_eval_le h₀
      obtain ⟨C₁, D₁, h1⟩ := length_eval_le h₁
      refine ⟨Cg + (C₀ + C₁), max Dg (max D₀ D₁ + 1), fun xs ys => ?_⟩
      have key := length_srecFold_le (eval g (Fin.tail xs) ys)
        (fun b y acc => bif b then eval h₁ (Fin.cons y (Fin.tail xs)) (Fin.snoc ys acc)
          else eval h₀ (Fin.cons y (Fin.tail xs)) (Fin.snoc ys acc))
        (bnd Cg Dg (sumLen (Fin.tail xs))) (maxLen ys) (fun m => bnd (C₀ + C₁) (max D₀ D₁) (m + sumLen (Fin.tail xs)))
        (fun a b hab => bnd_mono (by omega)) (hg _ _) (fun b y acc => by
          have hs := maxLen_snoc_le ys acc
          have hc := sumLen_cons y (Fin.tail xs)
          have e0 := bnd_add C₀ D₀ C₁ D₁ (y.length + sumLen (Fin.tail xs))
          have e1 := bnd_mono_right (C := C₀) (N := y.length + sumLen (Fin.tail xs)) (le_max_left D₀ D₁)
          have e2 := bnd_mono_right (C := C₁) (N := y.length + sumLen (Fin.tail xs)) (le_max_right D₀ D₁)
          cases b
          · have := h0 (Fin.cons y (Fin.tail xs)) (Fin.snoc ys acc)
            simp only [Bool.cond_false]
            rw [hc] at this
            simp only [bnd, Nat.add_mul] at *
            omega
          · have := h1 (Fin.cons y (Fin.tail xs)) (Fin.snoc ys acc)
            simp only [Bool.cond_true]
            rw [hc] at this
            simp only [bnd, Nat.add_mul] at *
            omega) (xs 0)
      have hN := sumLen_succ xs
      have f1 := bnd_mono (C := Cg) (D := Dg) (show sumLen (Fin.tail xs) ≤ sumLen xs by omega)
      have f2 := bnd_mono (C := C₀ + C₁) (D := max D₀ D₁)
        (show (xs 0).length + sumLen (Fin.tail xs) ≤ sumLen xs by omega)
      have f3 : (xs 0).length * bnd (C₀ + C₁) (max D₀ D₁) ((xs 0).length + sumLen (Fin.tail xs)) ≤
          sumLen xs * bnd (C₀ + C₁) (max D₀ D₁) (sumLen xs) :=
        Nat.mul_le_mul (by omega) f2
      have f4 := mul_bnd_le (C₀ + C₁) (max D₀ D₁) (sumLen xs)
      have f5 := bnd_add Cg Dg (C₀ + C₁) (max D₀ D₁ + 1) (sumLen xs)
      simp only [eval]
      omega

/-! ### Lengths of Cobham functions and a padding function -/

/-- Cobham functions have polynomially bounded length (through `polyTime_of_cobham`). -/
theorem length_le_bnd_of_cobham {f : Word → Word} (hf : Cobham f) :
    ∃ C D, ∀ w, (f w).length ≤ bnd C D w.length := by
  obtain ⟨c, e, h⟩ := PolyTime.length_le (polyTime_of_cobham hf)
  refine ⟨1 + 2 * c, max 1 e, fun w => ?_⟩
  have h1 := h w
  rw [powerBound_eq] at h1
  have h2 := bnd_add 1 1 (2 * c) e w.length
  have h3 := le_bnd_one w.length
  have h4 : 2 * (c * (w.length + 1) ^ e) = bnd (2 * c) e w.length := by simp only [bnd]; ring
  omega

theorem family_length_le_bnd {k : ℕ} {A : Fin k → Word → Word} (hA : ∀ i, Cobham (A i)) :
    ∃ C D, ∀ i w, (A i w).length ≤ bnd C D w.length := by
  choose C D h using fun i => length_le_bnd_of_cobham (hA i)
  exact ⟨∑ i, C i, Finset.univ.sup D, fun i w => le_trans (h i w) (bnd_le_sum C D _ i)⟩

/-- A padding function of length at least `C (|w| + 1) ^ D`, built from `smash`. -/
def padW (C D : ℕ) (w : Word) : Word := rep C (pairWords (pw D w) [])

theorem cobham_padW (C D : ℕ) : Cobham (padW C D) :=
  (Cobham.comp (cobham_rep C) (Cobham.pair (cobham_pw D) Cobham.nil)).congr fun _ => rfl

theorem bnd_le_length_padW (C D : ℕ) (w : Word) : bnd C D w.length ≤ (padW C D w).length := by
  have := length_rep (pw D w) [] C
  rw [length_pw] at this
  simp only [bnd, padW, List.length_nil, Nat.add_zero] at *
  exact this

/-! ### Translation into Cobham's class -/

/-- **Safe recursion lands in Cobham's class.** Substituting Cobham functions for the normal
and safe arguments of a safe term gives a Cobham function. No length hypothesis is needed: the
side condition of every `Cobham.lrn` comes from `length_eval_le`. -/
theorem cobham_eval_comp : ∀ {n s : ℕ} (t : SafeTerm n s) (A : Fin n → Word → Word)
    (B : Fin s → Word → Word), (∀ i, Cobham (A i)) → (∀ j, Cobham (B j)) →
    Cobham (fun w => eval t (fun i => A i w) (fun j => B j w))
  | _, _, .zero, _, _, _, _ => Cobham.nil.congr fun _ => by simp [eval]
  | _, _, .s0, _, _, _, hB => (Cobham.comp (Cobham.cons false) (hB 0)).congr fun _ => by simp [eval]
  | _, _, .s1, _, _, _, hB => (Cobham.comp (Cobham.cons true) (hB 0)).congr fun _ => by simp [eval]
  | _, _, .p, _, _, _, hB => (Cobham.comp cobham_tail (hB 0)).congr fun _ => by simp [eval]
  | _, _, .cnd, _, _, _, hB =>
      (cobham_headCase (hB 0) (hB 1) (hB 2) (hB 3)).congr fun _ => by simp [eval]
  | _, _, .proj n s i, _, _, hA, hB => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · exact (hA i).congr fun w => by simp [eval]
      · exact (hB j).congr fun w => by simp [eval]
  | _, _, .scomp h rs ts, A, B, hA, hB => by
      have hr : ∀ j, Cobham (fun w => eval (rs j) (fun i => A i w) Fin.elim0) := fun j =>
        (cobham_eval_comp (rs j) A (fun j => j.elim0) hA (fun j => j.elim0)).congr fun w => by
          congr 1
          funext j
          exact j.elim0
      exact (cobham_eval_comp h _ _ hr fun j => cobham_eval_comp (ts j) A B hA hB).congr
        fun _ => rfl
  | n + 1, s, .srec g h₀ h₁, A, B, hA, hB => by
      obtain ⟨Ct, Dt, ht⟩ := length_eval_le (SafeTerm.srec g h₀ h₁)
      obtain ⟨Ca, Da, hAl⟩ := family_length_le_bnd hA
      obtain ⟨Cb, Db, hBl⟩ := family_length_le_bnd hB
      set C₂ := 1 + n * Ca
      set D₂ := max 1 Da
      set C₄ := Ct * (C₂ + 1) ^ Dt + Cb
      set D₄ := max (D₂ * Dt) Db
      let G : Word → Word := fun par => eval g (fun i => A i.succ par) (fun j => B j par)
      let Ah : Fin (n + 1) → Word → Word := fun i st =>
        (Fin.cons (pairFst st) (fun i => A i.succ (pairFst (pairSnd st))) : Fin (n + 1) → Word) i
      let Bh : Fin (s + 1) → Word → Word := fun j st =>
        (Fin.snoc (fun j => B j (pairFst (pairSnd st))) (pairSnd (pairSnd st)) :
          Fin (s + 1) → Word) j
      have hAh : ∀ i, Cobham (Ah i) := by
        intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact Cobham.fst.congr fun st => by simp [Ah]
        · exact (Cobham.comp (hA i.succ) (Cobham.comp Cobham.fst Cobham.snd)).congr
            fun st => by simp [Ah]
      have hBh : ∀ j, Cobham (Bh j) := by
        intro j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · exact (Cobham.comp Cobham.snd Cobham.snd).congr fun st => by simp [Bh]
        · exact (Cobham.comp (hB j) (Cobham.comp Cobham.fst Cobham.snd)).congr
            fun st => by simp [Bh]
      let H₀ : Word → Word := fun st => eval h₀ (fun i => Ah i st) (fun j => Bh j st)
      let H₁ : Word → Word := fun st => eval h₁ (fun i => Ah i st) (fun j => Bh j st)
      have hG : Cobham G := cobham_eval_comp g _ _ (fun i => hA i.succ) hB
      have hH₀ : Cobham H₀ := cobham_eval_comp h₀ Ah Bh hAh hBh
      have hH₁ : Cobham H₁ := cobham_eval_comp h₁ Ah Bh hAh hBh
      have hrec : ∀ par x, recNotation G H₀ H₁ par x =
          eval (SafeTerm.srec g h₀ h₁) (Fin.cons x (fun i => A i.succ par)) (fun j => B j par) := by
        intro par x
        induction x with
        | nil => rfl
        | cons b x ih =>
          cases b
          · simp only [recNotation, ih]
            simp only [H₀, Ah, Bh, pairFst_pairWords, pairSnd_pairWords]
            rfl
          · simp only [recNotation, ih]
            simp only [H₁, Ah, Bh, pairFst_pairWords, pairSnd_pairWords]
            rfl
      have hbound : ∀ x y, (recNotation G H₀ H₁ y x).length ≤
          (padW C₄ D₄ (pairWords x y)).length := by
        intro x y
        rw [hrec]
        refine le_trans (ht _ _) (le_trans ?_ (bnd_le_length_padW C₄ D₄ _))
        have hxL : x.length ≤ (pairWords x y).length := by have := pairWords_length x y; omega
        have hyL : y.length ≤ (pairWords x y).length := by have := pairWords_length x y; omega
        have hs : sumLen (fun i => A i.succ y) ≤ n * bnd Ca Da (pairWords x y).length := by
          calc sumLen (fun i => A i.succ y) ≤ ∑ _i : Fin n, bnd Ca Da (pairWords x y).length :=
                Finset.sum_le_sum fun i _ => le_trans (hAl i.succ y) (bnd_mono hyL)
            _ = n * bnd Ca Da (pairWords x y).length := by simp
        have hS : sumLen (Fin.cons x (fun i => A i.succ y) : Fin (n + 1) → Word) ≤ bnd C₂ D₂ (pairWords x y).length := by
          rw [sumLen_cons]
          have e1 : bnd 1 1 (pairWords x y).length + bnd (n * Ca) Da (pairWords x y).length ≤ bnd C₂ D₂ (pairWords x y).length := bnd_add 1 1 (n * Ca) Da (pairWords x y).length
          have e2 : n * bnd Ca Da (pairWords x y).length = bnd (n * Ca) Da (pairWords x y).length := by simp only [bnd]; ring
          have e3 := le_bnd_one (pairWords x y).length
          omega
        have hM : maxLen (fun j => B j y) ≤ bnd Cb Db (pairWords x y).length :=
          maxLen_le fun j => le_trans (hBl j y) (bnd_mono hyL)
        have f1 := bnd_mono (C := Ct) (D := Dt) hS
        have f2 : bnd Ct Dt (bnd C₂ D₂ (pairWords x y).length) ≤ bnd (Ct * (C₂ + 1) ^ Dt) (D₂ * Dt) (pairWords x y).length :=
          bnd_comp Ct Dt C₂ D₂ (pairWords x y).length
        have f3 : bnd (Ct * (C₂ + 1) ^ Dt) (D₂ * Dt) (pairWords x y).length + bnd Cb Db (pairWords x y).length ≤ bnd C₄ D₄ (pairWords x y).length :=
          bnd_add (Ct * (C₂ + 1) ^ Dt) (D₂ * Dt) Cb Db (pairWords x y).length
        omega
      have hL := Cobham.lrn hG hH₀ hH₁ (cobham_padW C₄ D₄) hbound
      exact (Cobham.comp hL (Cobham.pair (hA 0) Cobham.id)).congr fun w => by
        simp only [pairFst_pairWords, pairSnd_pairWords]
        rw [hrec]
        congr 1
        funext i
        refine Fin.cases rfl (fun i => rfl) i

/-! ### Tupled inputs, as in the exporter -/

/-- Arguments `a₀, …, a_{m-1}` as one word: `[]`, `a₀`, or `pairWords a₀ (encTuple rest)`. -/
def encTuple : {m : ℕ} → (Fin m → Word) → Word
  | 0, _ => []
  | 1, a => a 0
  | _ + 2, a => pairWords (a 0) (encTuple (Fin.tail a))

theorem cobham_decArg : ∀ (m : ℕ) (i : Fin m), Cobham (decArg m i)
  | 1, _ => Cobham.id
  | _ + 2, ⟨0, _⟩ => Cobham.fst
  | m + 2, ⟨i + 1, h⟩ => (Cobham.comp (cobham_decArg (m + 1) ⟨i, by omega⟩) Cobham.snd).congr
      fun _ => rfl

theorem decArg_encTuple : ∀ (m : ℕ) (a : Fin m → Word) (i : Fin m), decArg m i (encTuple a) = a i
  | 1, a, i => by rw [Fin.fin_one_eq_zero i]; rfl
  | _ + 2, a, ⟨0, _⟩ => by simp [decArg, encTuple]
  | m + 2, a, ⟨i + 1, h⟩ => by
      simp only [decArg, encTuple, pairSnd_pairWords]
      rw [decArg_encTuple (m + 1) (Fin.tail a) ⟨i, by omega⟩]
      rfl

/-- **Safe-to-Cobham translation, no bound hypotheses.** -/
theorem safe_to_cobham {n s : ℕ} (t : SafeTerm n s) : Cobham (evalW t) :=
  cobham_eval_comp t _ _ (fun _ => cobham_decArg _ _) (fun _ => cobham_decArg _ _)

theorem evalW_encTuple {n s : ℕ} (t : SafeTerm n s) (xs : Fin n → Word) (ys : Fin s → Word) :
    evalW t (encTuple (Fin.append xs ys)) = eval t xs ys := by
  simp only [evalW, decArg_encTuple, Fin.append_left, Fin.append_right]

/-- On tupled inputs, every safe term computes a Cobham function. -/
theorem exists_cobham_eval {n s : ℕ} (t : SafeTerm n s) :
    ∃ f, Cobham f ∧ ∀ xs ys, f (encTuple (Fin.append xs ys)) = eval t xs ys :=
  ⟨evalW t, safe_to_cobham t, evalW_encTuple t⟩

/-! ### The exporter's two examples -/

theorem srecFold_eq_append (G : Word) {H : Bool → Word → Word → Word}
    (hH : ∀ b y acc, H b y acc = b :: acc) : ∀ x, srecFold G H x = x ++ G
  | [] => rfl
  | b :: x => by simp [srecFold, hH, srecFold_eq_append G hH x]

theorem srecFold_eq_replicate (G : Word) {H : Bool → Word → Word → Word}
    (hH : ∀ b y acc, H b y acc = true :: acc) :
    ∀ x, srecFold G H x = List.replicate x.length true ++ G
  | [] => rfl
  | b :: x => by simp [srecFold, hH, srecFold_eq_replicate G hH x, List.replicate_succ]

/-- `unary_len : (1;0)`, the term `(srec (scomp 0 0 zero () ()) (scomp 1 1 s1 ()
((proj 1 1 1))) (scomp 1 1 s1 () ((proj 1 1 1))))`. -/
def unaryLen : SafeTerm 1 0 :=
  .srec (.scomp .zero Fin.elim0 Fin.elim0)
    (.scomp .s1 Fin.elim0 fun _ => .proj 1 1 1) (.scomp .s1 Fin.elim0 fun _ => .proj 1 1 1)

/-- `append : (2;0)`, the term `(srec (proj 1 0 0) (scomp 2 1 s0 () ((proj 2 1 2)))
(scomp 2 1 s1 () ((proj 2 1 2))))`. -/
def append : SafeTerm 2 0 :=
  .srec (.proj 1 0 0) (.scomp .s0 Fin.elim0 fun _ => .proj 2 1 2)
    (.scomp .s1 Fin.elim0 fun _ => .proj 2 1 2)

theorem evalW_unaryLen (w : Word) : evalW unaryLen w = List.replicate w.length true := by
  show srecFold [] _ w = _
  rw [srecFold_eq_replicate, List.append_nil]
  intro b y acc
  cases b <;> rfl

theorem evalW_append (w : Word) : evalW append w = pairFst w ++ pairSnd w := by
  show srecFold (pairSnd w) _ (pairFst w) = _
  rw [srecFold_eq_append]
  intro b y acc
  cases b <;> rfl

/-- Unary length is in Cobham's class, through the exported term, with no bound hypothesis. -/
theorem cobham_unaryLen : Cobham (fun w => List.replicate w.length true) :=
  (safe_to_cobham unaryLen).congr evalW_unaryLen

/-- `pairWords x a ↦ x ++ a` is in Cobham's class, through the exported term, with no bound
hypothesis. -/
theorem cobham_append : Cobham (fun w => pairFst w ++ pairSnd w) :=
  (safe_to_cobham append).congr evalW_append

end PNP.Machine.CobhamFP.SafeRec
end

/-! ## Source file `CobhamLean/Machine/Universal/Code.lean` (module `CobhamLean.Machine.Universal.Code`). -/

section
/-!
# Reading prefix codes of Cobham programs

The prefix code `WTerm.encode` writes a four-bit tag per node, children in order. This file
gives word functions in Cobham's class that read such codes.

* `WTerm.tag`, `WTerm.children`, `codes`, and `encode_eq_tag_append`:
  `t.encode = t.tag ++ codes t.children`.
* `scanStep`: one round of a counter scan. The state `scanFrom k w` holds a unary count `k` of
  terms still to be read and the unread word `w`; a round reads one tag and replaces the count
  `k` by `k - 1 + arity`. A count `0`, or an unknown tag, is a fixed point.
* `skipCode w`: the rest of `w` after its first complete term, with `skipCode_encode_append`,
  and `headCode w`, the first term's code, with `headCode_encode_append`.
* `isCodeBit c`: `[true]` iff the scan of `c` from count one reads the whole word and ends at
  count zero. `isCodeBit_eq_true_iff : isCodeBit c = [true] ↔ ∃ t, c = t.encode`.
* `decodeAux_sound` and `decode_eq_some_iff : decode c = some t ↔ c = t.encode`.
* All of these word functions are in Cobham's class, hence `PolyTime`.
-/

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith PNP.Machine.Loops

namespace Universal

theorem iterate_add (f : Word → Word) : ∀ (m n : ℕ) (x : Word),
    iterate f (m + n) x = iterate f n (iterate f m x)
  | 0, n, x => by simp
  | m + 1, n, x => by
    rw [Nat.add_right_comm]
    exact iterate_add f m n (f x)

theorem iterate_succ (f : Word → Word) (n : ℕ) (x : Word) :
    iterate f (n + 1) x = iterate f n (f x) := rfl

end Universal

open Universal

namespace WTerm

/-- The four tag bits of a node. -/
def tag : WTerm → Word
  | id => [false, false, false, false]
  | nil => [false, false, false, true]
  | cons false => [false, false, true, false]
  | cons true => [false, false, true, true]
  | fst => [false, true, false, false]
  | snd => [false, true, false, true]
  | smash => [false, true, true, false]
  | comp _ _ => [false, true, true, true]
  | pair _ _ => [true, false, false, false]
  | lrn _ _ _ _ => [true, false, false, true]

/-- The children of a node, in code order. -/
def children : WTerm → List WTerm
  | comp f g => [f, g]
  | pair f g => [f, g]
  | lrn g h₀ h₁ k => [g, h₀, h₁, k]
  | _ => []

/-- Replace the children of a node (unchanged if the number does not fit). -/
def withChildren : WTerm → List WTerm → WTerm
  | comp _ _, [f, g] => comp f g
  | pair _ _, [f, g] => pair f g
  | lrn _ _ _ _, [g, h₀, h₁, k] => lrn g h₀ h₁ k
  | t, _ => t

theorem length_tag (t : WTerm) : t.tag.length = 4 := by
  rcases t with _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ <;> rfl

end WTerm

/-- Concatenated codes of a list of terms. -/
def codes : List WTerm → Word
  | [] => []
  | t :: ts => t.encode ++ codes ts

/-- Total number of nodes of a list of terms. -/
def sizes : List WTerm → ℕ
  | [] => 0
  | t :: ts => t.size + sizes ts

namespace WTerm

theorem encode_eq_tag_append (t : WTerm) : t.encode = t.tag ++ codes t.children := by
  rcases t with _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ <;>
    simp [encode, tag, children, codes]

theorem size_eq_sizes_children (t : WTerm) : t.size = sizes t.children + 1 := by
  rcases t with _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ <;>
    simp [size, children, sizes]; omega

theorem encode_withChildren (t : WTerm) (cs : List WTerm)
    (h : cs.length = t.children.length) :
    (t.withChildren cs).encode = t.tag ++ codes cs := by
  rcases t with _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ <;>
    simp only [children, List.length_nil, List.length_cons, List.length_eq_zero_iff] at h
  all_goals first
    | (subst h; simp [withChildren, encode, tag, codes])
    | skip
  · rcases cs with _ | ⟨f, _ | ⟨g, _ | ⟨_, _⟩⟩⟩ <;> simp at h
    simp [withChildren, encode, tag, codes]
  · rcases cs with _ | ⟨f, _ | ⟨g, _ | ⟨_, _⟩⟩⟩ <;> simp at h
    simp [withChildren, encode, tag, codes]
  · rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at h
    simp [withChildren, encode, tag, codes]

end WTerm

theorem codes_append (as bs : List WTerm) : codes (as ++ bs) = codes as ++ codes bs := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [codes, ih]

/-! ### The counter scan -/

/-- One node of each kind; their tags are the valid tags. -/
def templates : List WTerm :=
  [.id, .nil, .cons false, .cons true, .fst, .snd, .smash, .comp .id .id, .pair .id .id,
    .lrn .id .id .id .id]

theorem mem_templates_tag (t : WTerm) :
    ∃ t₀ ∈ templates, t₀.tag = t.tag ∧ t₀.children.length = t.children.length := by
  rcases t with _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | _
  · exact ⟨.id, by simp [templates], rfl, rfl⟩
  · exact ⟨.nil, by simp [templates], rfl, rfl⟩
  · exact ⟨.cons false, by simp [templates], rfl, rfl⟩
  · exact ⟨.cons true, by simp [templates], rfl, rfl⟩
  · exact ⟨.fst, by simp [templates], rfl, rfl⟩
  · exact ⟨.snd, by simp [templates], rfl, rfl⟩
  · exact ⟨.smash, by simp [templates], rfl, rfl⟩
  · exact ⟨.comp .id .id, by simp [templates], rfl, rfl⟩
  · exact ⟨.pair .id .id, by simp [templates], rfl, rfl⟩
  · exact ⟨.lrn .id .id .id .id, by simp [templates], rfl, rfl⟩

theorem templates_children_le {t₀ : WTerm} (h : t₀ ∈ templates) : t₀.children.length ≤ 4 := by
  simp only [templates, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [WTerm.children]

theorem templates_tag_inj {t₀ t₁ : WTerm} (h₀ : t₀ ∈ templates) (h₁ : t₁ ∈ templates)
    (h : t₀.tag = t₁.tag) : t₀.children.length = t₁.children.length := by
  simp only [templates, List.mem_cons, List.not_mem_nil, or_false] at h₀ h₁
  rcases h₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases h₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [WTerm.tag]

/-- Scan state: a unary count of terms still to be read, and the unread word. -/
def scanFrom (k : ℕ) (w : Word) : Word := pairWords (List.replicate k true) w

/-- Read one tag of arity `a`. -/
def scanBody (a : ℕ) (s : Word) : Word :=
  pairWords (List.replicate a true ++ (pairFst s).tail) ((pairSnd s).drop 4)

/-- The case table of the scan, one entry per valid tag. -/
def scanTable : List (Word × (Word → Word)) :=
  templates.map fun t₀ => (t₀.tag, scanBody t₀.children.length)

/-- One round of the scan. -/
def scanStep (s : Word) : Word :=
  if pairFst s = [] then s else caseOn (fun s => (pairSnd s).take 4) (fun s => s) scanTable s

theorem caseOn_cases {κ d : Word → Word} {x : Word} : ∀ L : List (Word × (Word → Word)),
    caseOn κ d L x = d x ∨ ∃ e ∈ L, e.1 = κ x ∧ caseOn κ d L x = e.2 x
  | [] => Or.inl rfl
  | e :: L => by
    simp only [caseOn]
    split_ifs with h
    · exact Or.inr ⟨e, by simp, h.symm, rfl⟩
    · rcases caseOn_cases (κ := κ) (d := d) (x := x) L with h' | ⟨e', he', h1, h2⟩
      · exact Or.inl h'
      · exact Or.inr ⟨e', by simp [he'], h1, h2⟩

theorem scanStep_zero (w : Word) : scanStep (scanFrom 0 w) = scanFrom 0 w := by
  simp [scanStep, scanFrom]

theorem iterate_scanStep_zero (w : Word) (n : ℕ) :
    iterate scanStep n (scanFrom 0 w) = scanFrom 0 w :=
  iterate_fixed (scanStep_zero w) n

theorem scanStep_encode (t : WTerm) (k : ℕ) (r : Word) :
    scanStep (scanFrom (k + 1) (t.encode ++ r)) =
      scanFrom (t.children.length + k) (codes t.children ++ r) := by
  obtain ⟨t₀, ht₀, htag, hlen⟩ := mem_templates_tag t
  have hkey : ((t.encode ++ r).take 4) = t.tag := by
    rw [WTerm.encode_eq_tag_append, List.append_assoc,
      List.take_append_of_le_length (by rw [WTerm.length_tag])]
    exact List.take_of_length_le (by rw [WTerm.length_tag])
  have hdrop : (t.encode ++ r).drop 4 = codes t.children ++ r := by
    rw [WTerm.encode_eq_tag_append, List.append_assoc,
      List.drop_append_of_le_length (by rw [WTerm.length_tag])]
    simp [List.drop_of_length_le, WTerm.length_tag]
  simp only [scanStep, scanFrom, pairFst_pairWords, List.replicate_succ, reduceCtorEq,
    ite_false]
  refine caseOn_eq scanTable ⟨(t₀.tag, scanBody t₀.children.length), ?_, ?_⟩ ?_
  · exact List.mem_map.2 ⟨t₀, ht₀, rfl⟩
  · simp only [pairSnd_pairWords, hkey, htag]
  · intro e he hek
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.1 he
    simp only [pairSnd_pairWords, hkey] at hek
    have h1 := templates_tag_inj ht₁ ht₀ (hek.trans htag.symm)
    simp only [scanBody, pairFst_pairWords, pairSnd_pairWords, List.tail_cons, hdrop,
      h1, hlen, ← List.replicate_add]

/-- Reading one complete term from count `k + 1` leaves count `k`, in `size` rounds. -/
theorem iterate_scanStep_encode (t : WTerm) : ∀ (k : ℕ) (r : Word),
    iterate scanStep t.size (scanFrom (k + 1) (t.encode ++ r)) = scanFrom k r := by
  -- a forest version, from the single-term version for each member
  have forest : ∀ cs : List WTerm, (∀ c ∈ cs, ∀ (k : ℕ) (r : Word),
      iterate scanStep c.size (scanFrom (k + 1) (c.encode ++ r)) = scanFrom k r) →
      ∀ (k : ℕ) (r : Word),
        iterate scanStep (sizes cs) (scanFrom (cs.length + k) (codes cs ++ r)) = scanFrom k r := by
    intro cs
    induction cs with
    | nil => intro _ k r; simp [sizes, codes]
    | cons c cs ih =>
      intro h k r
      simp only [sizes, codes, List.length_cons, iterate_add, List.append_assoc]
      rw [show cs.length + 1 + k = (cs.length + k) + 1 by omega, h c (by simp)]
      exact ih (fun c' hc' => h c' (by simp [hc'])) k r
  have node : ∀ t : WTerm, (∀ c ∈ t.children, ∀ (k : ℕ) (r : Word),
      iterate scanStep c.size (scanFrom (k + 1) (c.encode ++ r)) = scanFrom k r) →
      ∀ (k : ℕ) (r : Word),
        iterate scanStep t.size (scanFrom (k + 1) (t.encode ++ r)) = scanFrom k r := by
    intro t h k r
    rw [WTerm.size_eq_sizes_children, iterate_succ, scanStep_encode]
    exact forest _ h k r
  induction t with
  | comp f g ihf ihg =>
    exact node _ fun c hc => by
      simp only [WTerm.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption
  | pair f g ihf ihg =>
    exact node _ fun c hc => by
      simp only [WTerm.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption
  | lrn g h₀ h₁ k ihg ih₀ ih₁ ihk =>
    exact node _ fun c hc => by
      simp only [WTerm.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> assumption
  | _ => exact node _ fun c hc => by simp [WTerm.children] at hc

theorem size_le_length_encode (t : WTerm) : t.size ≤ t.encode.length := by
  rw [WTerm.length_encode]; omega

/-- The scan of `w` from count one, run for `|w|` rounds. -/
def scanResult (w : Word) : Word := iterate scanStep w.length (scanFrom 1 w)

theorem scanResult_encode_append (t : WTerm) (r : Word) :
    scanResult (t.encode ++ r) = scanFrom 0 r := by
  have h := size_le_length_encode t
  obtain ⟨m, hm⟩ : ∃ m, (t.encode ++ r).length = t.size + m :=
    ⟨(t.encode ++ r).length - t.size, by simp; omega⟩
  rw [scanResult, hm, iterate_add, iterate_scanStep_encode t 0 r, iterate_scanStep_zero]

/-- The rest of a word after its first complete term. -/
def skipCode (w : Word) : Word := pairSnd (scanResult w)

/-- The first complete term of a word. -/
def headCode (w : Word) : Word := w.take (w.reverse.drop (skipCode w).length).length

theorem skipCode_encode_append (t : WTerm) (r : Word) : skipCode (t.encode ++ r) = r := by
  simp [skipCode, scanResult_encode_append, scanFrom]

theorem headCode_encode_append (t : WTerm) (r : Word) : headCode (t.encode ++ r) = t.encode := by
  simp only [headCode, skipCode_encode_append, List.length_drop, List.length_reverse,
    List.length_append, Nat.add_sub_cancel]
  exact List.take_left' rfl

theorem skipCode_encode (t : WTerm) : skipCode t.encode = [] := by
  simpa using skipCode_encode_append t []

theorem headCode_encode (t : WTerm) : headCode t.encode = t.encode := by
  simpa using headCode_encode_append t []

/-! ### The scan recognises exactly the codes -/

theorem scanFrom_inj {k k' : ℕ} {w w' : Word} (h : scanFrom k w = scanFrom k' w') :
    k = k' ∧ w = w' := by
  have h1 := congrArg pairFst h
  have h2 := congrArg pairSnd h
  simp only [scanFrom, pairFst_pairWords, pairSnd_pairWords] at h1 h2
  exact ⟨by simpa using congrArg List.length h1, h2⟩

theorem scanStep_cases (k : ℕ) (w : Word) :
    scanStep (scanFrom (k + 1) w) = scanFrom (k + 1) w ∨
      ∃ t₀ ∈ templates, w.take 4 = t₀.tag ∧
        scanStep (scanFrom (k + 1) w) = scanFrom (t₀.children.length + k) (w.drop 4) := by
  simp only [scanStep, scanFrom, pairFst_pairWords, List.replicate_succ, reduceCtorEq, ite_false]
  rcases caseOn_cases (κ := fun s => (pairSnd s).take 4) (d := fun s => s)
      (x := pairWords (true :: List.replicate k true) w) scanTable with h | ⟨e, he, h1, h2⟩
  · exact Or.inl h
  · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 he
    refine Or.inr ⟨t₀, ht₀, by simpa using h1.symm, ?_⟩
    rw [h2]
    simp [scanBody]

theorem eq_codes_of_iterate_scanStep : ∀ (i k : ℕ) (w r : Word),
    iterate scanStep i (scanFrom k w) = scanFrom 0 r →
      ∃ ts : List WTerm, ts.length = k ∧ w = codes ts ++ r
  | 0, k, w, r, h => by
    obtain ⟨rfl, rfl⟩ := scanFrom_inj h
    exact ⟨[], rfl, rfl⟩
  | i + 1, 0, w, r, h => by
    rw [iterate_succ, scanStep_zero] at h
    exact eq_codes_of_iterate_scanStep i 0 w r h
  | i + 1, k + 1, w, r, h => by
    rw [iterate_succ] at h
    rcases scanStep_cases k w with hs | ⟨t₀, ht₀, htag, hs⟩
    · rw [hs] at h
      exact eq_codes_of_iterate_scanStep i (k + 1) w r h
    · rw [hs] at h
      obtain ⟨ts, hlen, hw⟩ := eq_codes_of_iterate_scanStep i _ _ r h
      refine ⟨t₀.withChildren (ts.take t₀.children.length) :: ts.drop t₀.children.length,
        by simp; omega, ?_⟩
      have hc := WTerm.encode_withChildren t₀ (ts.take t₀.children.length) (by simp; omega)
      rw [← List.take_append_drop 4 w, htag, hw, codes, hc, List.append_assoc]
      conv_lhs => rw [← List.take_append_drop t₀.children.length ts, codes_append]
      simp

/-- `[true]` if the word is the code of a term, `[]` otherwise. -/
def isCodeBit (c : Word) : Word := eqBit (scanFrom 0 []) (scanResult c)

theorem isCodeBit_eq_true_iff (c : Word) : isCodeBit c = [true] ↔ ∃ t : WTerm, c = t.encode := by
  constructor
  · intro h
    have h' : scanResult c = scanFrom 0 [] := by
      by_contra hne
      simp [isCodeBit, eqBit, hne] at h
    obtain ⟨ts, hlen, hc⟩ := eq_codes_of_iterate_scanStep _ 1 c [] h'
    rcases ts with _ | ⟨t, _ | ⟨_, _⟩⟩ <;> simp at hlen
    exact ⟨t, by simpa [codes] using hc⟩
  · rintro ⟨t, rfl⟩
    simpa [isCodeBit, eqBit] using scanResult_encode_append t []

/-! ### Soundness of the decoder -/

theorem decodeAux_sound : ∀ (n : ℕ) (w : Word) (t : WTerm) (r : Word),
    WTerm.decodeAux n w = some (t, r) → w = t.encode ++ r := by
  intro n w
  fun_induction WTerm.decodeAux n w <;> intro t r h
  all_goals simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq, reduceCtorEq] at h
  all_goals first
    | (obtain ⟨rfl, rfl⟩ := h; rfl)
    | (obtain ⟨⟨t1, r1⟩, h1, ⟨t2, r2⟩, h2, rfl, rfl⟩ := h
       rename_i ihA ihB
       have e1 := ihA _ _ h1
       have e2 := ihB _ _ _ h2
       simp only at e2
       subst e1 e2
       simp [WTerm.encode])
    | (obtain ⟨⟨t1, r1⟩, h1, ⟨t2, r2⟩, h2, ⟨t3, r3⟩, h3, ⟨t4, r4⟩, h4, rfl, rfl⟩ := h
       rename_i ihA ihB
       have e1 := ihA _ _ h1
       have e2 := ihB _ _ _ h2
       have e3 := ihB _ _ _ h3
       have e4 := ihB _ _ _ h4
       simp only at e2 e3 e4
       subst e1 e2 e3 e4
       simp [WTerm.encode])

theorem decode_eq_some_iff (c : Word) (t : WTerm) : WTerm.decode c = some t ↔ c = t.encode := by
  constructor
  · intro h
    unfold WTerm.decode at h
    split at h
    · rename_i t' heq
      simp only [Option.some.injEq] at h
      subst h
      simpa using decodeAux_sound _ _ _ _ heq
    · exact absurd h (by simp)
  · rintro rfl
    exact WTerm.decode_encode t

/-- The code actually run by the universal interpreter: the word itself if it is a code, the
code of `id` otherwise. -/
def runCode (c : Word) : Word := if isCodeBit c = [true] then c else WTerm.id.encode

theorem runCode_eq (c : Word) : runCode c = ((WTerm.decode c).getD WTerm.id).encode := by
  unfold runCode
  split_ifs with h
  · obtain ⟨t, rfl⟩ := (isCodeBit_eq_true_iff _).1 h
    rw [WTerm.decode_encode]
    rfl
  · cases hd : WTerm.decode c with
    | none => rfl
    | some t =>
      exact absurd ((isCodeBit_eq_true_iff c).2 ⟨t, (decode_eq_some_iff c t).1 hd⟩) h

/-! ### Membership in Cobham's class -/

theorem cobham_take (n : ℕ) : Cobham (fun x : Word => x.take n) :=
  (cobham_comp2 (cobham_takeAppend n) Cobham.id Cobham.nil).congr fun x => by simp

theorem cobham_scanBody (a : ℕ) : Cobham (scanBody a) :=
  Cobham.pair (cobham_appendConst _ (Cobham.comp cobham_tail Cobham.fst))
    (Cobham.comp (cobham_drop 4) Cobham.snd)

theorem cobham_scanStep : Cobham scanStep :=
  cobham_ite_eq [] Cobham.fst Cobham.id
    (cobham_caseOn (Cobham.comp (cobham_take 4) Cobham.snd) Cobham.id scanTable fun e he => by
      obtain ⟨t₀, _, rfl⟩ := List.mem_map.1 he
      exact cobham_scanBody _)

theorem length_scanStep_le (s : Word) : (scanStep s).length ≤ s.length + 9 := by
  unfold scanStep
  split_ifs
  · omega
  · refine length_caseOn_le (B := fun s => s.length + 9) (fun _ => by omega) scanTable ?_ s
    intro e he x
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 he
    have h4 := templates_children_le ht₀
    have hp := length_pair_le x
    simp only [scanBody, pairWords_length, List.length_append, List.length_replicate,
      List.length_tail, List.length_drop]
    omega

theorem cobham_scanResult : Cobham scanResult :=
  ((cobham_iterate cobham_scanStep 9 length_scanStep_le).comp
    (Cobham.pair Cobham.id (Cobham.pair (cobham_const [true]) Cobham.id))).congr fun w => by
    simp [scanResult, scanFrom]

theorem cobham_skipCode : Cobham skipCode := (Cobham.comp Cobham.snd cobham_scanResult).congr fun _ => rfl

theorem polyTime_skipCode : PolyTime skipCode := polyTime_of_cobham cobham_skipCode

theorem polyTime_headCode : PolyTime headCode :=
  PolyTime.take (PolyTime.drop polyTime_skipCode polyTime_reverse) polyTime_id

theorem polyTime_isCodeBit : PolyTime isCodeBit :=
  polyTime_of_cobham ((Cobham.comp (cobham_eqBit _) cobham_scanResult).congr fun _ => rfl)

theorem polyTime_runCode : PolyTime runCode :=
  polyTime_of_cobham (cobham_ite_eq [true] (cobham_of_polyTime polyTime_isCodeBit) Cobham.id
    (cobham_const _))

end PNP.Machine.CobhamFP
end

/-! ## Source file `CobhamLean/Machine/Universal/Stack.lean` (module `CobhamLean.Machine.Universal.Stack`). -/

section
/-!
# A flat stack machine for Cobham programs

An abstract machine whose runs follow the step-counting evaluator `WTerm.run`, and its
one-step function as a word function in `PolyTime`.

* `Frame`, `State`: a configuration evaluates a term on a word (`ev`), runs the rounds of a
  limited recursion (`rnd`), or returns a value (`ret`), with a budget and a stack of frames;
  `err` records an exhausted budget.
* `astep`: one step. Every charge of `WTerm.run` is made by one step (`tickTo`).
* `encS`: configurations as words, by `pairWords`; terms are stored by their codes.
* `uStep`: the step on words, `uStep_encS : uStep (encS s) = encS (astep s)`, and
  `polyTime_uStep : PolyTime uStep`.
-/

namespace PNP.Machine.CobhamFP.Universal

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith PNP.Machine.Loops

/-! ### The abstract machine -/

/-- Stack frames: what to do with the next returned value. -/
inductive Frame
  /-- evaluate `f` on the value -/
  | compF (f : WTerm)
  /-- evaluate `g` on `x`, then pair -/
  | pair1 (g : WTerm) (x : Word)
  /-- pair `v` with the value, charging the pair's length -/
  | pair2 (v : Word)
  /-- one recursion round with bit `b` on the remaining bits `x`, the value being the
  recursion value on `x` -/
  | roundF (g h₀ h₁ k : WTerm) (y : Word) (b : Bool) (x : Word)
  /-- evaluate the bound `k` at `z`, then truncate the value -/
  | clampF (k : WTerm) (z : Word)
  /-- truncate `v` to the length of the value -/
  | takeF (v : Word)

/-- Configurations of the machine. -/
inductive State
  | ev (t : WTerm) (x : Word) (n : ℕ) (K : List Frame)
  | rnd (g h₀ h₁ k : WTerm) (y x : Word) (n : ℕ) (K : List Frame)
  | ret (v : Word) (n : ℕ) (K : List Frame)
  | err

/-- Charge `c` units of the budget `n`, then continue, or fail. -/
def tickTo (c n : ℕ) (s : ℕ → State) : State := if c ≤ n then s (n - c) else State.err

/-- One step of the machine. -/
def astep : State → State
  | .ev (.comp f g) x n K => tickTo (1 + x.length) n fun m => .ev g x m (.compF f :: K)
  | .ev (.pair f g) x n K => tickTo (1 + x.length) n fun m => .ev f x m (.pair1 g x :: K)
  | .ev (.lrn g h₀ h₁ k) w n K =>
    tickTo (1 + w.length) n fun m => .rnd g h₀ h₁ k (pairSnd w) (pairFst w) m K
  | .ev t x n K =>
    tickTo (1 + x.length + (t.eval x).length) n fun m => .ret (t.eval x) m K
  | .rnd g _ _ k y [] n K => .ev g y n (.clampF k (pairWords [] y) :: K)
  | .rnd g h₀ h₁ k y (b :: x) n K => .rnd g h₀ h₁ k y x n (.roundF g h₀ h₁ k y b x :: K)
  | .ret v n [] => .ret v n []
  | .ret v n (.compF f :: K) => .ev f v n K
  | .ret v n (.pair1 g x :: K) => .ev g x n (.pair2 v :: K)
  | .ret v n (.pair2 u :: K) =>
    tickTo (pairWords u v).length n fun m => .ret (pairWords u v) m K
  | .ret p n (.roundF _ h₀ h₁ k y b x :: K) => tickTo 1 n fun m =>
    .ev (cond b h₁ h₀) (pairWords x (pairWords y p)) m (.clampF k (pairWords (b :: x) y) :: K)
  | .ret v n (.clampF k z :: K) => .ev k z n (.takeF v :: K)
  | .ret r n (.takeF v :: K) => .ret (v.take r.length) n K
  | .err => .err

/-! ### Configurations as words -/

/-- A configuration word: mode, two fields, unary budget, stack. -/
def mk (m a b n k : Word) : Word := pairWords m (pairWords a (pairWords b (pairWords n k)))

/-- The budget in unary. -/
def unary (n : ℕ) : Word := List.replicate n true

def encF : Frame → Word
  | .compF f => pairWords [] (pairWords f.encode [])
  | .pair1 g x => pairWords [true] (pairWords g.encode x)
  | .pair2 v => pairWords [true, true] (pairWords [] v)
  | .roundF g h₀ h₁ k y b x =>
    pairWords [true, true, true] (pairWords (WTerm.lrn g h₀ h₁ k).encode (pairWords y (b :: x)))
  | .clampF k z => pairWords [false] (pairWords k.encode z)
  | .takeF v => pairWords [false, false] (pairWords [] v)

def encK : List Frame → Word
  | [] => []
  | fr :: K => pairWords (encF fr) (encK K)

/-- The failure configuration. -/
def errW : Word := pairWords [false] []

def encS : State → Word
  | .ev t x n K => mk [] t.encode x (unary n) (encK K)
  | .rnd g h₀ h₁ k y x n K => mk [true] (WTerm.lrn g h₀ h₁ k).encode (pairWords y x) (unary n) (encK K)
  | .ret v n K => mk [true, true] [] v (unary n) (encK K)
  | .err => errW

/-! ### The step on words -/

section Fields

/-- Fields of a configuration word. -/
def fM (s : Word) : Word := pairFst s
def fA (s : Word) : Word := pairFst (pairSnd s)
def fB (s : Word) : Word := pairFst (pairSnd (pairSnd s))
def fN (s : Word) : Word := pairFst (pairSnd (pairSnd (pairSnd s)))
def fK (s : Word) : Word := pairSnd (pairSnd (pairSnd (pairSnd s)))

@[simp] theorem fM_mk (m a b n k : Word) : fM (mk m a b n k) = m := by simp [fM, mk]
@[simp] theorem fA_mk (m a b n k : Word) : fA (mk m a b n k) = a := by simp [fA, mk]
@[simp] theorem fB_mk (m a b n k : Word) : fB (mk m a b n k) = b := by simp [fB, mk]
@[simp] theorem fN_mk (m a b n k : Word) : fN (mk m a b n k) = n := by simp [fN, mk]
@[simp] theorem fK_mk (m a b n k : Word) : fK (mk m a b n k) = k := by simp [fK, mk]

end Fields

/-- `yes` if `|a| ≤ |b|`, else `no`. -/
def ifLe (a b yes no : Word) : Word := if a.length ≤ b.length then yes else no

/-- The `i`-th child code of a node code. -/
def nthCode : ℕ → Word → Word
  | 0, w => headCode w
  | i + 1, w => nthCode i (skipCode w)

def childW (i : ℕ) (a : Word) : Word := nthCode i (a.drop 4)

theorem drop_encode (t : WTerm) : t.encode.drop 4 = codes t.children := by
  rw [WTerm.encode_eq_tag_append, List.drop_append_of_le_length (by rw [WTerm.length_tag])]
  simp [List.drop_of_length_le, WTerm.length_tag]

theorem take_encode (t : WTerm) : t.encode.take 4 = t.tag := by
  rw [WTerm.encode_eq_tag_append, List.take_append_of_le_length (by rw [WTerm.length_tag])]
  exact List.take_of_length_le (by rw [WTerm.length_tag])

@[simp] theorem childW_comp_zero (f g : WTerm) : childW 0 (WTerm.comp f g).encode = f.encode := by
  simp [childW, nthCode, drop_encode, WTerm.children, codes, headCode_encode_append]

@[simp] theorem childW_comp_one (f g : WTerm) : childW 1 (WTerm.comp f g).encode = g.encode := by
  simp [childW, nthCode, drop_encode, WTerm.children, codes, skipCode_encode_append,
    headCode_encode]

@[simp] theorem childW_pair_zero (f g : WTerm) : childW 0 (WTerm.pair f g).encode = f.encode := by
  simp [childW, nthCode, drop_encode, WTerm.children, codes, headCode_encode_append]

@[simp] theorem childW_pair_one (f g : WTerm) : childW 1 (WTerm.pair f g).encode = g.encode := by
  simp [childW, nthCode, drop_encode, WTerm.children, codes, skipCode_encode_append,
    headCode_encode]

@[simp] theorem childW_lrn_zero (g h₀ h₁ k : WTerm) :
    childW 0 (WTerm.lrn g h₀ h₁ k).encode = g.encode := by
  simp [childW, nthCode, drop_encode, WTerm.children, codes, headCode_encode_append]

@[simp] theorem childW_lrn_one (g h₀ h₁ k : WTerm) :
    childW 1 (WTerm.lrn g h₀ h₁ k).encode = h₀.encode := by
  simp [childW, nthCode, drop_encode, WTerm.children, codes, skipCode_encode_append,
    headCode_encode_append]

@[simp] theorem childW_lrn_two (g h₀ h₁ k : WTerm) :
    childW 2 (WTerm.lrn g h₀ h₁ k).encode = h₁.encode := by
  simp [childW, nthCode, drop_encode, WTerm.children, codes, skipCode_encode_append,
    headCode_encode_append]

@[simp] theorem childW_lrn_three (g h₀ h₁ k : WTerm) :
    childW 3 (WTerm.lrn g h₀ h₁ k).encode = k.encode := by
  simp [childW, nthCode, drop_encode, WTerm.children, codes, skipCode_encode_append,
    headCode_encode]

/-- The leaves, in tag order. -/
def leafTemplates : List WTerm := [.id, .nil, .cons false, .cons true, .fst, .snd, .smash]

/-- A leaf: charge `1 + |x| + |f x|` and return `f x`. -/
def leafW (f : Word → Word) (s : Word) : Word :=
  ifLe (true :: (fB s ++ f (fB s))) (fN s)
    (mk [true, true] [] (f (fB s)) ((fN s).drop (true :: (fB s ++ f (fB s))).length) (fK s)) errW

/-- `comp f g`: charge `1 + |x|`, evaluate `g`, push `compF f`. -/
def compW (s : Word) : Word :=
  ifLe (true :: fB s) (fN s)
    (mk [] (childW 1 (fA s)) (fB s) ((fN s).drop (true :: fB s).length)
      (pairWords (pairWords [] (pairWords (childW 0 (fA s)) [])) (fK s))) errW

/-- `pair f g`: charge `1 + |x|`, evaluate `f`, push `pair1 g x`. -/
def pairW (s : Word) : Word :=
  ifLe (true :: fB s) (fN s)
    (mk [] (childW 0 (fA s)) (fB s) ((fN s).drop (true :: fB s).length)
      (pairWords (pairWords [true] (pairWords (childW 1 (fA s)) (fB s))) (fK s))) errW

/-- `lrn g h₀ h₁ k`: charge `1 + |w|`, start the rounds. -/
def lrnW (s : Word) : Word :=
  ifLe (true :: fB s) (fN s)
    (mk [true] (fA s) (pairWords (pairSnd (fB s)) (pairFst (fB s)))
      ((fN s).drop (true :: fB s).length) (fK s)) errW

def evTable : List (Word × (Word → Word)) :=
  leafTemplates.map (fun t₀ => (t₀.tag, leafW t₀.eval)) ++
    [([false, true, true, true], compW), ([true, false, false, false], pairW),
      ([true, false, false, true], lrnW)]

def evStepW (s : Word) : Word := caseOn (fun s => (fA s).take 4) (fun s => s) evTable s

/-- The rounds of a recursion: the base value when no bit is left, else push a round. -/
def recStepW (s : Word) : Word :=
  if pairSnd (fB s) = [] then
    mk [] (childW 0 (fA s)) (pairFst (fB s)) (fN s)
      (pairWords (pairWords [false] (pairWords (childW 3 (fA s)) (pairWords [] (pairFst (fB s)))))
        (fK s))
  else
    mk [true] (fA s) (pairWords (pairFst (fB s)) (pairSnd (fB s)).tail) (fN s)
      (pairWords (pairWords [true, true, true] (pairWords (fA s) (pairWords (pairFst (fB s))
        (pairSnd (fB s))))) (fK s))

section Frames

/-- The top frame and its fields. -/
def fr (s : Word) : Word := pairFst (fK s)
def frT (s : Word) : Word := pairFst (fr s)
def frA (s : Word) : Word := pairFst (pairSnd (fr s))
def frB (s : Word) : Word := pairSnd (pairSnd (fr s))
def rest (s : Word) : Word := pairSnd (fK s)

def popComp (s : Word) : Word := mk [] (frA s) (fB s) (fN s) (rest s)

def popPair1 (s : Word) : Word :=
  mk [] (frA s) (frB s) (fN s) (pairWords (pairWords [true, true] (pairWords [] (fB s))) (rest s))

def popPair2 (s : Word) : Word :=
  ifLe (pairWords (frB s) (fB s)) (fN s)
    (mk [true, true] [] (pairWords (frB s) (fB s))
      ((fN s).drop (pairWords (frB s) (fB s)).length) (rest s)) errW

/-- The step code of a round: `h₁` on bit `1`, `h₀` on bit `0`. -/
def roundCode (s : Word) : Word :=
  if (pairSnd (frB s)).take 1 = [true] then childW 2 (frA s) else childW 1 (frA s)

def popRound (s : Word) : Word :=
  ifLe [true] (fN s)
    (mk [] (roundCode s)
      (pairWords (pairSnd (frB s)).tail (pairWords (pairFst (frB s)) (fB s)))
      ((fN s).drop 1)
      (pairWords (pairWords [false] (pairWords (childW 3 (frA s))
        (pairWords (pairSnd (frB s)) (pairFst (frB s))))) (rest s))) errW

def popClamp (s : Word) : Word :=
  mk [] (frA s) (frB s) (fN s) (pairWords (pairWords [false, false] (pairWords [] (fB s))) (rest s))

def popTake (s : Word) : Word := mk [true, true] [] ((frB s).take (fB s).length) (fN s) (rest s)

end Frames

def retTable : List (Word × (Word → Word)) :=
  [([], popComp), ([true], popPair1), ([true, true], popPair2), ([true, true, true], popRound),
    ([false], popClamp), ([false, false], popTake)]

def retStepW (s : Word) : Word :=
  if fK s = [] then s else caseOn frT (fun s => s) retTable s

/-- **One step of the machine on words.** -/
def uStep (s : Word) : Word :=
  caseOn fM (fun s => s) [([], evStepW), ([true], recStepW), ([true, true], retStepW)] s

/-! ### The word step follows the abstract step -/

theorem unary_drop (n c : ℕ) : (unary n).drop c = unary (n - c) := by
  simp [unary, List.drop_replicate]

theorem ifLe_tick (a : Word) (c n : ℕ) (hc : a.length = c) (s : ℕ → State) (y : Word)
    (hy : y = encS (s (n - c))) :
    ifLe a (unary n) y errW = encS (tickTo c n s) := by
  subst hc hy
  unfold ifLe tickTo
  simp only [unary, List.length_replicate]
  split_ifs <;> rfl

theorem pairWords_ne_nil (a b : Word) : pairWords a b ≠ [] := by
  simp [pairWords]

theorem uStep_ev (t : WTerm) (x : Word) (n : ℕ) (K : List Frame) :
    uStep (encS (.ev t x n K)) = encS (astep (.ev t x n K)) := by
  rcases t with _ | _ | ⟨_ | _⟩ | _ | _ | _ | ⟨f, g⟩ | ⟨f, g⟩ | ⟨g, h₀, h₁, k⟩ <;>
  simp only [uStep, encS, caseOn, fM_mk, evStepW, fA_mk, take_encode, WTerm.tag, evTable,
    leafTemplates, List.map, List.cons_append, List.nil_append] <;>
  simp only [reduceCtorEq, List.cons.injEq, and_true, and_false, Bool.true_eq_false,
    Bool.false_eq_true, ite_true, ite_false] <;>
  simp only [leafW, compW, pairW, lrnW, fB_mk, fN_mk, fK_mk, fA_mk, astep] <;>
  refine ifLe_tick _ _ _ (by simp; try omega) _ _ ?_ <;>
  simp [encS, unary, List.drop_replicate, encK, encF] <;>
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem uStep_rnd (g h₀ h₁ k : WTerm) (y x : Word) (n : ℕ) (K : List Frame) :
    uStep (encS (.rnd g h₀ h₁ k y x n K)) = encS (astep (.rnd g h₀ h₁ k y x n K)) := by
  rcases x with _ | ⟨b, x⟩ <;>
  simp [uStep, encS, caseOn, recStepW, astep, encK, encF]

theorem uStep_ret (v : Word) (n : ℕ) (K : List Frame) :
    uStep (encS (.ret v n K)) = encS (astep (.ret v n K)) := by
  rcases K with _ | ⟨fr, K⟩
  · simp [uStep, encS, caseOn, retStepW, astep, encK]
  rcases fr with f | ⟨g, x⟩ | u | ⟨g, h₀, h₁, k, y, b, x⟩ | ⟨k, z⟩ | u <;>
  simp only [uStep, encS, caseOn, fM_mk, retStepW, fK_mk, encK, pairWords_ne_nil, ite_false,
    retTable, frT, fr, encF, pairFst_pairWords, reduceCtorEq, List.cons.injEq, and_true,
    and_false, Bool.true_eq_false, Bool.false_eq_true, ite_true]
  · simp [popComp, frA, fr, astep, rest]
  · simp [popPair1, frA, frB, fr, astep, rest, encK, encF]
  · simp only [popPair2, frB, fr, fK_mk, fB_mk, fN_mk, pairSnd_pairWords, pairFst_pairWords, rest, astep]
    refine ifLe_tick _ _ _ rfl _ _ ?_
    simp [encS, unary, List.drop_replicate]
  · simp only [popRound, frB, frA, fr, fK_mk, fB_mk, fN_mk, pairSnd_pairWords, pairFst_pairWords, rest, astep, roundCode]
    refine ifLe_tick _ _ _ rfl _ _ ?_
    cases b <;> simp [encS, unary, List.drop_replicate, encK, encF]
  · simp [popClamp, frA, frB, fr, astep, rest, encK, encF]
  · simp [popTake, frB, fr, astep, rest]

theorem uStep_err : uStep (encS .err) = encS (astep .err) := by
  simp [uStep, encS, errW, caseOn, astep, fM]

/-- **The word step follows the abstract step.** -/
theorem uStep_encS (s : State) : uStep (encS s) = encS (astep s) := by
  rcases s with ⟨t, x, n, K⟩ | ⟨g, h₀, h₁, k, y, x, n, K⟩ | ⟨v, n, K⟩ | _
  · exact uStep_ev t x n K
  · exact uStep_rnd g h₀ h₁ k y x n K
  · exact uStep_ret v n K
  · exact uStep_err

/-! ### `PolyTime` -/

theorem polyTime_mk {m a b n k : Word → Word} (hm : PolyTime m) (ha : PolyTime a)
    (hb : PolyTime b) (hn : PolyTime n) (hk : PolyTime k) :
    PolyTime (fun s => mk (m s) (a s) (b s) (n s) (k s)) :=
  polyTime_pair hm (polyTime_pair ha (polyTime_pair hb (polyTime_pair hn hk)))

theorem polyTime_caseOn {κ d : Word → Word} (hκ : PolyTime κ) (hd : PolyTime d)
    (L : List (Word × (Word → Word))) (hL : ∀ e ∈ L, PolyTime e.2) : PolyTime (caseOn κ d L) :=
  polyTime_of_cobham (cobham_caseOn (cobham_of_polyTime hκ) (cobham_of_polyTime hd) L
    fun e he => cobham_of_polyTime (hL e he))

theorem polyTime_ite_eq (c : Word) {κ f g : Word → Word} (hκ : PolyTime κ) (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime (fun x => if κ x = c then f x else g x) :=
  polyTime_of_cobham (cobham_ite_eq c (cobham_of_polyTime hκ) (cobham_of_polyTime hf)
    (cobham_of_polyTime hg))

theorem polyTime_ifLe {a b y n : Word → Word} (ha : PolyTime a) (hb : PolyTime b)
    (hy : PolyTime y) (hn : PolyTime n) : PolyTime (fun s => ifLe (a s) (b s) (y s) (n s)) :=
  polyTime_congr (fun s => by unfold ifLe; split_ifs <;> simp_all)
    (polyTime_ite (inP_length_le ha hb) hy hn)

theorem polyTime_fM : PolyTime fM := show PolyTime pairFst from polyTime_pairFst
theorem polyTime_fA : PolyTime fA := show PolyTime (fun s => pairFst (pairSnd s)) from polyTime_comp polyTime_pairFst polyTime_pairSnd
theorem polyTime_fB : PolyTime fB := show PolyTime (fun s => pairFst (pairSnd (pairSnd s))) from
  polyTime_comp polyTime_pairFst (polyTime_comp polyTime_pairSnd polyTime_pairSnd)
theorem polyTime_fN : PolyTime fN :=
  show PolyTime (fun s => pairFst (pairSnd (pairSnd (pairSnd s)))) from
  polyTime_comp polyTime_pairFst
    (polyTime_comp polyTime_pairSnd (polyTime_comp polyTime_pairSnd polyTime_pairSnd))
theorem polyTime_fK : PolyTime fK :=
  show PolyTime (fun s => pairSnd (pairSnd (pairSnd (pairSnd s)))) from
  polyTime_comp polyTime_pairSnd
    (polyTime_comp polyTime_pairSnd (polyTime_comp polyTime_pairSnd polyTime_pairSnd))

theorem polyTime_nthCode : ∀ i, PolyTime (nthCode i)
  | 0 => polyTime_headCode
  | i + 1 => show PolyTime (fun w => nthCode i (skipCode w)) from
    polyTime_comp (polyTime_nthCode i) polyTime_skipCode

theorem polyTime_childW (i : ℕ) {a : Word → Word} (ha : PolyTime a) :
    PolyTime (fun s => childW i (a s)) :=
  show PolyTime (fun s => nthCode i ((a s).drop 4)) from polyTime_comp (polyTime_nthCode i) (polyTime_comp (polyTime_of_cobham (cobham_drop 4)) ha)

theorem polyTime_errW : PolyTime (fun _ : Word => errW) := polyTime_const _

theorem polyTime_consW (b : Bool) {f : Word → Word} (hf : PolyTime f) :
    PolyTime (fun s => b :: f s) := polyTime_comp (polyTime_cons b) hf

theorem polyTime_leafW {f : Word → Word} (hf : PolyTime f) : PolyTime (leafW f) := by
  have hv : PolyTime (fun s => f (fB s)) := polyTime_comp hf polyTime_fB
  have hc : PolyTime (fun s => true :: (fB s ++ f (fB s))) :=
    polyTime_consW true (PolyTime.append polyTime_fB hv)
  exact polyTime_ifLe hc polyTime_fN
    (polyTime_mk (polyTime_const _) (polyTime_const _) hv (PolyTime.drop hc polyTime_fN)
      polyTime_fK) polyTime_errW

theorem polyTime_tickX : PolyTime (fun s => (fN s).drop (true :: fB s).length) :=
  PolyTime.drop (polyTime_consW true polyTime_fB) polyTime_fN

theorem polyTime_compW : PolyTime compW :=
  polyTime_ifLe (polyTime_consW true polyTime_fB) polyTime_fN
    (polyTime_mk (polyTime_const _) (polyTime_childW 1 polyTime_fA) polyTime_fB polyTime_tickX
      (polyTime_pair (polyTime_pair (polyTime_const _)
        (polyTime_pair (polyTime_childW 0 polyTime_fA) (polyTime_const _))) polyTime_fK))
    polyTime_errW

theorem polyTime_pairW : PolyTime pairW :=
  polyTime_ifLe (polyTime_consW true polyTime_fB) polyTime_fN
    (polyTime_mk (polyTime_const _) (polyTime_childW 0 polyTime_fA) polyTime_fB polyTime_tickX
      (polyTime_pair (polyTime_pair (polyTime_const _)
        (polyTime_pair (polyTime_childW 1 polyTime_fA) polyTime_fB)) polyTime_fK))
    polyTime_errW

theorem polyTime_lrnW : PolyTime lrnW :=
  polyTime_ifLe (polyTime_consW true polyTime_fB) polyTime_fN
    (polyTime_mk (polyTime_const _) polyTime_fA
      (polyTime_pair (polyTime_comp polyTime_pairSnd polyTime_fB)
        (polyTime_comp polyTime_pairFst polyTime_fB)) polyTime_tickX polyTime_fK)
    polyTime_errW

theorem polyTime_evStepW : PolyTime evStepW := by
  refine polyTime_caseOn (PolyTime.take (polyTime_const [true, true, true, true]) polyTime_fA)
    polyTime_id evTable ?_
  intro e he
  simp only [evTable, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with ⟨t₀, _, rfl⟩ | rfl | rfl | rfl
  · exact polyTime_leafW (polyTime_of_cobham (cobham_eval t₀))
  · exact polyTime_compW
  · exact polyTime_pairW
  · exact polyTime_lrnW

theorem polyTime_recStepW : PolyTime recStepW := by
  have hy : PolyTime (fun s => pairFst (fB s)) := polyTime_comp polyTime_pairFst polyTime_fB
  have hx : PolyTime (fun s => pairSnd (fB s)) := polyTime_comp polyTime_pairSnd polyTime_fB
  exact polyTime_ite_eq [] hx
    (polyTime_mk (polyTime_const _) (polyTime_childW 0 polyTime_fA) hy polyTime_fN
      (polyTime_pair (polyTime_pair (polyTime_const _) (polyTime_pair
        (polyTime_childW 3 polyTime_fA) (polyTime_pair (polyTime_const _) hy))) polyTime_fK))
    (polyTime_mk (polyTime_const _) polyTime_fA (polyTime_pair hy (polyTime_comp polyTime_tail hx))
      polyTime_fN (polyTime_pair (polyTime_pair (polyTime_const _) (polyTime_pair polyTime_fA
        (polyTime_pair hy hx))) polyTime_fK))

theorem polyTime_fr : PolyTime fr := show PolyTime (fun s => pairFst (fK s)) from polyTime_comp polyTime_pairFst polyTime_fK
theorem polyTime_frT : PolyTime frT := show PolyTime (fun s => pairFst (fr s)) from polyTime_comp polyTime_pairFst polyTime_fr
theorem polyTime_frA : PolyTime frA := show PolyTime (fun s => pairFst (pairSnd (fr s))) from
  polyTime_comp polyTime_pairFst (polyTime_comp polyTime_pairSnd polyTime_fr)
theorem polyTime_frB : PolyTime frB := show PolyTime (fun s => pairSnd (pairSnd (fr s))) from
  polyTime_comp polyTime_pairSnd (polyTime_comp polyTime_pairSnd polyTime_fr)
theorem polyTime_rest : PolyTime rest := show PolyTime (fun s => pairSnd (fK s)) from polyTime_comp polyTime_pairSnd polyTime_fK

theorem polyTime_retStepW : PolyTime retStepW := by
  have hyB : PolyTime (fun s => pairFst (frB s)) := polyTime_comp polyTime_pairFst polyTime_frB
  have hxB : PolyTime (fun s => pairSnd (frB s)) := polyTime_comp polyTime_pairSnd polyTime_frB
  have hpw : PolyTime (fun s => pairWords (frB s) (fB s)) := polyTime_pair polyTime_frB polyTime_fB
  refine polyTime_ite_eq [] polyTime_fK polyTime_id
    (polyTime_caseOn polyTime_frT polyTime_id retTable ?_)
  intro e he
  simp only [retTable, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact polyTime_mk (polyTime_const _) polyTime_frA polyTime_fB polyTime_fN polyTime_rest
  · exact polyTime_mk (polyTime_const _) polyTime_frA polyTime_frB polyTime_fN
      (polyTime_pair (polyTime_pair (polyTime_const _) (polyTime_pair (polyTime_const _)
        polyTime_fB)) polyTime_rest)
  · exact polyTime_ifLe hpw polyTime_fN (polyTime_mk (polyTime_const _) (polyTime_const _) hpw
      (PolyTime.drop hpw polyTime_fN) polyTime_rest) polyTime_errW
  · have hcode : PolyTime roundCode :=
      polyTime_ite_eq [true] (PolyTime.take (polyTime_const [true]) hxB)
        (polyTime_childW 2 polyTime_frA) (polyTime_childW 1 polyTime_frA)
    exact polyTime_ifLe (polyTime_const _) polyTime_fN
      (polyTime_mk (polyTime_const _) hcode
        (polyTime_pair (polyTime_comp polyTime_tail hxB) (polyTime_pair hyB polyTime_fB))
        (PolyTime.drop (polyTime_const [true]) polyTime_fN)
        (polyTime_pair (polyTime_pair (polyTime_const _) (polyTime_pair
          (polyTime_childW 3 polyTime_frA) (polyTime_pair hxB hyB))) polyTime_rest))
      polyTime_errW
  · exact polyTime_mk (polyTime_const _) polyTime_frA polyTime_frB polyTime_fN
      (polyTime_pair (polyTime_pair (polyTime_const _) (polyTime_pair (polyTime_const _)
        polyTime_fB)) polyTime_rest)
  · exact polyTime_mk (polyTime_const _) (polyTime_const _)
      (PolyTime.take polyTime_fB polyTime_frB) polyTime_fN polyTime_rest

/-- **The one-step function of the machine is `PolyTime`.** -/
theorem polyTime_uStep : PolyTime uStep := by
  refine polyTime_caseOn polyTime_fM polyTime_id _ ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact polyTime_evStepW
  · exact polyTime_recStepW
  · exact polyTime_retStepW

end PNP.Machine.CobhamFP.Universal
end

/-! ## Source file `CobhamLean/Machine/Universal/Sim.lean` (module `CobhamLean.Machine.Universal.Sim`). -/

section
/-!
# The stack machine computes the step-counting evaluator

`Sim t`: from `ev t x n K`, if `stepCost t x ≤ n` the machine reaches
`ret (t.eval x) (n - stepCost t x) K` within `4 · stepCost t x` steps, and otherwise it reaches
`err` within `4 (n + 1)` steps. `sim : ∀ t, Sim t` by induction on `t`, with an inner
induction on the recursion bits for `lrn` (`sim_rnd`). Hence `astep_iterate_eq`: after
`M ≥ 4 (n + 1)` steps from `ev t x n []` the machine is in the final configuration matching
`WTerm.evalSteps n t x`.
-/

namespace PNP.Machine.CobhamFP.Universal

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith

/-- `s` reaches `s'` in at most `B` steps. -/
def Reaches (B : ℕ) (s s' : State) : Prop := ∃ N ≤ B, astep^[N] s = s'

theorem Reaches.step {s s' : State} (h : astep s = s') : Reaches 1 s s' := ⟨1, le_rfl, by simp [h]⟩

theorem Reaches.trans {a b : ℕ} {s s' s'' : State} (h₁ : Reaches a s s') (h₂ : Reaches b s' s'') :
    Reaches (a + b) s s'' := by
  obtain ⟨N₁, hN₁, e₁⟩ := h₁
  obtain ⟨N₂, hN₂, e₂⟩ := h₂
  exact ⟨N₂ + N₁, by omega, by rw [Function.iterate_add_apply, e₁, e₂]⟩

theorem Reaches.mono {a b : ℕ} {s s' : State} (h : Reaches a s s') (hab : a ≤ b) :
    Reaches b s s' := by
  obtain ⟨N, hN, e⟩ := h
  exact ⟨N, hN.trans hab, e⟩

theorem tickTo_of_le {c n : ℕ} {s : ℕ → State} (h : c ≤ n) : tickTo c n s = s (n - c) := by
  simp [tickTo, h]

theorem tickTo_of_lt {c n : ℕ} {s : ℕ → State} (h : n < c) : tickTo c n s = .err := by
  simp [tickTo, show ¬ c ≤ n by omega]

/-- The machine simulates `t`: success within `4 · cost`, failure within `4 (n + 1)`. -/
def Sim (t : WTerm) : Prop := ∀ x n K,
  (t.stepCost x ≤ n →
    Reaches (4 * t.stepCost x) (.ev t x n K) (.ret (t.eval x) (n - t.stepCost x) K)) ∧
  (n < t.stepCost x → Reaches (4 * (n + 1)) (.ev t x n K) .err)

theorem sim_leaf {t : WTerm}
    (h : ∀ x n K, astep (.ev t x n K) = tickTo (t.stepCost x) n fun m => .ret (t.eval x) m K) :
    Sim t := by
  intro x n K
  have hc := WTerm.length_lt_stepCost t x
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · exact (Reaches.step (by rw [h, tickTo_of_le hn])).mono (by omega)
  · exact (Reaches.step (by rw [h, tickTo_of_lt hn])).mono (by omega)

theorem sim_comp {f g : WTerm} (hf : Sim f) (hg : Sim g) : Sim (.comp f g) := by
  intro x n K
  have hcost : (WTerm.comp f g).stepCost x =
      1 + x.length + (g.stepCost x + f.stepCost (g.eval x)) := rfl
  have hval : (WTerm.comp f g).eval x = f.eval (g.eval x) := rfl
  have h1 := WTerm.length_lt_stepCost g x
  rw [hcost, hval]
  have hs : astep (.ev (.comp f g) x n K) =
      tickTo (1 + x.length) n fun m => .ev g x m (.compF f :: K) := rfl
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · have r1 := Reaches.step (s' := .ev g x (n - (1 + x.length)) (.compF f :: K))
      (by rw [hs, tickTo_of_le (by omega)])
    have r2 := (hg x (n - (1 + x.length)) (.compF f :: K)).1 (by omega)
    have r3 := Reaches.step (s := .ret (g.eval x) (n - (1 + x.length) - g.stepCost x)
      (.compF f :: K)) rfl
    have r4 := (hf (g.eval x) (n - (1 + x.length) - g.stepCost x) K).1 (by omega)
    have e : n - (1 + x.length) - g.stepCost x - f.stepCost (g.eval x) =
        n - (1 + x.length + (g.stepCost x + f.stepCost (g.eval x))) := by omega
    rw [e] at r4
    exact (((r1.trans r2).trans r3).trans r4).mono (by omega)
  · by_cases h0 : 1 + x.length ≤ n
    · have r1 := Reaches.step (s' := .ev g x (n - (1 + x.length)) (.compF f :: K))
        (by rw [hs, tickTo_of_le h0])
      by_cases hg' : g.stepCost x ≤ n - (1 + x.length)
      · have r2 := (hg x (n - (1 + x.length)) (.compF f :: K)).1 hg'
        have r3 := Reaches.step (s := .ret (g.eval x) (n - (1 + x.length) - g.stepCost x)
          (.compF f :: K)) rfl
        have r4 := (hf (g.eval x) (n - (1 + x.length) - g.stepCost x) K).2 (by omega)
        exact (((r1.trans r2).trans r3).trans r4).mono (by omega)
      · have r2 := (hg x (n - (1 + x.length)) (.compF f :: K)).2 (by omega)
        exact (r1.trans r2).mono (by omega)
    · exact (Reaches.step (by rw [hs, tickTo_of_lt (by omega)])).mono (by omega)

theorem sim_pair {f g : WTerm} (hf : Sim f) (hg : Sim g) : Sim (.pair f g) := by
  intro x n K
  have hcost : (WTerm.pair f g).stepCost x = 1 + x.length +
      (f.stepCost x + (g.stepCost x + (pairWords (f.eval x) (g.eval x)).length)) := rfl
  have hval : (WTerm.pair f g).eval x = pairWords (f.eval x) (g.eval x) := rfl
  have h1 := WTerm.length_lt_stepCost f x
  have h2 := WTerm.length_lt_stepCost g x
  rw [hcost, hval]
  have hs : astep (.ev (.pair f g) x n K) =
      tickTo (1 + x.length) n fun m => .ev f x m (.pair1 g x :: K) := rfl
  set P := pairWords (f.eval x) (g.eval x)
  set m := n - (1 + x.length)
  have step3 : ∀ m', astep (.ret (g.eval x) m' (.pair2 (f.eval x) :: K)) =
      tickTo P.length m' fun m'' => .ret P m'' K := fun _ => rfl
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · have r1 := Reaches.step (s' := .ev f x m (.pair1 g x :: K)) (by rw [hs, tickTo_of_le (by omega)])
    have r2 := (hf x m (.pair1 g x :: K)).1 (by omega)
    have r3 := Reaches.step (s := .ret (f.eval x) (m - f.stepCost x) (.pair1 g x :: K)) rfl
    have r4 := (hg x (m - f.stepCost x) (.pair2 (f.eval x) :: K)).1 (by omega)
    have r5 := Reaches.step (s := .ret (g.eval x) (m - f.stepCost x - g.stepCost x)
      (.pair2 (f.eval x) :: K)) (by rw [step3, tickTo_of_le (by omega)])
    have e : m - f.stepCost x - g.stepCost x - P.length =
        n - (1 + x.length + (f.stepCost x + (g.stepCost x + P.length))) := by omega
    rw [e] at r5
    exact ((((r1.trans r2).trans r3).trans r4).trans r5).mono (by omega)
  · by_cases h0 : 1 + x.length ≤ n
    · have r1 := Reaches.step (s' := .ev f x m (.pair1 g x :: K)) (by rw [hs, tickTo_of_le h0])
      by_cases hf' : f.stepCost x ≤ m
      · have r2 := (hf x m (.pair1 g x :: K)).1 hf'
        have r3 := Reaches.step (s := .ret (f.eval x) (m - f.stepCost x) (.pair1 g x :: K)) rfl
        by_cases hg' : g.stepCost x ≤ m - f.stepCost x
        · have r4 := (hg x (m - f.stepCost x) (.pair2 (f.eval x) :: K)).1 hg'
          have r5 := Reaches.step (s := .ret (g.eval x) (m - f.stepCost x - g.stepCost x)
            (.pair2 (f.eval x) :: K)) (s' := .err) (by rw [step3, tickTo_of_lt (by omega)])
          exact ((((r1.trans r2).trans r3).trans r4).trans r5).mono (by omega)
        · have r4 := (hg x (m - f.stepCost x) (.pair2 (f.eval x) :: K)).2 (by omega)
          exact (((r1.trans r2).trans r3).trans r4).mono (by omega)
      · have r2 := (hf x m (.pair1 g x :: K)).2 (by omega)
        exact (r1.trans r2).mono (by omega)
    · exact (Reaches.step (by rw [hs, tickTo_of_lt (by omega)])).mono (by omega)

theorem eval_cond (b : Bool) (h₀ h₁ : WTerm) :
    (cond b h₁ h₀).eval = cond b h₁.eval h₀.eval := by cases b <;> rfl

theorem stepCost_cond (b : Bool) (h₀ h₁ : WTerm) :
    (cond b h₁ h₀).stepCost = cond b h₁.stepCost h₀.stepCost := by cases b <;> rfl

section Rec

variable {g h₀ h₁ k : WTerm}

/-- The cost of the rounds on the bits `x`. -/
abbrev recCost (g h₀ h₁ k : WTerm) (y x : Word) : ℕ :=
  lrnSteps g.stepCost h₀.stepCost h₁.stepCost k.stepCost
    (clampRec g.eval h₀.eval h₁.eval k.eval) y x

/-- The value of the rounds on the bits `x`. -/
abbrev recVal (g h₀ h₁ k : WTerm) (y x : Word) : Word :=
  clampRec g.eval h₀.eval h₁.eval k.eval y x

theorem sim_rnd (hg : Sim g) (h0 : Sim h₀) (h1 : Sim h₁) (hk : Sim k) (y : Word) :
    ∀ x n K,
      (recCost g h₀ h₁ k y x ≤ n → Reaches (4 * recCost g h₀ h₁ k y x + 3)
        (.rnd g h₀ h₁ k y x n K) (.ret (recVal g h₀ h₁ k y x) (n - recCost g h₀ h₁ k y x) K)) ∧
      (n < recCost g h₀ h₁ k y x →
        Reaches (4 * (n + 1) + 3 + x.length) (.rnd g h₀ h₁ k y x n K) .err)
  | [], n, K => by
    have hcost : recCost g h₀ h₁ k y [] = g.stepCost y + k.stepCost (pairWords [] y) := rfl
    have hval : recVal g h₀ h₁ k y [] = (g.eval y).take (k.eval (pairWords [] y)).length := rfl
    rw [hcost, hval]
    set z := pairWords [] y
    have r1 := Reaches.step (s := .rnd g h₀ h₁ k y [] n K) (s' := .ev g y n (.clampF k z :: K)) rfl
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · have r2 := (hg y n (.clampF k z :: K)).1 (by omega)
      have r3 := Reaches.step (s := .ret (g.eval y) (n - g.stepCost y) (.clampF k z :: K)) rfl
      have r4 := (hk z (n - g.stepCost y) (.takeF (g.eval y) :: K)).1 (by omega)
      have r5 := Reaches.step (s := .ret (k.eval z) (n - g.stepCost y - k.stepCost z)
        (.takeF (g.eval y) :: K))
        (s' := .ret ((g.eval y).take (k.eval z).length) (n - (g.stepCost y + k.stepCost z)) K)
        (by rw [show n - g.stepCost y - k.stepCost z = n - (g.stepCost y + k.stepCost z) by omega]
            rfl)
      exact ((((r1.trans r2).trans r3).trans r4).trans r5).mono (by omega)
    · by_cases hg' : g.stepCost y ≤ n
      · have r2 := (hg y n (.clampF k z :: K)).1 hg'
        have r3 := Reaches.step (s := .ret (g.eval y) (n - g.stepCost y) (.clampF k z :: K)) rfl
        have r4 := (hk z (n - g.stepCost y) (.takeF (g.eval y) :: K)).2 (by omega)
        exact (((r1.trans r2).trans r3).trans r4).mono (by omega)
      · have r2 := (hg y n (.clampF k z :: K)).2 (by omega)
        exact (r1.trans r2).mono (by omega)
  | b :: x, n, K => by
    set L := recCost g h₀ h₁ k y x
    set F := recVal g h₀ h₁ k y x
    set inp := pairWords x (pairWords y F)
    set z := pairWords (b :: x) y
    set hb := cond b h₁ h₀
    have hcost : recCost g h₀ h₁ k y (b :: x) = L + (1 + (hb.stepCost inp + k.stepCost z)) := by
      simp only [recCost, lrnSteps, hb, stepCost_cond]
      rfl
    have hval : recVal g h₀ h₁ k y (b :: x) = (hb.eval inp).take (k.eval z).length := by
      simp only [recVal, clampRec_cons, hb, eval_cond]
      rfl
    rw [hcost, hval]
    have hbS : Sim hb := by cases b <;> assumption
    have ih := sim_rnd hg h0 h1 hk y x n (.roundF g h₀ h₁ k y b x :: K)
    have r1 := Reaches.step (s := .rnd g h₀ h₁ k y (b :: x) n K)
      (s' := .rnd g h₀ h₁ k y x n (.roundF g h₀ h₁ k y b x :: K)) rfl
    have hpop : ∀ m, astep (.ret F m (.roundF g h₀ h₁ k y b x :: K)) =
        tickTo 1 m fun m' => .ev hb inp m' (.clampF k z :: K) := fun _ => rfl
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · have r2 := ih.1 (by omega)
      have r3 := Reaches.step (s := .ret F (n - L) (.roundF g h₀ h₁ k y b x :: K))
        (s' := .ev hb inp (n - L - 1) (.clampF k z :: K)) (by rw [hpop, tickTo_of_le (by omega)])
      have r4 := (hbS inp (n - L - 1) (.clampF k z :: K)).1 (by omega)
      have r5 := Reaches.step (s := .ret (hb.eval inp) (n - L - 1 - hb.stepCost inp)
        (.clampF k z :: K)) rfl
      have r6 := (hk z (n - L - 1 - hb.stepCost inp) (.takeF (hb.eval inp) :: K)).1 (by omega)
      have r7 := Reaches.step (s := .ret (k.eval z) (n - L - 1 - hb.stepCost inp - k.stepCost z)
        (.takeF (hb.eval inp) :: K))
        (s' := .ret ((hb.eval inp).take (k.eval z).length)
          (n - (L + (1 + (hb.stepCost inp + k.stepCost z)))) K)
        (by rw [show n - L - 1 - hb.stepCost inp - k.stepCost z =
              n - (L + (1 + (hb.stepCost inp + k.stepCost z))) by omega]
            rfl)
      exact ((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).mono
        (by omega)
    · by_cases hL : L ≤ n
      · have r2 := ih.1 hL
        by_cases h1' : 1 ≤ n - L
        · have r3 := Reaches.step (s := .ret F (n - L) (.roundF g h₀ h₁ k y b x :: K))
            (s' := .ev hb inp (n - L - 1) (.clampF k z :: K))
            (by rw [hpop, tickTo_of_le h1'])
          by_cases hh : hb.stepCost inp ≤ n - L - 1
          · have r4 := (hbS inp (n - L - 1) (.clampF k z :: K)).1 hh
            have r5 := Reaches.step (s := .ret (hb.eval inp) (n - L - 1 - hb.stepCost inp)
              (.clampF k z :: K)) rfl
            have r6 := (hk z (n - L - 1 - hb.stepCost inp) (.takeF (hb.eval inp) :: K)).2
              (by omega)
            exact (((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).mono
              (by simp only [List.length_cons]; omega)
          · have r4 := (hbS inp (n - L - 1) (.clampF k z :: K)).2 (by omega)
            exact (((r1.trans r2).trans r3).trans r4).mono
              (by simp only [List.length_cons]; omega)
        · have r3 := Reaches.step (s := .ret F (n - L) (.roundF g h₀ h₁ k y b x :: K))
            (s' := .err) (by rw [hpop, tickTo_of_lt (by omega)])
          exact ((r1.trans r2).trans r3).mono (by simp only [List.length_cons]; omega)
      · have r2 := ih.2 (by omega)
        exact (r1.trans r2).mono (by simp only [List.length_cons]; omega)

end Rec

theorem sim_lrn {g h₀ h₁ k : WTerm} (hg : Sim g) (h0 : Sim h₀) (h1 : Sim h₁) (hk : Sim k) :
    Sim (.lrn g h₀ h₁ k) := by
  intro w n K
  have hcost : (WTerm.lrn g h₀ h₁ k).stepCost w =
      1 + w.length + recCost g h₀ h₁ k (pairSnd w) (pairFst w) := rfl
  have hval : (WTerm.lrn g h₀ h₁ k).eval w = recVal g h₀ h₁ k (pairSnd w) (pairFst w) := rfl
  rw [hcost, hval]
  have hs : astep (.ev (.lrn g h₀ h₁ k) w n K) = tickTo (1 + w.length) n
      fun m => .rnd g h₀ h₁ k (pairSnd w) (pairFst w) m K := rfl
  have hw := length_pair_le w
  have hr := sim_rnd hg h0 h1 hk (pairSnd w) (pairFst w) (n - (1 + w.length)) K
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · have r1 := Reaches.step (s' := .rnd g h₀ h₁ k (pairSnd w) (pairFst w) (n - (1 + w.length)) K)
      (by rw [hs, tickTo_of_le (by omega)])
    have r2 := hr.1 (by omega)
    rw [show n - (1 + w.length) - recCost g h₀ h₁ k (pairSnd w) (pairFst w) =
      n - (1 + w.length + recCost g h₀ h₁ k (pairSnd w) (pairFst w)) by omega] at r2
    exact (r1.trans r2).mono (by omega)
  · by_cases h0 : 1 + w.length ≤ n
    · have r1 := Reaches.step (s' := .rnd g h₀ h₁ k (pairSnd w) (pairFst w) (n - (1 + w.length)) K)
        (by rw [hs, tickTo_of_le h0])
      have r2 := hr.2 (by omega)
      exact (r1.trans r2).mono (by omega)
    · exact (Reaches.step (by rw [hs, tickTo_of_lt (by omega)])).mono (by omega)

/-- **Simulation**: every term is simulated by the machine. -/
theorem sim (t : WTerm) : Sim t := by
  induction t with
  | comp f g hf hg => exact sim_comp hf hg
  | pair f g hf hg => exact sim_pair hf hg
  | lrn g h₀ h₁ k hg h0 h1 hk => exact sim_lrn hg h0 h1 hk
  | _ => exact sim_leaf fun _ _ _ => rfl

/-- The final configuration of a run from `ev t x n []`. -/
def finalState (t : WTerm) (x : Word) (n : ℕ) : State :=
  if t.stepCost x ≤ n then .ret (t.eval x) (n - t.stepCost x) [] else .err

theorem astep_finalState (t : WTerm) (x : Word) (n : ℕ) :
    astep (finalState t x n) = finalState t x n := by
  unfold finalState
  split_ifs <;> rfl

/-- **The run is over after `4 (n + 1)` steps.** -/
theorem astep_iterate_eq (t : WTerm) (x : Word) (n M : ℕ) (hM : 4 * (n + 1) ≤ M) :
    astep^[M] (.ev t x n []) = finalState t x n := by
  have hR : Reaches M (.ev t x n []) (finalState t x n) := by
    unfold finalState
    split_ifs with h
    · exact ((sim t x n []).1 h).mono (by omega)
    · exact ((sim t x n []).2 (by omega)).mono hM
  obtain ⟨N, hN, e⟩ := hR
  obtain ⟨j, rfl⟩ : ∃ j, M = j + N := ⟨M - N, by omega⟩
  rw [Function.iterate_add_apply, e]
  exact Function.iterate_fixed (astep_finalState t x n) j

end PNP.Machine.CobhamFP.Universal
end

/-! ## Source file `CobhamLean/Machine/Universal/Bounds.lean` (module `CobhamLean.Machine.Universal.Bounds`). -/

section
/-!
# Lengths of the configurations of a run

On a run from `ev t x n₀ []`, every configuration satisfies `Good Lc n₀ U` with
`Lc = |t.encode|` and `U = 5 n₀ + |x| + 3`: stored codes are codes of subterms, returned
values and budgets are at most `n₀` (every value is charged before it is returned), and
inputs are at most `U`. A step pushes at most one frame. Hence after `j` steps the
configuration word has length at most `head + j · (2 F + 1)` (`length_encS_iterate_le`), with
`head` and `F` linear in `Lc + n₀ + U`.
-/

namespace PNP.Machine.CobhamFP.Universal

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith

/-- Length bounds on the fields of a frame. -/
def FrameOK (Lc n₀ U : ℕ) : Frame → Prop
  | .compF f => f.encode.length ≤ Lc
  | .pair1 g x => g.encode.length ≤ Lc ∧ x.length ≤ U
  | .pair2 v => v.length ≤ n₀
  | .roundF g h₀ h₁ k y _ x =>
    (WTerm.lrn g h₀ h₁ k).encode.length ≤ Lc ∧ y.length ≤ n₀ ∧ x.length ≤ n₀
  | .clampF k z => k.encode.length ≤ Lc ∧ z.length ≤ U
  | .takeF v => v.length ≤ n₀

/-- Length bounds on the fields of a configuration. -/
def Good (Lc n₀ U : ℕ) : State → Prop
  | .ev t x n K => t.encode.length ≤ Lc ∧ x.length ≤ U ∧ n ≤ n₀ ∧ ∀ fr ∈ K, FrameOK Lc n₀ U fr
  | .rnd g h₀ h₁ k y x n K => (WTerm.lrn g h₀ h₁ k).encode.length ≤ Lc ∧ y.length ≤ n₀ ∧
      x.length ≤ n₀ ∧ n ≤ n₀ ∧ ∀ fr ∈ K, FrameOK Lc n₀ U fr
  | .ret v n K => v.length ≤ n₀ ∧ n ≤ n₀ ∧ ∀ fr ∈ K, FrameOK Lc n₀ U fr
  | .err => True

/-- Number of frames. -/
def depth : State → ℕ
  | .ev _ _ _ K => K.length
  | .rnd _ _ _ _ _ _ _ K => K.length
  | .ret _ _ K => K.length
  | .err => 0

theorem depth_astep_le (s : State) : depth (astep s) ≤ depth s + 1 := by
  rcases s with ⟨t, x, n, K⟩ | ⟨g, h₀, h₁, k, y, x, n, K⟩ | ⟨v, n, K⟩ | _
  · rcases t with _ | _ | ⟨_ | _⟩ | _ | _ | _ | ⟨f, g⟩ | ⟨f, g⟩ | ⟨g, h₀, h₁, k⟩ <;>
      simp only [astep, tickTo] <;> split_ifs <;> simp [depth]
  · rcases x with _ | ⟨b, x⟩ <;> simp [astep, depth]
  · rcases K with _ | ⟨fr, K⟩
    · simp [astep, depth]
    · rcases fr with f | ⟨g, x⟩ | u | ⟨g, h₀, h₁, k, y, b, x⟩ | ⟨k, z⟩ | u <;>
        simp only [astep, tickTo] <;> (try split_ifs) <;> simp [depth] <;> omega
  · simp [astep, depth]

theorem depth_iterate_le (s : State) : ∀ j, depth (astep^[j] s) ≤ depth s + j
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    have := depth_astep_le (astep^[j] s)
    have := depth_iterate_le s j
    omega

theorem length_encode_lt (t : WTerm) : 0 < t.encode.length := by
  rw [WTerm.length_encode]; have := t.one_le_size; omega

theorem good_astep {Lc n₀ U : ℕ} (hU : 5 * n₀ + 3 ≤ U) (s : State) (h : Good Lc n₀ U s) :
    Good Lc n₀ U (astep s) := by
  rcases s with ⟨t, x, n, K⟩ | ⟨g, h₀, h₁, k, y, x, n, K⟩ | ⟨v, n, K⟩ | _
  · obtain ⟨ht, hx, hn, hK⟩ := h
    rcases t with _ | _ | ⟨_ | _⟩ | _ | _ | _ | ⟨f, g⟩ | ⟨f, g⟩ | ⟨g, h₀, h₁, k⟩ <;>
      simp only [astep, tickTo] <;> split_ifs with hc <;> simp only [Good] <;>
      simp only [WTerm.encode, List.length_append, List.length_cons, List.length_nil] at ht
    all_goals first
      | trivial
      | (refine ⟨by omega, by omega, hK⟩)
      | skip
    · refine ⟨by omega, by omega, by omega, ?_⟩
      intro fr hfr
      simp only [List.mem_cons] at hfr
      rcases hfr with rfl | hfr
      · simp only [FrameOK]; omega
      · exact hK fr hfr
    · refine ⟨by omega, by omega, by omega, ?_⟩
      intro fr hfr
      simp only [List.mem_cons] at hfr
      rcases hfr with rfl | hfr
      · simp only [FrameOK]; omega
      · exact hK fr hfr
    · have := length_pair_le x
      refine ⟨by simp only [WTerm.encode, List.length_append, List.length_cons,
        List.length_nil]; omega, by omega, by omega, by omega, hK⟩
  · obtain ⟨ht, hy, hx, hn, hK⟩ := h
    have hl : ∀ a b c d : WTerm, (WTerm.lrn a b c d).encode.length =
        4 + a.encode.length + b.encode.length + c.encode.length + d.encode.length := by
      intro a b c d; simp [WTerm.encode]; omega
    rcases x with _ | ⟨b, x⟩
    · simp only [astep, Good]
      rw [hl] at ht
      refine ⟨by omega, by omega, hn, ?_⟩
      intro fr hfr
      simp only [List.mem_cons] at hfr
      rcases hfr with rfl | hfr
      · simp only [FrameOK, pairWords_length, List.length_nil]; omega
      · exact hK fr hfr
    · simp only [astep, Good]
      simp only [List.length_cons] at hx
      refine ⟨ht, hy, by omega, hn, ?_⟩
      intro fr hfr
      simp only [List.mem_cons] at hfr
      rcases hfr with rfl | hfr
      · simp only [FrameOK]; exact ⟨ht, hy, by omega⟩
      · exact hK fr hfr
  · obtain ⟨hv, hn, hK⟩ := h
    rcases K with _ | ⟨fr, K⟩
    · exact ⟨hv, hn, hK⟩
    have hfr := hK fr (by simp)
    have hK' : ∀ fr' ∈ K, FrameOK Lc n₀ U fr' := fun fr' h' => hK fr' (by simp [h'])
    rcases fr with f | ⟨g, x⟩ | u | ⟨g, h₀, h₁, k, y, b, x⟩ | ⟨k, z⟩ | u <;>
      simp only [FrameOK] at hfr
    · exact ⟨hfr, by omega, hn, hK'⟩
    · refine ⟨hfr.1, hfr.2, hn, ?_⟩
      intro fr' h'
      simp only [List.mem_cons] at h'
      rcases h' with rfl | h'
      · simp only [FrameOK]; exact hv
      · exact hK' fr' h'
    · simp only [astep, tickTo]
      split_ifs with hc
      · exact ⟨by omega, by omega, hK'⟩
      · trivial
    · simp only [astep, tickTo]
      split_ifs with hc
      · obtain ⟨hl, hy, hx⟩ := hfr
        have hl' : (WTerm.lrn g h₀ h₁ k).encode.length =
            4 + g.encode.length + h₀.encode.length + h₁.encode.length + k.encode.length := by
          simp [WTerm.encode]; omega
        refine ⟨?_, ?_, by omega, ?_⟩
        · cases b <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
        · simp only [pairWords_length]; omega
        · intro fr' h'
          simp only [List.mem_cons] at h'
          rcases h' with rfl | h'
          · simp only [FrameOK, pairWords_length, List.length_cons]
            exact ⟨by omega, by omega⟩
          · exact hK' fr' h'
      · trivial
    · refine ⟨hfr.1, hfr.2, hn, ?_⟩
      intro fr' h'
      simp only [List.mem_cons] at h'
      rcases h' with rfl | h'
      · simp only [FrameOK]; exact hv
      · exact hK' fr' h'
    · simp only [astep]
      exact ⟨by simp only [List.length_take]; omega, hn, hK'⟩
  · trivial

theorem good_iterate {Lc n₀ U : ℕ} (hU : 5 * n₀ + 3 ≤ U) (s : State) (h : Good Lc n₀ U s) :
    ∀ j, Good Lc n₀ U (astep^[j] s)
  | 0 => h
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact good_astep hU _ (good_iterate hU s h j)

/-- Bound on the code of one frame. -/
def frameBound (Lc n₀ U : ℕ) : ℕ := 2 * Lc + U + 3 * n₀ + 10

/-- Bound on the configuration word without its stack. -/
def headBound (Lc n₀ U : ℕ) : ℕ := 2 * Lc + 2 * U + 2 * n₀ + 8

theorem length_encF_le {Lc n₀ U : ℕ} {fr : Frame} (h : FrameOK Lc n₀ U fr) :
    (encF fr).length ≤ frameBound Lc n₀ U := by
  rcases fr with f | ⟨g, x⟩ | u | ⟨g, h₀, h₁, k, y, b, x⟩ | ⟨k, z⟩ | u <;>
    simp only [FrameOK] at h <;>
    simp only [encF, frameBound, pairWords_length, List.length_cons, List.length_nil] <;> omega

theorem length_encK_le {Lc n₀ U : ℕ} : ∀ K : List Frame, (∀ fr ∈ K, FrameOK Lc n₀ U fr) →
    (encK K).length ≤ K.length * (2 * frameBound Lc n₀ U + 1)
  | [], _ => by simp [encK]
  | fr :: K, h => by
    have h1 := length_encF_le (h fr (by simp))
    have h2 := length_encK_le K fun fr' h' => h fr' (by simp [h'])
    simp only [encK, pairWords_length, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem length_encS_le {Lc n₀ U : ℕ} (hU : 5 * n₀ + 3 ≤ U) (s : State) (h : Good Lc n₀ U s) :
    (encS s).length ≤ headBound Lc n₀ U + depth s * (2 * frameBound Lc n₀ U + 1) := by
  rcases s with ⟨t, x, n, K⟩ | ⟨g, h₀, h₁, k, y, x, n, K⟩ | ⟨v, n, K⟩ | _
  · obtain ⟨ht, hx, hn, hK⟩ := h
    have := length_encK_le K hK
    simp only [encS, mk, unary, depth, headBound, pairWords_length, List.length_replicate,
      List.length_nil]
    omega
  · obtain ⟨ht, hy, hx, hn, hK⟩ := h
    have := length_encK_le K hK
    simp only [encS, mk, unary, depth, headBound, pairWords_length, List.length_replicate,
      List.length_nil, List.length_cons]
    omega
  · obtain ⟨hv, hn, hK⟩ := h
    have := length_encK_le K hK
    simp only [encS, mk, unary, depth, headBound, pairWords_length, List.length_replicate,
      List.length_nil, List.length_cons]
    omega
  · simp [encS, errW, headBound, depth]

/-- **Length of the configurations of a run.** -/
theorem length_encS_iterate_le (t : WTerm) (x : Word) (n₀ j : ℕ) :
    (encS (astep^[j] (.ev t x n₀ []))).length ≤
      headBound t.encode.length n₀ (5 * n₀ + x.length + 3) +
        j * (2 * frameBound t.encode.length n₀ (5 * n₀ + x.length + 3) + 1) := by
  have hU : 5 * n₀ + 3 ≤ 5 * n₀ + x.length + 3 := by omega
  have h0 : Good t.encode.length n₀ (5 * n₀ + x.length + 3) (.ev t x n₀ []) :=
    ⟨le_rfl, by omega, le_rfl, by simp⟩
  have hg := good_iterate hU _ h0 j
  have hd := depth_iterate_le (.ev t x n₀ []) j
  rw [show depth (State.ev t x n₀ []) = 0 from rfl, Nat.zero_add] at hd
  have := length_encS_le hU _ hg
  have := Nat.mul_le_mul_right (2 * frameBound t.encode.length n₀ (5 * n₀ + x.length + 3) + 1) hd
  omega

end PNP.Machine.CobhamFP.Universal
end

/-! ## Source file `CobhamLean/Machine/Universal.lean` (module `CobhamLean.Machine.Universal`). -/

section
/-!
# The universal step-clocked interpreter is a Cobham function

Input `w = pairWords c (pairWords x u)`: a code word `c` (decoded with `WTerm.decode`,
defaulting to `WTerm.id`), an argument `x`, and the budget in unary, `|u|`. Output: the
result of `WTerm.evalSteps |u| t x`, with `none` sent to `[]` and `some v` to `true :: v`.

**Main result**: `polyTime_universalSteps : PolyTime universalSteps`.

Proof. The stack machine of `Machine/Universal/Stack.lean` is started on the code
`runCode c` (`c` itself if it is a code, else the code of `id`; `runCode_eq`) and run for
`4 (|u| + 1)` steps (`Universal.astep_iterate_eq`), each step by the `PolyTime` word step
`Universal.uStep` (`uStep_encS`). The iteration uses `Arith.polyTime_iterW` on a *capped* step
`capStep`, which keeps a fixed cap word and refuses a step that would make the configuration
longer than the cap; capped iterates are short on every input, and on a run started with the
cap `200 (|w| + 1)²` the cap is never reached (`Universal.length_encS_iterate_le`).
-/

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith PNP.Machine.Loops

/-- On a genuine code with enough budget the interpreter returns the value of `eval`. -/
theorem universalSteps_encode (t : WTerm) (x u : Word) (hu : t.stepCost x ≤ u.length) :
    universalSteps (pairWords t.encode (pairWords x u)) = true :: t.eval x := by
  simp [universalSteps, WTerm.decode_encode, WTerm.evalSteps_complete hu, optWord]

/-- A concrete instance: `id` on `[true]` costs `3`, so with budget `3` the value is returned. -/
example : universalSteps (pairWords WTerm.id.encode (pairWords [true] [true, true, true])) =
    [true, true] :=
  universalSteps_encode WTerm.id [true] _ (by rfl : WTerm.id.stepCost [true] = 3).le

namespace Universal

/-! ### Capped iteration -/

/-- One step under the cap `pairFst w`: a step that would exceed the cap is not taken. -/
def capStep (w : Word) : Word :=
  pairWords (pairFst w) (ifLe (uStep (pairSnd w)) (pairFst w) (uStep (pairSnd w)) (pairSnd w))

theorem polyTime_capStep : PolyTime capStep :=
  polyTime_pair polyTime_pairFst (polyTime_ifLe (polyTime_comp polyTime_uStep polyTime_pairSnd)
    polyTime_pairFst (polyTime_comp polyTime_uStep polyTime_pairSnd) polyTime_pairSnd)

theorem iterate_capStep_shape (w : Word) : ∀ i, ∃ s, iterate capStep (i + 1) w =
    pairWords (pairFst w) s ∧ s.length ≤ max (pairSnd w).length (pairFst w).length
  | 0 => by
    refine ⟨_, rfl, ?_⟩
    unfold ifLe
    split_ifs <;> omega
  | i + 1 => by
    obtain ⟨s, hs, hl⟩ := iterate_capStep_shape w i
    rw [Loops.iterate_succ_apply', hs]
    refine ⟨ifLe (uStep s) (pairFst w) (uStep s) s,
      by simp only [capStep, pairFst_pairWords, pairSnd_pairWords], ?_⟩
    unfold ifLe
    split_ifs <;> omega

theorem length_iterate_capStep_le (x : Word) (i : ℕ) :
    (iterate capStep i x).length ≤ 3 * x.length + 1 := by
  rcases i with _ | i
  · simp only [iterate]; omega
  · obtain ⟨s, hs, hl⟩ := iterate_capStep_shape x i
    have := length_pair_le x
    rw [hs, pairWords_length]
    omega

theorem polyTime_iterW_capStep : PolyTime (iterW capStep) :=
  polyTime_iterW polyTime_capStep (B := fun n => 3 * n + 1)
    (((PolynomialBound.constant 3).mul PolynomialBound.identity).add
      (PolynomialBound.constant 1))
    fun x u i _ => (length_iterate_capStep_le x i).trans (by simp only [pairWords_length]; omega)

theorem iterate_capStep_eq (c : Word) : ∀ (j : ℕ) (s : Word),
    (∀ i < j, (uStep (iterate uStep i s)).length ≤ c.length) →
      iterate capStep j (pairWords c s) = pairWords c (iterate uStep j s)
  | 0, s, _ => rfl
  | j + 1, s, h => by
    have h0 := h 0 (by omega)
    simp only [iterate] at h0
    have hc : capStep (pairWords c s) = pairWords c (uStep s) := by
      simp only [capStep, pairFst_pairWords, pairSnd_pairWords, ifLe, h0, ite_true]
    rw [iterate_succ, hc]
    exact iterate_capStep_eq c j (uStep s) fun i hi => h (i + 1) (by omega)

theorem iterate_uStep_encS : ∀ (j : ℕ) (s : State), iterate uStep j (encS s) = encS (astep^[j] s)
  | 0, _ => rfl
  | j + 1, s => by
    rw [iterate_succ, uStep_encS, iterate_uStep_encS j, Function.iterate_succ_apply]

/-! ### The interpreter as a composition of `PolyTime` maps -/

/-- `k` copies of a word. -/
def copies : ℕ → Word → Word
  | 0, _ => []
  | k + 1, w => w ++ copies k w

theorem length_copies (w : Word) : ∀ k, (copies k w).length = k * w.length
  | 0 => by simp [copies]
  | k + 1 => by simp [copies, length_copies w k, Nat.succ_mul]; omega

theorem polyTime_copies : ∀ k, PolyTime (copies k)
  | 0 => polyTime_congr (fun _ => rfl) (polyTime_const [])
  | k + 1 => PolyTime.append polyTime_id (polyTime_copies k)

/-- The cap: `200 (|w| + 1)²` bits. -/
def capW (w : Word) : Word := List.replicate ((w.length + 1) * (200 * (w.length + 1))) true

theorem polyTime_capW : PolyTime capW := by
  have h := polyTime_comp polyTime_unaryMul
    (polyTime_pair (polyTime_cons true) (polyTime_comp (polyTime_copies 200) (polyTime_cons true)))
  refine polyTime_congr (fun w => ?_) h
  simp [capW, length_copies]

/-- The initial configuration. -/
def initW (w : Word) : Word :=
  mk [] (runCode (pairFst w)) (pairFst (pairSnd w)) (unary (pairSnd (pairSnd w)).length) []

theorem polyTime_initW : PolyTime initW :=
  polyTime_mk (polyTime_const _) (polyTime_comp polyTime_runCode polyTime_pairFst)
    (polyTime_comp polyTime_pairFst polyTime_pairSnd)
    (polyTime_comp polyTime_unaryLength (polyTime_comp polyTime_pairSnd polyTime_pairSnd))
    (polyTime_const _)

/-- The step counter: `4 (|u| + 1)` bits. -/
def ctrW (w : Word) : Word := copies 4 (true :: pairSnd (pairSnd w))

theorem polyTime_ctrW : PolyTime ctrW :=
  show PolyTime (fun w => copies 4 (true :: pairSnd (pairSnd w))) from polyTime_comp (polyTime_copies 4)
    (polyTime_comp (polyTime_cons true) (polyTime_comp polyTime_pairSnd polyTime_pairSnd))

/-- Read off the result of a final configuration. -/
def outW (s : Word) : Word := if fM s = [true, true] then true :: fB s else []

theorem polyTime_outW : PolyTime outW :=
  polyTime_ite_eq [true, true] polyTime_fM (polyTime_comp (polyTime_cons true) polyTime_fB)
    (polyTime_const [])

/-- The interpreter: run the capped machine, then read off the result. -/
def univW (w : Word) : Word :=
  outW (pairSnd (iterW capStep (pairWords (pairWords (capW w) (initW w)) (ctrW w))))

theorem polyTime_univW : PolyTime univW := by
  have h1 : PolyTime (fun w => pairWords (pairWords (capW w) (initW w)) (ctrW w)) :=
    polyTime_pair (polyTime_pair polyTime_capW polyTime_initW) polyTime_ctrW
  have h2 := polyTime_comp polyTime_iterW_capStep h1
  have h3 := polyTime_comp polyTime_pairSnd h2
  refine polyTime_congr (fun w => ?_) (polyTime_comp polyTime_outW h3)
  rw [univW]

theorem outW_encS_finalState (t : WTerm) (x : Word) (n : ℕ) :
    outW (encS (finalState t x n)) = optWord (WTerm.evalSteps n t x) := by
  rw [WTerm.evalSteps_eq]
  unfold finalState
  split_ifs <;> simp [outW, encS, errW, fM, fB, mk, optWord]

theorem univW_eq (w : Word) : univW w = universalSteps w := by
  set c := pairFst w
  set x := pairFst (pairSnd w)
  set u := pairSnd (pairSnd w)
  set t := (WTerm.decode c).getD WTerm.id
  set n := u.length
  have hinit : initW w = encS (.ev t x n []) := by
    simp only [initW, encS, encK, runCode_eq, c, t, x, n, u]
  have hctr : (ctrW w).length = 4 * (n + 1) := by
    simp [ctrW, length_copies, n, u]
  -- lengths of the parts of the input
  have hw1 := length_pair_le w
  have hw2 := length_pair_le (pairSnd w)
  have hLc : t.encode.length ≤ c.length + 4 := by
    rw [← runCode_eq]
    unfold runCode
    split_ifs <;> simp [WTerm.encode]
  set N := w.length
  have hcN : c.length + x.length + n ≤ N := by
    simp only [c, x, n, u, N]; omega
  -- the cap is never reached
  have hcap : ∀ i < 4 * (n + 1),
      (uStep (iterate uStep i (encS (.ev t x n [])))).length ≤ (capW w).length := by
    intro i hi
    rw [iterate_uStep_encS, uStep_encS, ← Function.iterate_succ_apply' astep]
    refine (length_encS_iterate_le t x n (i + 1)).trans ?_
    simp only [capW, List.length_replicate, headBound, frameBound]
    have h1 : i + 1 ≤ 4 * (N + 1) := by omega
    have h2 : 2 * (2 * t.encode.length + (5 * n + x.length + 3) + 3 * n + 10) + 1 ≤ 22 * N + 43 := by
      omega
    have h3 := Nat.mul_le_mul h1 h2
    nlinarith
  rw [univW, iterW, pairFst_pairWords, pairSnd_pairWords, hinit, hctr,
    iterate_capStep_eq _ _ _ hcap, pairSnd_pairWords, iterate_uStep_encS,
    astep_iterate_eq t x n _ le_rfl, outW_encS_finalState]
  rfl

end Universal

open Universal in
/-- **Universal clocked interpreter.** The map
`pairWords c (pairWords x u) ↦ optWord (evalSteps |u| ((decode c).getD id) x)` is computable
in polynomial time. -/
theorem polyTime_universalSteps : PolyTime universalSteps :=
  polyTime_congr univW_eq polyTime_univW

end PNP.Machine.CobhamFP
end

/-! ## Source file `CobhamLean/Machine/CobhamFailure.lean` (module `CobhamLean.Machine.CobhamFailure`). -/

section
/-!
# Separating properties of Cobham's class

A *closed invariant* is a property `P` of word functions with one closure field for each of the
nine constructors of `Cobham` (`Machine/Cobham.lean`), and the field `sat_fails`: the one-bit
indicator of SAT does not have `P`. By induction on `Cobham`, every Cobham function has `P`
(`cobham_sub_invariant`), so a closed invariant gives `¬ PEqNP`
(`not_pEqNP_of_worldInvariant`, through `pEqNP_iff_cobham_sat`). Conversely `P := Cobham` is a
closed invariant when `¬ PEqNP` (`exists_worldInvariant_of_not_pEqNP`). Hence
`not_pEqNP_iff_nonempty_worldInvariant : ¬ PEqNP ↔ Nonempty WorldInvariant`: the separating property
is exactly as strong as `P ≠ NP`.

`WorldClosed` is the closure pattern without `sat_fails`. The invariants that Cobham's class gives
for free (`PolyTime`, polynomial output length) are instances of `WorldClosed`
(`worldClosed_polyTime`, `worldClosed_lengthPoly`); the SAT indicator has polynomial output
length (`lengthPoly_satBit`), so that one is not a separating property.

`CobhamDepth k f` records Cobham derivations of depth `≤ k`, and
`cobham_iff_exists_depth : Cobham f ↔ ∃ k, CobhamDepth k f` (stages, for a saturation-style
separating property proved by induction on `k`).

These statements are reformulations of `¬ PEqNP`; none of them is asserted.
-/

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing

/-- **The closure pattern of Cobham's class**: one field per constructor of `Cobham`. -/
structure WorldClosed where
  /-- The property. -/
  P : (Word → Word) → Prop
  base_id : P fun x => x
  base_nil : P fun _ => []
  base_cons (b : Bool) : P fun x => b :: x
  base_fst : P pairFst
  base_snd : P pairSnd
  base_smash : P smash
  comp {f g : Word → Word} : P f → P g → P fun x => f (g x)
  pair {f g : Word → Word} : P f → P g → P fun x => pairWords (f x) (g x)
  lrn {g h₀ h₁ k : Word → Word} : P g → P h₀ → P h₁ → P k →
    (∀ x y, (recNotation g h₀ h₁ y x).length ≤ (k (pairWords x y)).length) →
    P fun w => recNotation g h₀ h₁ (pairSnd w) (pairFst w)

/-- The one-bit indicator of SAT (classical decision), as in `pEqNP_iff_cobham_sat`. -/
noncomputable def satIndicator (x : Word) : Word :=
  [@decide (SAT.SAT x) (Classical.propDecidable _)]

/-- **A separating property of Cobham's class**: a closed property that the SAT indicator lacks. -/
structure WorldInvariant extends WorldClosed where
  sat_fails : ¬ P satIndicator

/-- Every Cobham function has every closed property. -/
theorem WorldClosed.cobham_sub (I : WorldClosed) {f : Word → Word} (hf : Cobham f) : I.P f := by
  induction hf with
  | id => exact I.base_id
  | nil => exact I.base_nil
  | cons b => exact I.base_cons b
  | fst => exact I.base_fst
  | snd => exact I.base_snd
  | smash => exact I.base_smash
  | comp _ _ hf hg => exact I.comp hf hg
  | pair _ _ hf hg => exact I.pair hf hg
  | lrn _ _ _ _ hb hg hh₀ hh₁ hk => exact I.lrn hg hh₀ hh₁ hk hb

theorem cobham_sub_invariant (I : WorldInvariant) {f : Word → Word} (hf : Cobham f) : I.P f :=
  I.toWorldClosed.cobham_sub hf

/-- **A closed invariant gives `P ≠ NP`.** -/
theorem not_pEqNP_of_worldInvariant (I : WorldInvariant) : ¬ PEqNP := fun h =>
  I.sat_fails (cobham_sub_invariant I (pEqNP_iff_cobham_sat.1 h))

/-- `Cobham` itself is closed. -/
def worldClosed_cobham : WorldClosed where
  P := Cobham
  base_id := .id
  base_nil := .nil
  base_cons := .cons
  base_fst := .fst
  base_snd := .snd
  base_smash := .smash
  comp := .comp
  pair := .pair
  lrn := .lrn

/-- **Completeness**: if `P ≠ NP`, `Cobham` is a closed invariant. -/
theorem exists_worldInvariant_of_not_pEqNP (h : ¬ PEqNP) : Nonempty WorldInvariant :=
  ⟨{ worldClosed_cobham with sat_fails := fun hS => h (pEqNP_iff_cobham_sat.2 hS) }⟩

/-- **`P ≠ NP` iff Cobham's class has a separating property.** Neither side is asserted. -/
theorem not_pEqNP_iff_nonempty_worldInvariant : ¬ PEqNP ↔ Nonempty WorldInvariant :=
  ⟨exists_worldInvariant_of_not_pEqNP, fun ⟨I⟩ => not_pEqNP_of_worldInvariant I⟩

/-! ### Invariants Cobham's class gives for free -/

/-- Any property implied by `Cobham` gives a closed property `Cobham ∧ Q`. -/
def WorldClosed.ofImp (Q : (Word → Word) → Prop) (hQ : ∀ f, Cobham f → Q f) : WorldClosed where
  P f := Cobham f ∧ Q f
  base_id := ⟨.id, hQ _ .id⟩
  base_nil := ⟨.nil, hQ _ .nil⟩
  base_cons b := ⟨.cons b, hQ _ (.cons b)⟩
  base_fst := ⟨.fst, hQ _ .fst⟩
  base_snd := ⟨.snd, hQ _ .snd⟩
  base_smash := ⟨.smash, hQ _ .smash⟩
  comp hf hg := ⟨.comp hf.1 hg.1, hQ _ (.comp hf.1 hg.1)⟩
  pair hf hg := ⟨.pair hf.1 hg.1, hQ _ (.pair hf.1 hg.1)⟩
  lrn hg h₀ h₁ hk hb := ⟨.lrn hg.1 h₀.1 h₁.1 hk.1 hb, hQ _ (.lrn hg.1 h₀.1 h₁.1 hk.1 hb)⟩

/-- `PolyTime` is closed (Cobham's theorem, easy half), field by field. -/
def worldClosed_polyTime : WorldClosed where
  P := PolyTime
  base_id := polyTime_id
  base_nil := Arith.polyTime_nil
  base_cons := polyTime_cons
  base_fst := polyTime_pairFst
  base_snd := polyTime_pairSnd
  base_smash := Arith.polyTime_unaryMul
  comp := polyTime_comp
  pair := polyTime_pair
  lrn hg h₀ h₁ hk hb := polyTime_recNotation hg h₀ h₁ hk hb

/-- Polynomial output length. -/
def LengthPoly (f : Word → Word) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x, (f x).length ≤ p.eval x.length

theorem lengthPoly_of_cobham {f : Word → Word} (hf : Cobham f) : LengthPoly f := by
  obtain ⟨c, e, h⟩ := PolyTime.length_le (polyTime_of_cobham hf)
  refine ⟨Polynomial.X + 2 * (Polynomial.C c * (Polynomial.X + 1) ^ e), fun x => ?_⟩
  have := h x
  simp only [powerBound, Nat.pow_eq] at this
  simpa using this

/-- Polynomial output length, as a closed property of Cobham's class. -/
def worldClosed_lengthPoly : WorldClosed := WorldClosed.ofImp LengthPoly fun _ => lengthPoly_of_cobham

/-- The SAT indicator has polynomial (constant) output length: length growth is no failure
mode. -/
theorem lengthPoly_satBit : LengthPoly satIndicator :=
  ⟨1, fun x => by simp [satIndicator]⟩

/-! ### Stages: derivations of bounded depth -/

theorem CobhamDepth.succ {k : ℕ} {f : Word → Word} (h : CobhamDepth k f) :
    CobhamDepth (k + 1) f := by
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

theorem CobhamDepth.mono {k m : ℕ} {f : Word → Word} (h : CobhamDepth k f) (hkm : k ≤ m) :
    CobhamDepth m f := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem CobhamDepth.cobham {k : ℕ} {f : Word → Word} (h : CobhamDepth k f) : Cobham f := by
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

/-- **Cobham's class is the union of its stages.** -/
theorem cobham_iff_exists_depth {f : Word → Word} : Cobham f ↔ ∃ k, CobhamDepth k f := by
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
    exact ⟨max a b + 1, .comp (ha.mono (le_max_left _ _)) (hb.mono (le_max_right _ _))⟩
  | pair _ _ hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨max a b + 1, .pair (ha.mono (le_max_left _ _)) (hb.mono (le_max_right _ _))⟩
  | lrn _ _ _ _ hb hg hh₀ hh₁ hk =>
    obtain ⟨a, ha⟩ := hg
    obtain ⟨b, hb'⟩ := hh₀
    obtain ⟨c, hc⟩ := hh₁
    obtain ⟨d, hd⟩ := hk
    let m := max (max a b) (max c d)
    exact ⟨m + 1, .lrn (ha.mono (by omega)) (hb'.mono (by omega)) (hc.mono (by omega))
      (hd.mono (by omega)) hb⟩

/-- **Saturation separating property**: a property holding on every stage (proved by induction on
the stage) and failing for the SAT indicator gives `P ≠ NP`. -/
theorem not_pEqNP_of_stages (P : (Word → Word) → Prop) (hP : ∀ k f, CobhamDepth k f → P f)
    (hS : ¬ P satIndicator) : ¬ PEqNP := fun h => by
  obtain ⟨k, hk⟩ := cobham_iff_exists_depth.1 (pEqNP_iff_cobham_sat.1 h)
  exact hS (hP k _ hk)

end PNP.Machine.CobhamFP
end

/-! ## Source file `CobhamLean/Machine/NormalForm.lean` (module `CobhamLean.Machine.NormalForm`). -/

section
/-!
# A Kleene-style normal form for Cobham's class

Every Cobham function is one fixed Cobham program, the universal step-clocked interpreter
`universalSteps` (`Machine/Universal.lean`), applied to a constant code word and a polynomial
clock:

* `normalForm`: for every Cobham `f` there are a code word `c` and constants `a e` with
  `f x = optDecode (universalSteps ⟨c, ⟨x, 1^{a (|x| + 1)^e}⟩⟩)` for every `x`;
* `cobham_iff_normalForm`: the converse holds as well, so Cobham's class is exactly the set of
  such functions;
* `exists_depth_normalForm`: there is one `K` such that the reader `univOut = optDecode ∘
  universalSteps` has a Cobham derivation of depth `≤ K`, and every Cobham `f` is `univOut`
  after the input map `x ↦ ⟨c, ⟨x, clockWord a e x⟩⟩`.

**Consequence for depth hierarchies (no-go for stage-lift leaves).** The universal part has a
fixed depth `K`; what varies with `f` is only the input map, built from a constant word
(`cobham_const`, depth growing with `|c|`) and a clock (`pw`/`smash`, depth growing with `e`).
Hence a property of Cobham functions that is preserved by precomposition with
constant-plus-clock input maps and holds at depth `K` holds for every Cobham function. A
"stage-lift" argument that would separate a function from Cobham's class by climbing the depth
stages (`CobhamDepth`, `Machine/CobhamFailure.lean`) must therefore also separate it from these
input maps; depth alone carries no separating information. What is formal: the hierarchy that
counts only recursion nesting, `LrnStage`, collapses at one fixed level
(`lrnStage_collapse`, `Machine/FailureNoGo.lean`). The derivation-depth hierarchy `CobhamDepth`
itself does **not** collapse: every layer `CobhamDepth k` is a finite set of functions
(`cobhamDepth_finite`), so no single layer contains Cobham's class; the collapse above is only
modulo the constant-code and clock input maps.
-/

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith PNP.Machine.Loops

@[simp] theorem optDecode_optWord_some (v : Word) : optDecode (optWord (some v)) = v := rfl

@[simp] theorem length_clockWord (a e : ℕ) (x : Word) :
    (clockWord a e x).length = powerBound a e x.length := List.length_replicate ..

theorem polyTime_clockWord (a e : ℕ) : PolyTime (clockWord a e) := by
  have h := polyTime_comp polyTime_unaryLength
    (polyTime_comp (Universal.polyTime_copies a) (polyTime_of_cobham (cobham_pw e)))
  refine polyTime_congr (fun x => ?_) h
  simp [clockWord, Universal.length_copies, length_pw, powerBound_eq]

theorem cobham_clockWord (a e : ℕ) : Cobham (clockWord a e) :=
  cobham_of_polyTime (polyTime_clockWord a e)

theorem polyTime_univOut : PolyTime univOut :=
  polyTime_comp (g := List.tail) (f := universalSteps) polyTime_tail polyTime_universalSteps

theorem cobham_univOut : Cobham univOut := cobham_of_polyTime polyTime_univOut

/-- **Normal form.** Every Cobham function is the universal interpreter on a constant code and
a polynomial clock. -/
theorem normalForm {f : Word → Word} (hf : Cobham f) :
    ∃ (c : Word) (a e : ℕ), ∀ x,
      f x = optDecode (universalSteps (pairWords c (pairWords x (clockWord a e x)))) := by
  obtain ⟨t, rfl⟩ := exists_wterm_of_cobham hf
  obtain ⟨a, e, h⟩ := WTerm.exists_stepCost_le_powerBound t
  refine ⟨t.encode, a, e, fun x => ?_⟩
  rw [universalSteps_encode t x _ (by simpa using h x)]
  rfl

/-- **Cobham's class is the set of normal forms.** -/
theorem cobham_iff_normalForm {f : Word → Word} :
    Cobham f ↔ ∃ (c : Word) (a e : ℕ), ∀ x,
      f x = optDecode (universalSteps (pairWords c (pairWords x (clockWord a e x)))) := by
  refine ⟨normalForm, fun ⟨c, a, e, h⟩ => ?_⟩
  refine (Cobham.comp cobham_univOut (Cobham.pair (cobham_const c)
    (Cobham.pair Cobham.id (cobham_clockWord a e)))).congr fun x => ?_
  rw [h x]
  rfl

/-- **Fixed-depth universal part.** One depth `K` serves every Cobham function: `univOut` has a
derivation of depth `≤ K`, and each Cobham `f` is `univOut` after a constant-code-plus-clock
input map. -/
theorem exists_depth_normalForm :
    ∃ K, CobhamDepth K univOut ∧ ∀ f : Word → Word, Cobham f →
      ∃ (c : Word) (a e : ℕ), ∀ x, f x = univOut (pairWords c (pairWords x (clockWord a e x))) := by
  obtain ⟨K, hK⟩ := cobham_iff_exists_depth.1 cobham_univOut
  exact ⟨K, hK, fun _ hf => normalForm hf⟩

/-- An instance: the identity, as a normal form. -/
example : ∃ (c : Word) (a e : ℕ), ∀ x : Word,
    x = optDecode (universalSteps (pairWords c (pairWords x (clockWord a e x)))) :=
  normalForm Cobham.id

end PNP.Machine.CobhamFP
end

/-! ## Source file `CobhamLean/Machine/CobhamLevinT1.lean` (module `CobhamLean.Machine.CobhamLevinT1`). -/

section
/-!
# Clocked Levin search over Cobham terms: T1 and T2

`Machine/CobhamLevin.lean` defines the clocked Levin search `levin C K` over *single-tape
machines* (`decodeMachine (wordOfNat i)`). Its clock theorem `LevinClockTheorem` needs a
polynomial-time universal *machine* interpreter, which is not built. This file runs the same
search over *Cobham terms* (`WTerm.ofNat i`), with the universal step-clocked term interpreter
`universalSteps` of `Machine/Universal.lean`:

* `levinT C K φ`: for every program index `i < |φ| + C`, evaluate the term `WTerm.ofNat i` on
  `φ` with the step budget `C (|φ| + 1)^K` (`WTerm.evalSteps`); the value is `[true]` iff some
  returned value is a certificate accepted by the SAT verifier `SATVerifier.verify`.

Proved here, without hypotheses:

* **T1** `cobham_levinT : Cobham (levinT C K)` (and `polyTime_levinT`), via enumeration
  (`wordOfNat` computed by iterating a successor `succWord`), the universal interpreter, the
  SAT verifier as a polynomial-time indicator, and concatenation over a unary range
  (`Loops.polyTime_flatMapRange`);
* soundness `levinT_sound`, and `pEqNP_of_levinT_correct`: a correct `levinT C K` gives
  `PEqNP`, with no clock hypothesis;
* **T2** `levinT_optimality : PEqNP → ∃ C K, ∀ φ, levinT C K φ = satBit φ` and hence
  `pEqNP_iff_exists_levinT : PEqNP ↔ ∃ C K, ∀ φ, levinT C K φ = satBit φ`. Under `PEqNP`, a
  polynomial-time inverter of the SAT witness function (`OneWay.witnessFn`) exists
  (`OneWay.not_pEqNP_iff_exists_worstCaseOneWay''`); it gives a Cobham certificate finder, which
  is some term `WTerm.ofNat i₀` with cost `≤ a (|φ| + 1)^e`; then `C = a + i₀ + 1`, `K = e`.

Deviation from `levin`: the program range is `i < |φ| + C` (not `i < Nat.size T`), and each
program gets the whole budget (not Levin's share `T / 2^(i+1)`). Both versions are
polynomially clocked dovetailed searches over all programs; the weighting only affects the
constant in Levin's optimality, not T1 or T2. `LevinClockTheorem` for the machine form is not
derived here.
-/

namespace PNP.Machine.CobhamFP.Levin

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith PNP.Machine.Loops

/-! ### Enumeration of code words -/

/-- Successor in length-then-binary order: `wordOfNat (i + 1) = succWord (wordOfNat i)`. -/
def succWord : Word → Word
  | [] => [false]
  | false :: r => true :: r
  | true :: r => false :: succWord r

theorem natOfWord_succWord : ∀ w, natOfWord (succWord w) = natOfWord w + 1
  | [] => rfl
  | false :: r => by simp [succWord, natOfWord, Nat.bit]
  | true :: r => by
    simp only [succWord, natOfWord, Nat.bit, natOfWord_succWord r, Bool.cond_false, Bool.cond_true]
    omega

theorem natOfWord_iterate_succWord : ∀ i, natOfWord (iterate succWord i []) = i + 1
  | 0 => rfl
  | i + 1 => by
    rw [Loops.iterate_succ_apply', natOfWord_succWord, natOfWord_iterate_succWord i]

theorem wordOfNat_eq_iterate (i : ℕ) : wordOfNat i = iterate succWord i [] := by
  have h := wordOfNat_natOfWord (iterate succWord i [])
  rwa [natOfWord_iterate_succWord, Nat.add_sub_cancel] at h

theorem length_succWord_le : ∀ w, (succWord w).length ≤ w.length + 1
  | [] => by simp [succWord]
  | false :: r => by simp [succWord]
  | true :: r => by simpa [succWord] using length_succWord_le r

theorem recNotation_succWord (y : Word) : ∀ x,
    recNotation (fun _ => [false]) (fun s => true :: pairFst s)
      (fun s => false :: pairSnd (pairSnd s)) y x = succWord x
  | [] => rfl
  | false :: x => by simp [recNotation, succWord]
  | true :: x => by simp [recNotation, succWord, recNotation_succWord y x]

theorem cobham_succWord : Cobham succWord := by
  have h := Cobham.lrn (g := fun _ => [false]) (h₀ := fun s => true :: pairFst s)
    (h₁ := fun s => false :: pairSnd (pairSnd s)) (k := fun s => true :: pairFst s)
    (cobham_const _) (Cobham.comp (Cobham.cons true) Cobham.fst)
    (Cobham.comp (Cobham.cons false) (Cobham.comp Cobham.snd Cobham.snd))
    (Cobham.comp (Cobham.cons true) Cobham.fst) (fun x y => by
      rw [recNotation_succWord]
      simpa using length_succWord_le x)
  refine (Cobham.comp h (Cobham.pair Cobham.id Cobham.nil)).congr fun x => ?_
  simp [recNotation_succWord]

/-- `u ↦ wordOfNat |u|` is a Cobham function. -/
theorem cobham_wordOfNat_length : Cobham (fun u => wordOfNat u.length) := by
  have h := cobham_iterate cobham_succWord 1 (fun w => by simpa using length_succWord_le w)
  refine (Cobham.comp h (Cobham.pair Cobham.id Cobham.nil)).congr fun u => ?_
  simp [wordOfNat_eq_iterate]

/-! ### The term-form clocked search -/

theorem sat_of_tryTerm {φ : Word} {fuel i : ℕ} (h : tryTerm φ fuel i = true) : SAT.SAT φ := by
  unfold tryTerm at h
  split at h
  · exact SATVerifier.verify_sound h
  · exact absurd h (by simp)

/-- **Soundness**: if the search accepts, the instance is satisfiable. -/
theorem levinT_sound {C K : ℕ} {φ : Word} (h : levinT C K φ = [true]) : SAT.SAT φ := by
  simp only [levinT, List.cons.injEq, and_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨i, -, hi⟩ := h
  exact sat_of_tryTerm hi

theorem levinT_eq_false_of_not_sat {C K : ℕ} {φ : Word} (h : ¬ SAT.SAT φ) :
    levinT C K φ = [false] := by
  have : ¬ levinT C K φ = [true] := fun h' => h (levinT_sound h')
  simp only [levinT, List.cons.injEq, and_true] at this ⊢
  simpa using this

/-- `levinT C K` decides SAT iff it accepts every satisfiable instance. -/
theorem levinT_correct_iff (C K : ℕ) :
    (∀ φ, levinT C K φ = satBit φ) ↔ ∀ φ, SAT.SAT φ → levinT C K φ = [true] := by
  constructor
  · intro h φ hφ
    rw [h φ, satBit]
    simp [hφ]
  · intro h φ
    by_cases hφ : SAT.SAT φ
    · rw [h φ hφ, satBit]
      simp [hφ]
    · rw [levinT_eq_false_of_not_sat hφ, satBit]
      simp [hφ]

/-! ### T1: the search is a Cobham function -/

/-- The interpreter call for entry `w = ⟨φ, 1^i⟩`. -/
def entryRun (C K : ℕ) (w : Word) : Word :=
  universalSteps (pairWords (wordOfNat (pairSnd w).length)
    (pairWords (pairFst w) (clockWord C K (pairFst w))))

/-- The verifier's one-bit indicator. -/
noncomputable def verBit (w : Word) : Word :=
  [@decide (Accepts satVerifierMachine w) (Classical.propDecidable _)]

/-- One entry: `[true]` if the run returned an accepted certificate, else `[]`. -/
noncomputable def entry (C K : ℕ) (w : Word) : Word :=
  headCase (entryRun C K w) [] []
    (headCase (verBit (pairWords (pairFst w) (entryRun C K w).tail)) [] [] [true])

theorem polyTime_verBit : PolyTime verBit :=
  polyTime_indicator_of_inP ⟨satVerifierMachine, satVerifier_polynomial, fun _ => Iff.rfl⟩

theorem polyTime_entryRun (C K : ℕ) : PolyTime (entryRun C K) := by
  have h1 : PolyTime (fun w : Word => wordOfNat (pairSnd w).length) :=
    polyTime_comp (g := fun u => wordOfNat u.length) (f := pairSnd)
      (polyTime_of_cobham cobham_wordOfNat_length) polyTime_pairSnd
  have h2 : PolyTime (fun w : Word => clockWord C K (pairFst w)) :=
    polyTime_comp (g := clockWord C K) (f := pairFst) (polyTime_clockWord C K) polyTime_pairFst
  have h3 := polyTime_pair h1 (polyTime_pair polyTime_pairFst h2)
  exact polyTime_comp (g := universalSteps) polyTime_universalSteps h3

theorem polyTime_entry (C K : ℕ) : PolyTime (entry C K) :=
  polyTime_branchOn (polyTime_entryRun C K) (polyTime_const []) (polyTime_const [])
    (polyTime_branchOn (polyTime_comp polyTime_verBit (polyTime_pair polyTime_pairFst
      (polyTime_comp polyTime_tail (polyTime_entryRun C K))))
      (polyTime_const []) (polyTime_const []) (polyTime_const [true]))

theorem entry_eq (C K : ℕ) (φ : Word) (i : ℕ) :
    entry C K (pairWords φ (List.replicate i true)) =
      if tryTerm φ (powerBound C K φ.length) i then [true] else [] := by
  have hrun : entryRun C K (pairWords φ (List.replicate i true)) =
      optWord (WTerm.evalSteps (powerBound C K φ.length) (WTerm.ofNat i) φ) := by
    simp [entryRun, universalSteps, WTerm.ofNat]
  unfold entry tryTerm
  rw [hrun]
  rcases WTerm.evalSteps (powerBound C K φ.length) (WTerm.ofNat i) φ with _ | v
  · simp [optWord, headCase]
  · have hv := satVerifier_accepts_iff φ v
    by_cases hb : SATVerifier.verify φ v = true
    · simp [optWord, headCase, verBit, hv.2 hb, hb]
    · have : ¬ Accepts satVerifierMachine (pairWords φ v) := fun h => hb (hv.1 h)
      simp [optWord, headCase, verBit, this, hb]

theorem length_headCase_le {x e z o : Word} {n : ℕ} (he : e.length ≤ n) (hz : z.length ≤ n)
    (ho : o.length ≤ n) : (headCase x e z o).length ≤ n := by
  rcases x with _ | ⟨_ | _, _⟩ <;> assumption

theorem length_entry_le (C K : ℕ) (w : Word) : (entry C K w).length ≤ 1 :=
  length_headCase_le (by simp) (by simp) (length_headCase_le (by simp) (by simp) (by simp))

theorem flatMap_ite_eq_nil_iff (n : ℕ) (p : ℕ → Bool) :
    (List.range n).flatMap (fun i => if p i then [true] else []) = [] ↔
      (List.range n).any p = false := by
  simp only [List.flatMap_eq_nil_iff, List.mem_range, ite_eq_right_iff, List.any_eq_false]
  simp

theorem levinT_eq_headCase (C K : ℕ) (φ : Word) :
    levinT C K φ = headCase ((List.range (φ ++ List.replicate C true).length).flatMap
      fun i => entry C K (pairWords φ (List.replicate i true))) [false] [true] [true] := by
  simp only [entry_eq, List.length_append, List.length_replicate]
  set p := fun i => tryTerm φ (powerBound C K φ.length) i
  have hl : levinT C K φ = [(List.range (φ.length + C)).any p] := rfl
  rw [hl]
  cases hany : (List.range (φ.length + C)).any p
  · rw [(flatMap_ite_eq_nil_iff _ p).2 hany]
    rfl
  · have hne := mt (flatMap_ite_eq_nil_iff (φ.length + C) p).1 (by simp [hany])
    rcases hf : (List.range (φ.length + C)).flatMap (fun i => if p i then [true] else [])
      with _ | ⟨b, l⟩
    · exact absurd hf hne
    · cases b <;> simp [headCase]

/-- **T1 (term form)**: the clocked search over Cobham terms is polynomial-time. -/
theorem polyTime_levinT (C K : ℕ) : PolyTime (levinT C K) := by
  have hF := polyTime_flatMapRange (F := entry C K) (c := fun x => x ++ List.replicate C true)
    (polyTime_entry C K) (PolyTime.append polyTime_id (polyTime_const _))
    (PolynomialBound.constant 1) (fun _ _ _ => le_rfl) (fun x k => length_entry_le C K _)
  refine polyTime_congr (fun φ => (levinT_eq_headCase C K φ).symm) ?_
  exact polyTime_branchOn hF (polyTime_const _) (polyTime_const _) (polyTime_const _)

/-- **T1 (term form)**: `Cobham (levinT C K)`. -/
theorem cobham_levinT (C K : ℕ) : Cobham (levinT C K) := cobham_of_polyTime (polyTime_levinT C K)

/-- A correct term-form search gives `P = NP`; no clock hypothesis. -/
theorem pEqNP_of_levinT_correct {C K : ℕ} (h : ∀ φ, levinT C K φ = satBit φ) : PEqNP :=
  pEqNP_iff_cobham_sat.2 ((cobham_levinT C K).congr fun φ => by rw [h φ, satBit])

/-! ### T2: the hard half -/

/-- Under `PEqNP` a Cobham function finds SAT certificates. -/
theorem exists_cobham_certFinder (hP : PEqNP) :
    ∃ S : Word → Word, Cobham S ∧ ∀ φ, SAT.SAT φ → SATVerifier.verify φ (S φ) = true := by
  have hW : ¬ OneWay.WorstCaseOneWay (OneWay.witnessFn satVerifierMachine 1 1) :=
    fun h => OneWay.not_pEqNP_iff_exists_worstCaseOneWay''.2 ⟨_, h⟩ hP
  have hinv : ∃ g, PolyTime g ∧ OneWay.InvertsOnRange (OneWay.witnessFn satVerifierMachine 1 1) g := by
    by_contra hng
    exact hW ⟨OneWay.polyTime_witnessFn satVerifier_polynomial 1 1,
      OneWay.honest_witnessFn _ 1 1, hng⟩
  obtain ⟨g, hg, hgi⟩ := hinv
  refine ⟨fun φ => PreLang.pcSnd (g (true :: φ)), cobham_of_polyTime
    (polyTime_comp PreLang.polyTime_pcSnd (polyTime_comp hg (polyTime_cons true))), fun φ hφ => ?_⟩
  obtain ⟨w, hw, hv⟩ := SATVerifier.verify_complete hφ
  have hA := (satVerifier_accepts_iff φ w).2 hv
  have hw' : w.length ≤ powerBound 1 1 φ.length := by simp [powerBound_eq]; omega
  have hr := hgi _ ⟨_, OneWay.witnessFn_pairCode hw' hA⟩
  obtain ⟨w', hs, -, hA'⟩ := OneWay.witnessFn_eq_true_cons hr
  simp only [hs, (PreLang.pc_of_pairCode φ w').2.1]
  exact (satVerifier_accepts_iff φ w').1 hA'

/-- **T2, hard half (term form)**: if `P = NP`, some constants make `levinT C K` decide SAT.

Naming note: despite the name, this is the existence of constants `C K` for which `levinT C K`
is correct, not Levin's full optimality theorem (optimality up to a polynomial slowdown
against every SAT certificate finder), which is not stated here. -/
theorem levinT_optimality (hP : PEqNP) : ∃ C K, ∀ φ, levinT C K φ = satBit φ := by
  obtain ⟨S, hS, hSv⟩ := exists_cobham_certFinder hP
  obtain ⟨t, rfl⟩ := exists_wterm_of_cobham hS
  obtain ⟨a, e, hc⟩ := WTerm.exists_stepCost_le_powerBound t
  set i₀ := natOfWord t.encode - 1
  refine ⟨a + i₀ + 1, e, (levinT_correct_iff _ _).2 fun φ hφ => ?_⟩
  simp only [levinT, List.cons.injEq, and_true, List.any_eq_true, List.mem_range]
  refine ⟨i₀, by omega, ?_⟩
  have hcost : t.stepCost φ ≤ powerBound (a + i₀ + 1) e φ.length :=
    (hc φ).trans (by simp only [powerBound_eq]; exact Nat.mul_le_mul_right _ (by omega))
  unfold tryTerm
  rw [WTerm.ofNat_natOfWord_encode, WTerm.evalSteps_complete hcost]
  exact hSv φ hφ

/-- **T2 (term form)**: `P = NP` iff some clocked term search decides SAT. Unconditional. -/
theorem pEqNP_iff_exists_levinT : PEqNP ↔ ∃ C K, ∀ φ, levinT C K φ = satBit φ :=
  ⟨levinT_optimality, fun ⟨_, _, h⟩ => pEqNP_of_levinT_correct h⟩

end PNP.Machine.CobhamFP.Levin
end

/-! ## Source file `CobhamLean/Machine/SatBit.lean` (module `CobhamLean.Machine.SatBit`). -/

section
/-!
# The two names of the SAT indicator

`Levin.satBit` (`Machine/CobhamLevin.lean`) and `satIndicator` (`Machine/CobhamFailure.lean`)
are the same function, the one-bit classical indicator of SAT. The definitions are kept apart
(both are used by proved statements); this file records that they agree.
-/

namespace PNP.Machine.CobhamFP

/-- `Levin.satBit` and `satIndicator` are the same function. -/
theorem satBit_eq_satIndicator : Levin.satBit = satIndicator := rfl

end PNP.Machine.CobhamFP
end

/-! ## Source file `CobhamLean/Machine/FailureChain.lean` (module `CobhamLean.Machine.FailureChain`). -/

section
/-!
# A chain of bridges below `Nonempty WorldInvariant`

`Nonempty WorldInvariant` is equivalent to `¬ PEqNP`
(`not_pEqNP_iff_nonempty_worldInvariant`). This file states sufficient conditions for it and
proves every bridge between them; it contains no `sorry`. None of the conditions is asserted.

* **Entry points.** `FailureTarget` (a word function whose non-membership in Cobham's class
  gives a closed invariant) and `InverterTarget` (a function with no Cobham inverter on its
  range gives a closed invariant). Hubs: one-query reductions to the SAT indicator
  (`FailureTarget.ofOracle`, `FailureTarget.ofReduction`), languages in NP
  (`FailureTarget.ofInNP`), NP-complete languages with the converse
  (`ExactFailureTarget.ofNPComplete`), honest Cobham functions (`InverterTarget.ofHonest`).
  Instances: SAT, 3-SAT, `xorF` (exact), the witness function of any polynomial-time verifier.
* **Refuter form.** `Refuter F`: every Cobham program `t : WTerm` errs on some input; it is
  `¬ Cobham F` (`refuter_iff_not_cobham`), so `Refuter satIndicator ↔ ¬ PEqNP`. The inverter
  version is `InverterRefuter`. The constructive form `WorldRefuter` (a Cobham map from codes
  to failing inputs) implies `Refuter` (`WorldRefuter.refuter`).
* **Stages.** `¬ Cobham F ↔ ∀ k, ¬ CobhamDepth k F`. The SAT indicator is in no stage of
  depth `0` or `1` (`not_depth_zero_sat`, `not_depth_one_sat`); at every depth the pairing and
  base cases are excluded and the recursion case is restricted (`lrn_base_of_eq_sat`), so the
  lift from depth `k` to `k + 1` reduces to the composition and recursion cases
  (`not_depth_sat_of_lifts`).
* **Measures.** `BoundedMeasure`, a measure with one closure field per constructor and a SAT
  field; `nonempty_boundedMeasure_iff` shows the template is exactly as strong as `¬ PEqNP`.

Neither `PEqNP` nor its negation is asserted.
-/

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.OneWay

noncomputable section

/-! ### Entry points -/

theorem satIndicator_eq_indicator : satIndicator = indicator SAT.SAT := rfl

theorem cobham_indicator_iff (L : Language) : Cobham (indicator L) ↔ InP L :=
  (inP_iff_cobham L).symm

theorem nonempty_worldInvariant_iff : Nonempty WorldInvariant ↔ ¬ PEqNP :=
  not_pEqNP_iff_nonempty_worldInvariant.symm

theorem cobham_satIndicator_of_pEqNP (h : PEqNP) : Cobham satIndicator :=
  pEqNP_iff_cobham_sat.1 h

/-- **An entry point**: a word function `F` such that `F ∉ Cobham` gives a closed invariant. -/
structure FailureTarget where
  /-- The target function. -/
  F : Word → Word
  /-- The proved bridge. -/
  bridge : ¬ Cobham F → Nonempty WorldInvariant

/-- An entry point with the converse bridge: `F ∉ Cobham` is equivalent to `¬ PEqNP`. -/
structure ExactFailureTarget extends FailureTarget where
  /-- The converse bridge. -/
  exact : Nonempty WorldInvariant → ¬ Cobham F

/-- **An inverter entry point**: no Cobham function inverts `f` on its range gives a closed
invariant. -/
structure InverterTarget where
  /-- The target function. -/
  f : Word → Word
  /-- The proved bridge. -/
  bridge : (¬ ∃ g, Cobham g ∧ InvertsOnRange f g) → Nonempty WorldInvariant

/-- **Hub: one SAT query.** If `F x = G (pairWords x (satIndicator (r x)))` with `G`, `r` in
Cobham's class, then `F ∉ Cobham` gives a closed invariant. -/
def FailureTarget.ofOracle (F G r : Word → Word) (hG : Cobham G) (hr : Cobham r)
    (hF : ∀ x, F x = G (pairWords x (satIndicator (r x)))) : FailureTarget where
  F := F
  bridge hn := nonempty_worldInvariant_iff.2 fun hP => hn <| by
    have hS := cobham_satIndicator_of_pEqNP hP
    rw [show F = fun x => G (pairWords x (satIndicator (r x))) from funext hF]
    exact Cobham.comp hG (Cobham.pair Cobham.id (Cobham.comp hS hr))

/-- **Hub: many-one reduction to SAT.** `F = satIndicator ∘ r` with `r` in Cobham's class. -/
def FailureTarget.ofReduction (F r : Word → Word) (hr : Cobham r)
    (hF : ∀ x, F x = satIndicator (r x)) : FailureTarget :=
  FailureTarget.ofOracle F pairSnd r Cobham.snd hr fun x => by simp [hF]

/-- **Hub (dual): any language in NP.** If `L ∈ NP`, its indicator outside Cobham's class
gives a closed invariant. -/
def FailureTarget.ofInNP (L : Language) (hL : InNP L) : FailureTarget where
  F := indicator L
  bridge hn := nonempty_worldInvariant_iff.2 fun hP =>
    hn ((cobham_indicator_iff L).2 ((pEqNP_iff.1 hP) L hL))

/-- **Hub: NP-complete languages**, with the converse. -/
def ExactFailureTarget.ofNPComplete (H : Language) (hH : NPComplete H) :
    ExactFailureTarget where
  toFailureTarget := FailureTarget.ofInNP H hH.1
  exact hI hc := nonempty_worldInvariant_iff.1 hI
    ((inP_iff_pEqNP_of_npComplete hH).1 ((cobham_indicator_iff H).1 hc))

/-- Entry point: the SAT indicator (exact). -/
def satTarget : ExactFailureTarget := ExactFailureTarget.ofNPComplete SAT.SAT sat_np_complete

theorem satTarget_F : satTarget.F = satIndicator := rfl

/-- Entry point: the 3-SAT indicator (exact). -/
def threeSATTarget : ExactFailureTarget :=
  ExactFailureTarget.ofNPComplete SAT.ThreeSAT threeSAT_np_complete

/-- **Hub: honest Cobham functions.** An honest Cobham function with no Cobham inverter on its
range is worst-case one-way, hence gives a closed invariant. -/
def InverterTarget.ofHonest (f : Word → Word) (hf : Cobham f) (hh : Honest f) :
    InverterTarget where
  f := f
  bridge hn := nonempty_worldInvariant_iff.2 <| PreLang.not_pEqNP_of_worstCaseOneWay' <|
    (worstCaseOneWay_iff_cobham f).2 ⟨hf, hh, hn⟩

/-- Entry point: the subset-sum map `xorF`. -/
def xorFTarget : InverterTarget :=
  InverterTarget.ofHonest SSX.xorF (cobham_iff_polyTime.2 XorF.polyTime_xorF) SSX.honest_xorF

/-- `xorFTarget` is exact: its failure is equivalent to `¬ PEqNP`. -/
theorem xorFTarget_exact :
    (¬ ∃ g, Cobham g ∧ InvertsOnRange SSX.xorF g) ↔ Nonempty WorldInvariant :=
  not_pEqNP_iff_no_cobham_inverter_xorF.symm.trans not_pEqNP_iff_nonempty_worldInvariant

/-- Entry point: the witness function of a polynomial-time verifier (SAT search, when `M` is
a SAT verifier, e.g. the one of `satWitnessPolyTime`). -/
def witnessTarget {M : Machine} (hM : PolynomialTimeMachine M) (c k : ℕ) : InverterTarget :=
  InverterTarget.ofHonest (witnessFn M c k) (cobham_iff_polyTime.2 (polyTime_witnessFn hM c k))
    (honest_witnessFn M c k)

/-! ### Refuter form -/

/-- **Refuter form**: every Cobham program errs on some input. -/
def Refuter (F : Word → Word) : Prop :=
  ∀ t : WTerm, ∃ x, t.eval x ≠ F x

theorem refuter_iff_not_cobham (F : Word → Word) : Refuter F ↔ ¬ Cobham F := by
  rw [cobham_iff_exists_wterm]
  simp only [Refuter, not_exists, ne_eq, funext_iff, not_forall]

theorem refuter_sat_iff : Refuter satIndicator ↔ ¬ PEqNP :=
  (refuter_iff_not_cobham _).trans (not_congr pEqNP_iff_cobham_sat.symm)

theorem refuter_sat_iff_nonempty : Refuter satIndicator ↔ Nonempty WorldInvariant :=
  refuter_sat_iff.trans not_pEqNP_iff_nonempty_worldInvariant

theorem FailureTarget.of_refuter (T : FailureTarget) (h : Refuter T.F) :
    Nonempty WorldInvariant :=
  T.bridge ((refuter_iff_not_cobham _).1 h)

theorem ExactFailureTarget.refuter_iff (T : ExactFailureTarget) :
    Refuter T.F ↔ Nonempty WorldInvariant :=
  (refuter_iff_not_cobham _).trans ⟨T.bridge, T.exact⟩

/-- Refuter form for inverters: every Cobham program fails to invert `f` on some point of the
range. -/
def InverterRefuter (f : Word → Word) : Prop :=
  ∀ t : WTerm, ∃ y ∈ Set.range f, f (t.eval y) ≠ y

theorem inverterRefuter_iff (f : Word → Word) :
    InverterRefuter f ↔ ¬ ∃ g, Cobham g ∧ InvertsOnRange f g := by
  constructor
  · rintro h ⟨g, hg, hinv⟩
    obtain ⟨t, rfl⟩ := exists_wterm_of_cobham hg
    obtain ⟨y, hy, hne⟩ := h t
    exact hne (hinv y hy)
  · intro h t
    by_contra hc
    simp only [not_exists, not_and, ne_eq, not_not] at hc
    exact h ⟨t.eval, cobham_eval t, hc⟩

theorem InverterTarget.of_refuter (T : InverterTarget) (h : InverterRefuter T.f) :
    Nonempty WorldInvariant :=
  T.bridge ((inverterRefuter_iff _).1 h)

theorem inverterRefuter_xorF_iff : InverterRefuter SSX.xorF ↔ Nonempty WorldInvariant :=
  (inverterRefuter_iff _).trans xorFTarget_exact

/-- **Constructive refuter**: one Cobham map `R` sends the code of every Cobham program to an
input on which that program errs. -/
def WorldRefuter (F : Word → Word) : Prop :=
  ∃ R : Word → Word, Cobham R ∧ ∀ c t, WTerm.decode c = some t → t.eval (R c) ≠ F (R c)

theorem WorldRefuter.refuter {F : Word → Word} (h : WorldRefuter F) : Refuter F := by
  obtain ⟨R, -, hR⟩ := h
  exact fun t => ⟨R t.encode, hR _ t (WTerm.decode_encode t)⟩

/-! ### Stages -/

theorem not_cobham_iff_stages (F : Word → Word) : ¬ Cobham F ↔ ∀ k, ¬ CobhamDepth k F := by
  rw [cobham_iff_exists_depth, not_exists]

/-- **Bridge: all stages miss SAT.** -/
theorem nonempty_worldInvariant_of_stages (h : ∀ k, ¬ CobhamDepth k satIndicator) :
    Nonempty WorldInvariant :=
  satTarget.bridge ((not_cobham_iff_stages _).2 h)

/-! #### Values of the SAT indicator -/

theorem sat_false : SAT.SAT [false] := by
  have h : SAT.encode [] = [false] := by decide
  rw [← h, SAT.SAT_encode_iff]
  exact SAT.satisfiable_empty

theorem not_sat_true_false_false : ¬ SAT.SAT [true, false, false] := by
  have h : SAT.encode [[]] = [true, false, false] := by decide
  rw [← h, SAT.SAT_encode_iff]
  exact SAT.not_satisfiable_empty_clause []

/-- A code starting with `false` is the code of the empty formula. -/
theorem sat_false_cons_iff (y : Word) : SAT.SAT (false :: y) ↔ y = [] := by
  constructor
  · rintro ⟨f, hf, -⟩
    cases f with
    | nil =>
      have h : SAT.encode [] = [false] := by decide
      rw [h] at hf
      exact (List.cons.inj hf).2.symm
    | cons c f =>
      simp [SAT.encode, SAT.writeList, SAT.writeNat] at hf
  · rintro rfl
    exact sat_false

theorem satIndicator_of_sat {x : Word} (h : SAT.SAT x) : satIndicator x = [true] := by
  simp [satIndicator, h]

theorem satIndicator_of_not_sat {x : Word} (h : ¬ SAT.SAT x) : satIndicator x = [false] := by
  simp [satIndicator, h]

theorem satIndicator_false : satIndicator [false] = [true] := satIndicator_of_sat sat_false

theorem satIndicator_true_false_false : satIndicator [true, false, false] = [false] :=
  satIndicator_of_not_sat not_sat_true_false_false

theorem length_satIndicator (x : Word) : (satIndicator x).length = 1 := rfl

/-! #### Stage `0` -/

/-- Every depth-`0` function has an output of length `≠ 1`. -/
theorem exists_length_ne_one_of_depth_zero {f : Word → Word} (h : CobhamDepth 0 f) :
    ∃ x, (f x).length ≠ 1 := by
  cases h with
  | id => exact ⟨[], by simp⟩
  | nil => exact ⟨[], by simp⟩
  | cons b => exact ⟨[true], by simp⟩
  | fst => exact ⟨[], by decide⟩
  | snd => exact ⟨[], by decide⟩
  | smash => exact ⟨[], by decide⟩

theorem ne_satIndicator_of_length {f : Word → Word} (h : ∃ x, (f x).length ≠ 1) :
    f ≠ satIndicator := by
  rintro rfl
  obtain ⟨x, hx⟩ := h
  exact hx (length_satIndicator x)

/-- **(S0) SAT is not at depth `0`.** -/
theorem not_depth_zero_sat : ¬ CobhamDepth 0 satIndicator := fun h =>
  ne_satIndicator_of_length (exists_length_ne_one_of_depth_zero h) rfl

/-! #### Inversion at depth `k + 1` -/

/-- The recursion function of `Cobham.lrn`. -/
def lrnFun (g h₀ h₁ : Word → Word) (w : Word) : Word := recNotation g h₀ h₁ (pairSnd w) (pairFst w)

/-- A depth-`(k + 1)` function is a base function, a composition, a pairing, or a recursion of
depth-`k` functions. -/
theorem CobhamDepth.inv_succ {k : ℕ} {f : Word → Word} (h : CobhamDepth (k + 1) f) :
    (∃ x, (f x).length ≠ 1) ∨
    (∃ f₁ g₁, CobhamDepth k f₁ ∧ CobhamDepth k g₁ ∧ f = fun x => f₁ (g₁ x)) ∨
    (∃ f₁ g₁, CobhamDepth k f₁ ∧ CobhamDepth k g₁ ∧ f = fun x => pairWords (f₁ x) (g₁ x)) ∨
    (∃ g h₀ h₁ b, CobhamDepth k g ∧ CobhamDepth k h₀ ∧ CobhamDepth k h₁ ∧ CobhamDepth k b ∧
      (∀ x y, (recNotation g h₀ h₁ y x).length ≤ (b (pairWords x y)).length) ∧
      f = lrnFun g h₀ h₁) := by
  cases h with
  | id => exact Or.inl (exists_length_ne_one_of_depth_zero (.id 0))
  | nil => exact Or.inl (exists_length_ne_one_of_depth_zero (.nil 0))
  | cons _ b => exact Or.inl (exists_length_ne_one_of_depth_zero (.cons 0 b))
  | fst => exact Or.inl (exists_length_ne_one_of_depth_zero (.fst 0))
  | snd => exact Or.inl (exists_length_ne_one_of_depth_zero (.snd 0))
  | smash => exact Or.inl (exists_length_ne_one_of_depth_zero (.smash 0))
  | comp hf hg => exact Or.inr (Or.inl ⟨_, _, hf, hg, rfl⟩)
  | pair hf hg => exact Or.inr (Or.inr (Or.inl ⟨_, _, hf, hg, rfl⟩))
  | lrn hg h₀ h₁ hb hs => exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, hg, h₀, h₁, hb, hs, rfl⟩))

/-- **Pairing case (all depths)**: a pairing is never the SAT indicator. -/
theorem pair_ne_satIndicator (f g : Word → Word) :
    (fun x => pairWords (f x) (g x)) ≠ satIndicator := by
  intro h
  have h1 := congrFun h [false]
  simp only [satIndicator_false] at h1
  have hl := congrArg List.length h1
  simp only [pairWords_length, List.length_cons, List.length_nil] at hl
  have ha : f [false] = [] := List.length_eq_zero_iff.1 (by omega)
  have hb : g [false] = [] := List.length_eq_zero_iff.1 (by omega)
  rw [ha, hb] at h1
  exact absurd h1 (by decide)

/-- **Recursion case (all depths)**: if a recursion is the SAT indicator, its base function
`g` is the indicator of `{[]}`. -/
theorem lrn_base_of_eq_sat {g h₀ h₁ : Word → Word} (h : lrnFun g h₀ h₁ = satIndicator)
    (y : Word) : g y = if y = [] then [true] else [false] := by
  have h1 := congrFun h (pairWords [] y)
  have hp : pairWords [] y = false :: y := by simp [pairWords]
  simp only [lrnFun, pairFst_pairWords, pairSnd_pairWords, recNotation] at h1
  rw [h1, hp]
  by_cases hy : y = []
  · simp only [hy, ↓reduceIte]
    exact satIndicator_of_sat ((sat_false_cons_iff []).2 rfl)
  · simp only [hy, ↓reduceIte]
    exact satIndicator_of_not_sat (fun hs => hy ((sat_false_cons_iff y).1 hs))

/-! #### Stage `1` -/

/-- A composition of two depth-`0` functions errs on `[false]` or `[true, false, false]`. -/
theorem comp_depth_zero_ne_sat {f g : Word → Word} (hf : CobhamDepth 0 f)
    (hg : CobhamDepth 0 g) : (fun x => f (g x)) ≠ satIndicator := by
  intro h
  have h1 := congrFun h [false]
  have h2 := congrFun h [true, false, false]
  simp only [satIndicator_false, satIndicator_true_false_false] at h1 h2
  revert h1 h2
  cases hf <;> cases hg
  all_goals (try cases ‹Bool›)
  all_goals (try cases ‹Bool›)
  all_goals decide

/-- A depth-`0` function is not the indicator of `{[]}`. -/
theorem depth_zero_ne_emptyIndicator {g : Word → Word} (hg : CobhamDepth 0 g) :
    ¬ ∀ y, g y = if y = [] then [true] else [false] := by
  intro h
  have h1 := h []
  have h2 := h [false]
  simp only [↓reduceIte, reduceCtorEq] at h1 h2
  revert h1 h2
  cases hg
  all_goals (try cases ‹Bool›)
  all_goals decide

/-- **(S1) SAT is not at depth `1`.** -/
theorem not_depth_one_sat : ¬ CobhamDepth 1 satIndicator := by
  intro h
  rcases CobhamDepth.inv_succ h with hb | ⟨f, g, hf, hg, he⟩ | ⟨f, g, -, -, he⟩ |
      ⟨g, h₀, h₁, b, hg, -, -, -, -, he⟩
  · exact ne_satIndicator_of_length hb rfl
  · exact comp_depth_zero_ne_sat hf hg he.symm
  · exact pair_ne_satIndicator f g he.symm
  · exact depth_zero_ne_emptyIndicator hg (lrn_base_of_eq_sat he.symm)

/-! #### The lift from depth `k` to `k + 1` -/

/-- **Composition lift at depth `k`**: if SAT is not at depth `k`, no composition of two
depth-`k` functions is the SAT indicator. -/
def LiftComp (k : ℕ) : Prop :=
  ¬ CobhamDepth k satIndicator → ∀ f g, CobhamDepth k f → CobhamDepth k g →
    (fun x => f (g x)) ≠ satIndicator

/-- **Recursion lift at depth `k`**: if SAT is not at depth `k`, no recursion of depth-`k`
functions whose base function is the indicator of `{[]}` (forced by `lrn_base_of_eq_sat`) is
the SAT indicator. -/
def LiftLrn (k : ℕ) : Prop :=
  ¬ CobhamDepth k satIndicator → ∀ g h₀ h₁ b, CobhamDepth k g → CobhamDepth k h₀ →
    CobhamDepth k h₁ → CobhamDepth k b →
    (∀ x y, (recNotation g h₀ h₁ y x).length ≤ (b (pairWords x y)).length) →
    (∀ y, g y = if y = [] then [true] else [false]) →
    lrnFun g h₀ h₁ ≠ satIndicator

/-- **The stage lift reduces to the two cases.** -/
theorem not_depth_succ_sat {k : ℕ} (hc : LiftComp k) (hl : LiftLrn k)
    (hk : ¬ CobhamDepth k satIndicator) : ¬ CobhamDepth (k + 1) satIndicator := by
  intro h
  rcases CobhamDepth.inv_succ h with hb | ⟨f, g, hf, hg, he⟩ | ⟨f, g, -, -, he⟩ |
      ⟨g, h₀, h₁, b, hg, hh₀, hh₁, hb, hs, he⟩
  · exact ne_satIndicator_of_length hb rfl
  · exact hc hk f g hf hg he.symm
  · exact pair_ne_satIndicator f g he.symm
  · exact hl hk g h₀ h₁ b hg hh₀ hh₁ hb hs (lrn_base_of_eq_sat he.symm) he.symm

/-- **Bridge: the two lifts from depth `1` on give every stage.** -/
theorem not_depth_sat_of_lifts (hc : ∀ k, 1 ≤ k → LiftComp k) (hl : ∀ k, 1 ≤ k → LiftLrn k) :
    ∀ k, ¬ CobhamDepth k satIndicator
  | 0 => not_depth_zero_sat
  | 1 => not_depth_one_sat
  | k + 2 => not_depth_succ_sat (hc (k + 1) (by omega)) (hl (k + 1) (by omega))
      (not_depth_sat_of_lifts hc hl (k + 1))

theorem nonempty_worldInvariant_of_lifts (hc : ∀ k, 1 ≤ k → LiftComp k)
    (hl : ∀ k, 1 ≤ k → LiftLrn k) : Nonempty WorldInvariant :=
  nonempty_worldInvariant_of_stages (not_depth_sat_of_lifts hc hl)

/-- The lifts are implied by `¬ PEqNP`: they are not stronger than it. -/
theorem lifts_of_nonempty (hI : Nonempty WorldInvariant) (k : ℕ) : LiftComp k ∧ LiftLrn k := by
  have hn : ∀ k, ¬ CobhamDepth k satIndicator :=
    (not_cobham_iff_stages _).1 (satTarget.exact hI)
  refine ⟨fun _ f g hf hg he => hn (k + 1) (he ▸ .comp hf hg),
    fun _ g h₀ h₁ b hg hh₀ hh₁ hb hs _ he => hn (k + 1) (he ▸ .lrn hg hh₀ hh₁ hb hs)⟩

/-! ### Measure template -/

/-- **A bounded measure**: `μ f n` is bounded by `B c n` for some `c` on every Cobham function
(one field per constructor) and on no `c` for the SAT indicator. -/
structure BoundedMeasure where
  /-- The measure of a function at size `n`. -/
  μ : (Word → Word) → ℕ → ℕ
  /-- The bounds, indexed by `c`. -/
  B : ℕ → ℕ → ℕ
  base_id : ∃ c, ∀ n, μ (fun x => x) n ≤ B c n
  base_nil : ∃ c, ∀ n, μ (fun _ => []) n ≤ B c n
  base_cons (b : Bool) : ∃ c, ∀ n, μ (fun x => b :: x) n ≤ B c n
  base_fst : ∃ c, ∀ n, μ pairFst n ≤ B c n
  base_snd : ∃ c, ∀ n, μ pairSnd n ≤ B c n
  base_smash : ∃ c, ∀ n, μ smash n ≤ B c n
  comp {f g : Word → Word} : (∃ c, ∀ n, μ f n ≤ B c n) → (∃ c, ∀ n, μ g n ≤ B c n) →
    ∃ c, ∀ n, μ (fun x => f (g x)) n ≤ B c n
  pair {f g : Word → Word} : (∃ c, ∀ n, μ f n ≤ B c n) → (∃ c, ∀ n, μ g n ≤ B c n) →
    ∃ c, ∀ n, μ (fun x => pairWords (f x) (g x)) n ≤ B c n
  lrn {g h₀ h₁ k : Word → Word} : (∃ c, ∀ n, μ g n ≤ B c n) → (∃ c, ∀ n, μ h₀ n ≤ B c n) →
    (∃ c, ∀ n, μ h₁ n ≤ B c n) → (∃ c, ∀ n, μ k n ≤ B c n) →
    (∀ x y, (recNotation g h₀ h₁ y x).length ≤ (k (pairWords x y)).length) →
    ∃ c, ∀ n, μ (fun w => recNotation g h₀ h₁ (pairSnd w) (pairFst w)) n ≤ B c n
  sat_exceeds : ∀ c, ∃ n, B c n < μ satIndicator n

/-- **Bridge: a bounded measure gives a closed invariant.** -/
def BoundedMeasure.toWorldInvariant (M : BoundedMeasure) : WorldInvariant where
  P f := ∃ c, ∀ n, M.μ f n ≤ M.B c n
  base_id := M.base_id
  base_nil := M.base_nil
  base_cons := M.base_cons
  base_fst := M.base_fst
  base_snd := M.base_snd
  base_smash := M.base_smash
  comp := M.comp
  pair := M.pair
  lrn := M.lrn
  sat_fails := fun ⟨c, hc⟩ => by
    obtain ⟨n, hn⟩ := M.sat_exceeds c
    exact absurd (hc n) (not_le.2 hn)

open Classical in
/-- The `0`/`1` measure of membership in Cobham's class. -/
noncomputable def cobhamMeasure (f : Word → Word) (_ : ℕ) : ℕ := if Cobham f then 0 else 1

theorem cobhamMeasure_bounded_iff (f : Word → Word) :
    (∃ _ : ℕ, ∀ n, cobhamMeasure f n ≤ 0) ↔ Cobham f := by
  by_cases hf : Cobham f <;> simp [cobhamMeasure, hf]

/-- **The template is exactly as strong as `¬ PEqNP`.** -/
theorem nonempty_boundedMeasure_iff : Nonempty BoundedMeasure ↔ Nonempty WorldInvariant := by
  refine ⟨fun ⟨M⟩ => ⟨M.toWorldInvariant⟩, fun hI => ?_⟩
  have hS : ¬ Cobham satIndicator := satTarget.exact hI
  have hb := fun f => (cobhamMeasure_bounded_iff f).2
  have hb' := fun f => (cobhamMeasure_bounded_iff f).1
  exact ⟨{
    μ := cobhamMeasure
    B := fun _ _ => 0
    base_id := hb _ .id
    base_nil := hb _ .nil
    base_cons := fun b => hb _ (.cons b)
    base_fst := hb _ .fst
    base_snd := hb _ .snd
    base_smash := hb _ .smash
    comp := fun hf hg => hb _ (.comp (hb' _ hf) (hb' _ hg))
    pair := fun hf hg => hb _ (.pair (hb' _ hf) (hb' _ hg))
    lrn := fun hg h₀ h₁ hk hs => hb _ (.lrn (hb' _ hg) (hb' _ h₀) (hb' _ h₁) (hb' _ hk) hs)
    sat_exceeds := fun _ => ⟨0, by simp [cobhamMeasure, hS]⟩ }⟩

end

end PNP.Machine.CobhamFP
end

/-! ## Source file `CobhamLean/Machine/FailureChainRestricted.lean` (module `CobhamLean.Machine.FailureChainRestricted`). -/

section
/-!
# Restricted SAT entry points for the reduction chain

The generic hub `ExactFailureTarget.ofNPComplete` (`Machine/FailureChain.lean`) turns every
NP-complete language into an exact entry point: its indicator lies outside Cobham's class iff
`Nonempty WorldInvariant` (iff `¬ PEqNP`). This file instantiates it for the two restricted
satisfiability languages proved NP-complete in the vendored
`Vendor/Complexity/RestrictedSATComplete.lean`:

* `exactThreeSATTarget`: exactly-3-SAT (every clause has exactly three literals on three
  distinct variables), from `exactThreeSAT_np_complete`;
* `leOneLeTwoSATTarget`: (≤1,≤2)-SAT (clauses of two or three literals, every variable at most
  once positive and at most twice negative), from `leOneLeTwoSAT_np_complete`.

For each, the refuter form is equivalent to `¬ PEqNP` and to `¬ PEqNP`. Neither `PEqNP` nor its
negation is asserted.
-/

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine

noncomputable section

/-- Entry point: the exactly-3-SAT indicator (exact). -/
def exactThreeSATTarget : ExactFailureTarget :=
  ExactFailureTarget.ofNPComplete SAT.ExactThreeSAT exactThreeSAT_np_complete

theorem exactThreeSATTarget_F : exactThreeSATTarget.F = indicator SAT.ExactThreeSAT := rfl

/-- Entry point: the (≤1,≤2)-SAT indicator (exact). -/
def leOneLeTwoSATTarget : ExactFailureTarget :=
  ExactFailureTarget.ofNPComplete SAT.LeOneLeTwoSAT leOneLeTwoSAT_np_complete

theorem leOneLeTwoSATTarget_F : leOneLeTwoSATTarget.F = indicator SAT.LeOneLeTwoSAT := rfl

/-- The exactly-3-SAT indicator is outside Cobham's class iff there is a closed invariant. -/
theorem not_cobham_exactThreeSAT_iff :
    ¬ Cobham (indicator SAT.ExactThreeSAT) ↔ Nonempty WorldInvariant :=
  ⟨exactThreeSATTarget.bridge, exactThreeSATTarget.exact⟩

/-- The (≤1,≤2)-SAT indicator is outside Cobham's class iff there is a closed invariant. -/
theorem not_cobham_leOneLeTwoSAT_iff :
    ¬ Cobham (indicator SAT.LeOneLeTwoSAT) ↔ Nonempty WorldInvariant :=
  ⟨leOneLeTwoSATTarget.bridge, leOneLeTwoSATTarget.exact⟩

theorem refuter_exactThreeSAT_iff :
    Refuter (indicator SAT.ExactThreeSAT) ↔ Nonempty WorldInvariant :=
  exactThreeSATTarget.refuter_iff

theorem refuter_leOneLeTwoSAT_iff :
    Refuter (indicator SAT.LeOneLeTwoSAT) ↔ Nonempty WorldInvariant :=
  leOneLeTwoSATTarget.refuter_iff

theorem refuter_exactThreeSAT_iff_not_pEqNP :
    Refuter (indicator SAT.ExactThreeSAT) ↔ ¬ PEqNP :=
  refuter_exactThreeSAT_iff.trans nonempty_worldInvariant_iff

theorem refuter_leOneLeTwoSAT_iff_not_pEqNP :
    Refuter (indicator SAT.LeOneLeTwoSAT) ↔ ¬ PEqNP :=
  refuter_leOneLeTwoSAT_iff.trans nonempty_worldInvariant_iff

/-- The restricted refuters are interchangeable with the SAT refuter. -/
theorem refuter_exactThreeSAT_iff_refuter_sat :
    Refuter (indicator SAT.ExactThreeSAT) ↔ Refuter satIndicator :=
  refuter_exactThreeSAT_iff.trans refuter_sat_iff_nonempty.symm

theorem refuter_leOneLeTwoSAT_iff_refuter_sat :
    Refuter (indicator SAT.LeOneLeTwoSAT) ↔ Refuter satIndicator :=
  refuter_leOneLeTwoSAT_iff.trans refuter_sat_iff_nonempty.symm

end

end PNP.Machine.CobhamFP
end

end
