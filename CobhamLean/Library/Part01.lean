/-
Copyright (c) 2026 Attia Ahmed.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import CobhamLean.Core

/-!
# Generated library, part 1 of 2

Source files CobhamLean/Machine/Search.lean to CobhamLean/Machine/CobhamLevinTerm.lean of the generated library outside its core (see `CobhamLean.Library` for the bundle notes, licences and the full list), in dependency order; this part imports the core `CobhamLean.Core`, so every source file sees all earlier ones, the core included.
-/

@[expose] public section

/-! ## Source file `CobhamLean/Machine/Search.lean` (module `CobhamLean.Machine.Search`). -/

section
/-!
# Search to decision: the prefix-preimage language and witness functions

Definitions for search-to-decision in the single-tape machine model (`PolyTime`, `InP`, `InNP`
of the vendored library; `PEqNP` is `PNP.Machine.PEqNP`, i.e. `InP = InNP`):

* `Honest f`: `|x| ≤ p(|f x|)` for a polynomial `p`; `InvertsOnRange f g`: `g` inverts `f` on its
  range.
* `pairCode y w`: a self-delimiting pair code; `preLang f p`: the prefix-preimage language of
  `f` with length bound `p`. `PreLangMachines` states that `preLang f p` is in NP and that a
  polynomial-time decider for it yields a polynomial-time inverter of `f` (bit-by-bit prefix
  extension); it is proved in `PNP.Machine.PreLang.preLangMachines`.
* `witnessFn M c k`: the witness function of a verifier `(M, c, k)`; it is honest
  (`honest_witnessFn`) and polynomial-time for a polynomial-time machine `M`
  (`polyTime_witnessFn`).
-/

namespace PNP.Machine.Search

open Complexity PNP.Machine

/-- `f` is honest: `|x| ≤ p(|f x|)` for a polynomial `p`. -/
def Honest (f : Word → Word) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x, x.length ≤ p.eval (f x).length

/-- `g` inverts `f` on its range. -/
def InvertsOnRange (f g : Word → Word) : Prop :=
  ∀ y ∈ Set.range f, f (g y) = y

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

/-- **Search to decision for the prefix-preimage language.** For every polynomial-time `f` and
honesty bound `p`: `preLang f p ∈ NP` (decode the pair, run `f`, compare, check the length), and
a polynomial-time decider for `preLang f p` yields a polynomial-time inverter (bit-by-bit prefix
extension, at most `p(|y|)` rounds). Proved as `PNP.Machine.PreLang.preLangMachines`. -/
def PreLangMachines : Prop :=
  ∀ (f : Word → Word) (p : Polynomial ℕ), PolyTime f →
    (∀ x, x.length ≤ p.eval (f x).length) →
      InNP (preLang f p) ∧ (InP (preLang f p) → ∃ g, PolyTime g ∧ InvertsOnRange f g)

/-! ### The witness function of a verifier -/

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

end PNP.Machine.Search
end

/-! ## Source file `CobhamLean/Machine/PreLang.lean` (module `CobhamLean.Machine.PreLang`). Declarations `PNP.Machine.PreLang.polynomialBound_eval`, `PNP.Machine.PreLang.polyTime_unaryPoly` of this file are in `CobhamLean.Core`. -/

section
/-!
# The prefix-preimage language: membership in NP and search-to-decision

This file proves `PNP.Machine.Search.PreLangMachines` (`preLangMachines`): for every
polynomial-time `f` with honesty bound `p`,

* `preLang f p ∈ NP`: the verifier decodes `pairCode y w`, checks that `w` is a prefix of the
  certificate `x`, that `|x| ≤ p(|y|)` (unary evaluation of `p`), and that `f x = y`;
* a polynomial-time decider for `preLang f p` yields a polynomial-time inverter of `f`:
  `p(|y|)` rounds of bit-by-bit prefix extension (`polyTime_iterW`).

Consequence: `exists_inverter_of_pEqNP`: if `P = NP`, every honest polynomial-time function has
a polynomial-time inverter on its range.
-/

namespace PNP.Machine.PreLang

open Complexity PNP.Machine PNP.Machine.Search PNP.Machine.Pairing PNP.Machine.Arith Polynomial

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
    PolyTime (fun x => Search.pairCode (f x) (g x)) :=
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

/-! ### Search to decision, proved -/

/-- **`PreLangMachines` holds** in the single-tape model. -/
theorem preLangMachines : PreLangMachines := by
  intro f p hf hp
  refine ⟨inNP_preLang hf p, fun hP => ?_⟩
  have hδ := polyTime_indicator_of_inP hP
  exact ⟨_, polyTime_searchInv hδ, searchInv_spec (fun _ => rfl) hp⟩

/-- **Search to decision under `P = NP`**: every honest polynomial-time function has a
polynomial-time inverter on its range. -/
theorem exists_inverter_of_pEqNP (hP : PEqNP) {f : Word → Word} (hf : PolyTime f)
    (hh : Honest f) : ∃ g, PolyTime g ∧ InvertsOnRange f g := by
  obtain ⟨p, hp⟩ := hh
  obtain ⟨hNP, hS⟩ := preLangMachines f p hf hp
  exact hS ((pEqNP_iff.1 hP) _ hNP)

end PNP.Machine.PreLang
end

/-! ## Source file `CobhamLean/Machine/Witness.lean` (module `CobhamLean.Machine.Witness`). -/

section
/-!
# The witness function of a polynomial-time verifier is polynomial-time

For every polynomial-time machine `M`, `witnessFn M c k` is polynomial-time
(`polyTime_witnessFn`). The program decodes the pair code (`PreLang.pcFst`, `PreLang.pcSnd`,
`PreLang.PcOk`), checks the length bound by unary evaluation of `c (n + 1)^k`, runs `M` on
`pairWords x w` (the language `Accepts M` is in `P` by definition), and chooses the output with
`Arith.polyTime_ite`.
-/

namespace PNP.Machine.Search

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith PNP.Machine.PreLang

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

end PNP.Machine.Search
end

/-! ## Source file `CobhamLean/Machine/CobhamPNP.lean` (module `CobhamLean.Machine.CobhamPNP`). Declarations `PNP.Machine.CobhamFP.inP_iff_cobham`, `PNP.Machine.CobhamFP.inP_iff_cobham'` of this file are in `CobhamLean.Core`. -/

section
/-!
# Machine-free restatements of `P` and `P = NP`

With Cobham's theorem `PNP.Machine.CobhamFP.cobham_iff_polyTime : Cobham f ↔ PolyTime f`
(`Machine/CobhamConverse.lean`), every statement about `PolyTime` in the vendored single-tape
machine model can be read without machines:

* `inP_iff_cobham`: `L ∈ P` iff the one-bit indicator `x ↦ [decide (L x)]` (the encoding of
  `PNP.Machine.inP_iff_polyTime_indicator`) is in Cobham's class;
* `pEqNP_iff_cobham_sat`: `P = NP` iff the indicator of SAT is in Cobham's class (Cook–Levin).

Neither `P = NP` nor `P ≠ NP` is asserted.
-/

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine

/-! `PNP.Machine.CobhamFP.inP_iff_cobham`, `PNP.Machine.CobhamFP.inP_iff_cobham'`: in `CobhamLean.Core` (core extract of this file). -/

/-- **P = NP iff the indicator of SAT is Cobham-definable** (Cook–Levin,
`PNP.Machine.inP_sat_iff_pEqNP`). -/
theorem pEqNP_iff_cobham_sat :
    PEqNP ↔ Cobham (fun x => [@decide (SAT.SAT x) (Classical.propDecidable _)]) :=
  inP_sat_iff_pEqNP.symm.trans (inP_iff_cobham _)

end PNP.Machine.CobhamFP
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

Fuel here bounds the nesting depth of calls, not the length of the computation. The
universal interpreter (`Machine/Universal.lean`) runs the step-counting evaluator of
`Machine/CobhamTermStep.lean` instead.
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

/-! ## Source file `CobhamLean/Machine/CobhamDepth.lean` (module `CobhamLean.Machine.CobhamDepth`). -/

section
/-!
# Stages of Cobham's class: derivations of bounded depth

`CobhamDepth k f` (in `CobhamLean.Defs`) records Cobham derivations of depth `≤ k`. The stages
are monotone (`CobhamDepth.succ`, `CobhamDepth.mono`), contained in Cobham's class
(`CobhamDepth.cobham`), and exhaust it: `cobham_iff_exists_depth : Cobham f ↔ ∃ k, CobhamDepth k f`.
-/

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing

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

The universal part has a fixed depth `K`; what varies with `f` is only the input map, built
from a constant word (`cobham_const`) and a clock (`pw`/`smash`).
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

/-! ## Source file `CobhamLean/Machine/CobhamLevinTerm.lean` (module `CobhamLean.Machine.CobhamLevinTerm`). -/

section
/-!
# Clocked Levin search over Cobham terms

The clocked Levin search over *Cobham terms* (`WTerm.ofNat i`), run with the universal
step-clocked term interpreter `universalSteps` of `Machine/Universal.lean`:

* `levinT C K φ`: for every program index `i < |φ| + C`, evaluate the term `WTerm.ofNat i` on
  `φ` with the step budget `C (|φ| + 1)^K` (`WTerm.evalSteps`); the value is `[true]` iff some
  returned value is a certificate accepted by the SAT verifier `SATVerifier.verify`.

Proved here, without hypotheses:

* `cobham_levinT : Cobham (levinT C K)` (and `polyTime_levinT`), via enumeration
  (`wordOfNat` computed by iterating a successor `succWord`), the universal interpreter, the
  SAT verifier as a polynomial-time indicator, and concatenation over a unary range
  (`Loops.polyTime_flatMapRange`);
* soundness `levinT_sound`, and `pEqNP_of_levinT_correct`: a correct `levinT C K` gives
  `PEqNP`;
* `levinT_optimality : PEqNP → ∃ C K, ∀ φ, levinT C K φ = satBit φ` and hence
  `pEqNP_iff_exists_levinT : PEqNP ↔ ∃ C K, ∀ φ, levinT C K φ = satBit φ`. Under `PEqNP`, the
  witness function of the SAT verifier (`Search.witnessFn`) has a polynomial-time inverter
  (search to decision, `PreLang.exists_inverter_of_pEqNP`); it gives a Cobham certificate
  finder, which is some term `WTerm.ofNat i₀` with cost `≤ a (|φ| + 1)^e`; then
  `C = a + i₀ + 1`, `K = e`.

Each program gets the whole budget (not Levin's share `T / 2^(i+1)`); this only affects the
constant in Levin's optimality.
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

/-! ### The search is a Cobham function -/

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

/-- The clocked search over Cobham terms is polynomial-time. -/
theorem polyTime_levinT (C K : ℕ) : PolyTime (levinT C K) := by
  have hF := polyTime_flatMapRange (F := entry C K) (c := fun x => x ++ List.replicate C true)
    (polyTime_entry C K) (PolyTime.append polyTime_id (polyTime_const _))
    (PolynomialBound.constant 1) (fun _ _ _ => le_rfl) (fun x k => length_entry_le C K _)
  refine polyTime_congr (fun φ => (levinT_eq_headCase C K φ).symm) ?_
  exact polyTime_branchOn hF (polyTime_const _) (polyTime_const _) (polyTime_const _)

/-- The clocked search over Cobham terms is in Cobham's class. -/
theorem cobham_levinT (C K : ℕ) : Cobham (levinT C K) := cobham_of_polyTime (polyTime_levinT C K)

/-- A correct clocked search gives `P = NP`. -/
theorem pEqNP_of_levinT_correct {C K : ℕ} (h : ∀ φ, levinT C K φ = satBit φ) : PEqNP :=
  pEqNP_iff_cobham_sat.2 ((cobham_levinT C K).congr fun φ => by rw [h φ, satBit])

/-! ### Optimality under `P = NP` -/

/-- Under `PEqNP` a Cobham function finds SAT certificates. -/
theorem exists_cobham_certFinder (hP : PEqNP) :
    ∃ S : Word → Word, Cobham S ∧ ∀ φ, SAT.SAT φ → SATVerifier.verify φ (S φ) = true := by
  obtain ⟨g, hg, hgi⟩ := PreLang.exists_inverter_of_pEqNP hP
    (Search.polyTime_witnessFn satVerifier_polynomial 1 1) (Search.honest_witnessFn _ 1 1)
  refine ⟨fun φ => PreLang.pcSnd (g (true :: φ)), cobham_of_polyTime
    (polyTime_comp PreLang.polyTime_pcSnd (polyTime_comp hg (polyTime_cons true))), fun φ hφ => ?_⟩
  obtain ⟨w, hw, hv⟩ := SATVerifier.verify_complete hφ
  have hA := (satVerifier_accepts_iff φ w).2 hv
  have hw' : w.length ≤ powerBound 1 1 φ.length := by simp [powerBound_eq]; omega
  have hr := hgi _ ⟨_, Search.witnessFn_pairCode hw' hA⟩
  obtain ⟨w', hs, -, hA'⟩ := Search.witnessFn_eq_true_cons hr
  simp only [hs, (PreLang.pc_of_pairCode φ w').2.1]
  exact (satVerifier_accepts_iff φ w').1 hA'

/-- **Levin optimality**: if `P = NP`, some constants make `levinT C K` decide SAT.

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

/-- `P = NP` iff some clocked term search decides SAT. -/
theorem pEqNP_iff_exists_levinT : PEqNP ↔ ∃ C K, ∀ φ, levinT C K φ = satBit φ :=
  ⟨levinT_optimality, fun ⟨_, _, h⟩ => pEqNP_of_levinT_correct h⟩

end PNP.Machine.CobhamFP.Levin
end

end
