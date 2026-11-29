/-
Copyright (c) 2026 Attia Ahmed.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import CobhamLean.Library.Part04

/-!
# Generated library, part 5 of 6

Source files CobhamLean/Vendor/Complexity/SATVariants.lean to CobhamLean/Machine/Circuit/Tableau.lean of the generated library (see `CobhamLean.Library` for the bundle notes, licences and the full list), in dependency order; this part imports the previous one, so every source file sees all earlier ones.
-/

@[expose] public section

/-! ## Source file `CobhamLean/Vendor/Complexity/SATVariants.lean` (module `CobhamLean.Vendor.Complexity.SATVariants`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/SATVariants.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Restricted and binary-coded satisfiability

Three further satisfiability languages, all over CNF formulas:

* `ExactThreeSAT`: every clause has exactly three literals, on three distinct variables;
* `LeOneLeTwoSAT`, (≤1,≤2)-SAT: every clause has two or three literals, and every variable
  occurs at most once positively and at most twice negatively;
* `BinarySAT`: arbitrary CNF formulas, coded with binary variable indices.

The definitions avoid notation whose meaning depends on the instances in scope (they use
`Nat.beq` rather than `==` or `decide`), so that they elaborate to the same terms when Mathlib
is imported.
-/

@[expose] public section

namespace Complexity.SAT

/-- Every clause of `f` has exactly three literals, on three distinct variables. -/
def IsExactThreeCNF (f : CNF) : Prop :=
  ∀ c ∈ f, c.length = 3 ∧ (c.map Literal.var).Nodup

/-- Exactly-3-SAT: the words `encode f` with `f` satisfiable and `IsExactThreeCNF f`. -/
def ExactThreeSAT (input : Word) : Prop :=
  ∃ f, encode f = input ∧ IsExactThreeCNF f ∧ Satisfiable f

/-- The (≤1,≤2) restriction: every clause of `f` has two or three literals, and every variable
occurs in `f` at most once positively and at most twice negatively. -/
def IsLeOneLeTwoCNF (f : CNF) : Prop :=
  (∀ c ∈ f, 2 ≤ c.length ∧ c.length ≤ 3) ∧
  ∀ v : Nat, (f.flatten.filter fun l => l.positive && Nat.beq l.var v).length ≤ 1 ∧
    (f.flatten.filter fun l => !l.positive && Nat.beq l.var v).length ≤ 2

/-- (≤1,≤2)-SAT: the words `encode f` with `f` satisfiable and satisfying `IsLeOneLeTwoCNF`. -/
def LeOneLeTwoSAT (input : Word) : Prop :=
  ∃ f, encode f = input ∧ IsLeOneLeTwoCNF f ∧ Satisfiable f

/-- The number with binary digits `bits`, least significant digit first. -/
def binaryValue : List Bool → Nat
  | [] => 0
  | b :: bits => b.toNat + 2 * binaryValue bits

/-- A literal naming its variable by binary digits, least significant first (zeros may trail). -/
structure BinaryLiteral where
  bits : List Bool
  positive : Bool

/-- The literal named by a `BinaryLiteral`. -/
def BinaryLiteral.toLiteral (l : BinaryLiteral) : Literal :=
  ⟨binaryValue l.bits, l.positive⟩

/-- The code of a binary literal: its sign bit, then its digits (their count in unary first). -/
def encodeBinaryLiteral (l : BinaryLiteral) : Word :=
  l.positive :: writeList (fun b => [b]) l.bits

/-- The code of a formula with binary indices; clause and literal counts stay in unary. -/
def encodeBinary (f : List (List BinaryLiteral)) : Word :=
  writeList (writeList encodeBinaryLiteral) f

/-- Binary SAT: the words `encodeBinary f` such that the formula `f` names is satisfiable. -/
def BinarySAT (input : Word) : Prop :=
  ∃ f, encodeBinary f = input ∧ Satisfiable (f.map (List.map BinaryLiteral.toLiteral))

end Complexity.SAT
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Restricted/ExactCheck.lean` (module `CobhamLean.Vendor.Complexity.Restricted.ExactCheck`). Core-only source: compatibility preamble. 2 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Restricted/ExactCheck.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# A stack program checking the exactly-3 shape of an encoded formula

`exactCheck` works on 24 registers. It reads the input word from register `0` (by one
copy) and writes only registers `7, …, 23`. On the code `encode f` of a formula it decides
whether every clause of `f` has exactly three literals on distinct variables; on every word
it halts within a quadratic number of instructions.
-/

@[expose] public section

namespace Complexity.Restricted

open StackTableauProgram (Command Exec)
open StackMachine (Registers set)
open Complexity.SAT

abbrev Regs := Registers 23

abbrev rIn : Fin 24 := 0
abbrev rW : Fin 24 := 7
abbrev rKC : Fin 24 := 8
abbrev rA : Fin 24 := 9
abbrev rB : Fin 24 := 10
abbrev rC : Fin 24 := 11
abbrev rT1 : Fin 24 := 12
abbrev rT2 : Fin 24 := 13
abbrev rS : Fin 24 := 14
abbrev rG : Fin 24 := 15

/-! ### Reading a literal -/

/-- Pop a literal code `s 1^v 0` from `w` and push `v` ones onto `x`. -/
def readLit (w x : Fin 24) : Command 23 :=
  .branch w (.stop false) (.seq (.pop w) (readUnaryC w x rG)) (.seq (.pop w) (readUnaryC w x rG))

def litModel : Word → Word → Bool × Word × Word
  | [], d => (false, [], d)
  | _ :: rest, d => unaryModel rest d

theorem litModel_encodeLiteral (l : Literal) (rest d : Word) :
    litModel (encodeLiteral l ++ rest) d = (true, rest, List.replicate l.var true ++ d) := by
  simp [encodeLiteral, litModel, unaryModel_writeNat]

theorem litModel_src_le (w d : Word) : (litModel w d).2.1.length ≤ w.length := by
  cases w with
  | nil => simp [litModel]
  | cons b rest =>
    have := unaryModel_src_le rest d
    simp only [litModel, List.length_cons]
    omega

theorem litModel_dst_le (w d : Word) : (litModel w d).2.2.length ≤ w.length + d.length := by
  cases w with
  | nil => simp [litModel]
  | cons b rest =>
    have := unaryModel_length rest d
    simp only [litModel, List.length_cons]
    omega

theorem readLit_spec (w x : Fin 24) (hwx : w ≠ x) (hwg : w ≠ rG) (hxg : x ≠ rG) (r : Regs)
    (hg : r rG = []) :
    ∃ t r', Exec (readLit w x) r t ((litModel (r w) (r x)).1, r') ∧ t ≤ 8 * (r w).length + 12 ∧
      r' w = (litModel (r w) (r x)).2.1 ∧ r' x = (litModel (r w) (r x)).2.2 ∧ r' rG = [] ∧
      ∀ j, j ≠ w → j ≠ x → j ≠ rG → r' j = r j := by
  cases hw : r w with
  | nil =>
    refine ⟨2, r, Exec.branchEmpty hw (Exec.stop _ _), by simp, by simp [litModel, hw],
      by simp [litModel], hg, fun _ _ _ _ => rfl⟩
  | cons b rest =>
    let r₁ := set r w rest
    have hp : Exec (.pop w) r 2 (true, r₁) := by
      have := Exec.pop (k := 23) w r; rwa [hw] at this
    obtain ⟨t, r', he, ht, h1, h2, h3, h4⟩ := readUnaryC_spec w x rG hwx hwg hxg r₁
      (by simp [r₁, StackMachine.set_other _ (Ne.symm hwg), hg])
    have e1 : r₁ w = rest := by simp [r₁]
    have e2 : r₁ x = r x := by simp [r₁, StackMachine.set_other _ (Ne.symm hwx)]
    rw [e1, e2] at he h1 h2
    rw [e1] at ht
    have hseq := Exec.seq hp he
    refine ⟨2 + t + 1, r', ?_, ?_, by simpa [litModel] using h1, by simpa [litModel] using h2, h3, ?_⟩
    · cases b
      · exact Exec.branchZero hw hseq
      · exact Exec.branchOne hw hseq
    · simp only [List.length_cons]; omega
    · intro j hj1 hj2 hj3
      rw [h4 j hj1 hj2 hj3]
      simp [r₁, StackMachine.set_other _ hj1]

/-! ### Distinctness tests -/

def neqC (x y : Fin 24) : Command 23 := .ifThenElse (eqU x y rT1 rT2 rS) (.stop false) (.stop true)

theorem neqC_spec (x y : Fin 24) (hxt₁ : x ≠ rT1) (hxt₂ : x ≠ rT2) (hxs : x ≠ rS)
    (hyt₁ : y ≠ rT1) (hyt₂ : y ≠ rT2) (hys : y ≠ rS) (r : Regs) (h₁ : r rT1 = [])
    (h₂ : r rT2 = []) (hs : r rS = []) :
    ∃ t, Exec (neqC x y) r t (!decide ((r x).length = (r y).length), r) ∧
      t ≤ 10 * ((r x).length + (r y).length) + 31 := by
  obtain ⟨t, r', he, ht, hr⟩ := eqU_spec x y rT1 rT2 rS hxt₁ hxt₂ hxs hyt₁ hyt₂ hys
    (by decide) (by decide) (by decide) r h₁ h₂ hs
  rw [hr] at he
  by_cases heq : (r x).length = (r y).length
  · rw [show decide ((r x).length = (r y).length) = true by simp [heq]] at he
    exact ⟨t + 1, by simpa [neqC, heq] using Exec.ifTrue he (Exec.stop false r), by omega⟩
  · rw [show decide ((r x).length = (r y).length) = false by simp [heq]] at he
    exact ⟨t + 1, by simpa [neqC, heq] using Exec.ifFalse he (Exec.stop true r), by omega⟩

/-! ### One clause -/

def readThree : Command 23 :=
  .seq (header3 rW) (.seq (readLit rW rA) (.seq (readLit rW rB) (readLit rW rC)))

def testThree : Command 23 :=
  .seq (neqC rA rB) (.seq (neqC rA rC) (.seq (neqC rB rC)
    (.seq (.clear rA) (.seq (.clear rB) (.clear rC)))))

def exactClause : Command 23 := .seq readThree testThree

/-- The three variables read from a clause code, as unary numerals, and the rest. -/
def readThreeModel (w : Word) : Option (Word × Word × Word × Word) :=
  match header3Model w with
  | none => none
  | some w1 =>
    match litModel w1 [] with
    | (false, _, _) => none
    | (true, w2, a) =>
      match litModel w2 [] with
      | (false, _, _) => none
      | (true, w3, b) =>
        match litModel w3 [] with
        | (false, _, _) => none
        | (true, w4, c) => some (w4, a, b, c)

def distinctThree (a b c : Word) : Bool :=
  !decide (a.length = b.length) && !decide (a.length = c.length) && !decide (b.length = c.length)

def exactClauseModel (w : Word) : Option Word :=
  match readThreeModel w with
  | none => none
  | some (w4, a, b, c) => if distinctThree a b c then some w4 else none

/-- The work registers are empty. -/
def Clean (r : Regs) : Prop :=
  r rA = [] ∧ r rB = [] ∧ r rC = [] ∧ r rT1 = [] ∧ r rT2 = [] ∧ r rS = [] ∧ r rG = []

theorem readThree_spec (r : Regs) (hc : Clean r) :
    ∃ t r', Exec readThree r t ((readThreeModel (r rW)).isSome, r') ∧
      t ≤ 30 * (r rW).length + 50 ∧
      (∀ w4 a b c, readThreeModel (r rW) = some (w4, a, b, c) →
        r' rW = w4 ∧ r' rA = a ∧ r' rB = b ∧ r' rC = c ∧ r' rT1 = [] ∧ r' rT2 = [] ∧
          r' rS = [] ∧ r' rG = [] ∧ w4.length ≤ (r rW).length ∧ a.length ≤ (r rW).length ∧
          b.length ≤ (r rW).length ∧ c.length ≤ (r rW).length) := by
  obtain ⟨hA, hB, hC, hT1, hT2, hS, hG⟩ := hc
  obtain ⟨t0, r0, e0, ht0, hw0, fr0⟩ := header3_spec rW r
  cases hm : header3Model (r rW) with
  | none =>
    rw [hm] at e0
    refine ⟨t0, r0, ?_, by omega, ?_⟩
    · simpa [readThree, readThreeModel, hm] using Exec.seqFailure (second := (Command.seq (readLit rW rA)
        (Command.seq (readLit rW rB) (readLit rW rC)))) e0
    · intro w4 a b c h; simp [readThreeModel, hm] at h
  | some w1 =>
    rw [hm] at e0
    have hw1 : r0 rW = w1 := hw0 w1 hm
    have hlen1 : w1.length + 4 = (r rW).length := by
      revert hm
      generalize r rW = w
      intro hm
      match w, hm with
      | true :: true :: true :: false :: rest, hm => simp [header3Model] at hm; subst hm; simp
    have g0 : r0 rG = [] := by rw [fr0 rG (by decide)]; exact hG
    obtain ⟨t1, r1, e1, ht1, hw1', hx1, hg1, fr1⟩ := readLit_spec rW rA (by decide) (by decide)
      (by decide) r0 g0
    have a0 : r0 rA = [] := by rw [fr0 rA (by decide)]; exact hA
    rw [hw1, a0] at e1 hw1' hx1
    rw [hw1] at ht1
    cases hl1 : litModel w1 [] with
    | mk b1 rest1 =>
      obtain ⟨w2, a⟩ := rest1
      rw [hl1] at e1 hw1' hx1
      cases b1 with
      | false =>
        refine ⟨t0 + t1, r1, ?_, by omega, ?_⟩
        · have := Exec.seq e0 (Exec.seqFailure (second := (Command.seq (readLit rW rB)
            (readLit rW rC))) e1)
          simpa [readThree, readThreeModel, hm, hl1] using this
        · intro w4 a b c h; simp [readThreeModel, hm, hl1] at h
      | true =>
        have hla := litModel_dst_le w1 []
        have hlw := litModel_src_le w1 []
        rw [hl1] at hla hlw
        simp only [List.length_nil, Nat.add_zero] at hla hlw
        obtain ⟨t2, r2, e2, ht2, hw2', hx2, hg2, fr2⟩ := readLit_spec rW rB (by decide) (by decide)
          (by decide) r1 hg1
        have b1' : r1 rB = [] := by
          rw [fr1 rB (by decide) (by decide) (by decide), fr0 rB (by decide)]; exact hB
        simp only at hw1' hx1
        rw [hw1', b1'] at e2 hw2' hx2
        rw [hw1'] at ht2
        cases hl2 : litModel w2 [] with
        | mk b2 rest2 =>
          obtain ⟨w3, bb⟩ := rest2
          rw [hl2] at e2 hw2' hx2
          cases b2 with
          | false =>
            refine ⟨t0 + (t1 + t2), r2, ?_, by omega, ?_⟩
            · have := Exec.seq e0 (Exec.seq e1 (Exec.seqFailure (second := readLit rW rC) e2))
              simpa [readThree, readThreeModel, hm, hl1, hl2] using this
            · intro w4 a b c h; simp [readThreeModel, hm, hl1, hl2] at h
          | true =>
            have hlb := litModel_dst_le w2 []
            have hlw2 := litModel_src_le w2 []
            rw [hl2] at hlb hlw2
            simp only [List.length_nil, Nat.add_zero] at hlb hlw2
            obtain ⟨t3, r3, e3, ht3, hw3', hx3, hg3, fr3⟩ := readLit_spec rW rC (by decide)
              (by decide) (by decide) r2 hg2
            have c2 : r2 rC = [] := by
              rw [fr2 rC (by decide) (by decide) (by decide),
                fr1 rC (by decide) (by decide) (by decide), fr0 rC (by decide)]; exact hC
            simp only at hw2' hx2
            rw [hw2', c2] at e3 hw3' hx3
            rw [hw2'] at ht3
            cases hl3 : litModel w3 [] with
            | mk b3 rest3 =>
              obtain ⟨w4, cc⟩ := rest3
              rw [hl3] at e3 hw3' hx3
              have hlc := litModel_dst_le w3 []
              have hlw3 := litModel_src_le w3 []
              rw [hl3] at hlc hlw3
              simp only [List.length_nil, Nat.add_zero] at hlc hlw3
              refine ⟨t0 + (t1 + (t2 + t3)), r3, ?_, by omega, ?_⟩
              · have := Exec.seq e0 (Exec.seq e1 (Exec.seq e2 e3))
                cases b3 <;> simpa [readThree, readThreeModel, hm, hl1, hl2, hl3] using this
              · intro w4' a' b' c' h
                cases b3 with
                | false => simp [readThreeModel, hm, hl1, hl2, hl3] at h
                | true =>
                  simp [readThreeModel, hm, hl1, hl2, hl3] at h
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                  simp only at hw3' hx3
                  have fA : r3 rA = a := by
                    rw [fr3 rA (by decide) (by decide) (by decide),
                      fr2 rA (by decide) (by decide) (by decide)]; exact hx1
                  have fB : r3 rB = bb := by
                    rw [fr3 rB (by decide) (by decide) (by decide)]; exact hx2
                  have frT : ∀ j : Fin 24, j ≠ rW → j ≠ rA → j ≠ rB → j ≠ rC → j ≠ rG →
                      r3 j = r j := by
                    intro j h1 h2 h3 h4 h5
                    rw [fr3 j h1 h4 h5, fr2 j h1 h3 h5, fr1 j h1 h2 h5, fr0 j h1]
                  refine ⟨hw3', fA, fB, hx3, ?_, ?_, ?_, hg3, by omega, by omega, by omega,
                    by omega⟩
                  · rw [frT rT1 (by decide) (by decide) (by decide) (by decide) (by decide)]
                    exact hT1
                  · rw [frT rT2 (by decide) (by decide) (by decide) (by decide) (by decide)]
                    exact hT2
                  · rw [frT rS (by decide) (by decide) (by decide) (by decide) (by decide)]
                    exact hS

theorem testThree_spec (r : Regs) (hT1 : r rT1 = []) (hT2 : r rT2 = []) (hS : r rS = []) :
    ∃ t r', Exec testThree r t (distinctThree (r rA) (r rB) (r rC), r') ∧
      t ≤ 25 * ((r rA).length + (r rB).length + (r rC).length) + 110 ∧
      (distinctThree (r rA) (r rB) (r rC) = true →
        r' rA = [] ∧ r' rB = [] ∧ r' rC = [] ∧ ∀ j, j ≠ rA → j ≠ rB → j ≠ rC → r' j = r j) := by
  obtain ⟨t1, e1, ht1⟩ := neqC_spec rA rB (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) r hT1 hT2 hS
  obtain ⟨t2, e2, ht2⟩ := neqC_spec rA rC (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) r hT1 hT2 hS
  obtain ⟨t3, e3, ht3⟩ := neqC_spec rB rC (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) r hT1 hT2 hS
  by_cases hab : (r rA).length = (r rB).length
  · rw [show (!decide ((r rA).length = (r rB).length)) = false by simp [hab]] at e1
    refine ⟨t1, r, ?_, by omega, ?_⟩
    · simpa [testThree, distinctThree, hab] using Exec.seqFailure (second := (Command.seq (neqC rA rC)
        (Command.seq (neqC rB rC) (Command.seq (.clear rA) (Command.seq (.clear rB) (.clear rC))))))
        e1
    · intro h; simp [distinctThree, hab] at h
  · rw [show (!decide ((r rA).length = (r rB).length)) = true by simp [hab]] at e1
    by_cases hac : (r rA).length = (r rC).length
    · rw [show (!decide ((r rA).length = (r rC).length)) = false by simp [hac]] at e2
      refine ⟨t1 + t2, r, ?_, by omega, ?_⟩
      · simpa [testThree, distinctThree, hab, hac] using Exec.seq e1 (Exec.seqFailure (second :=
          (Command.seq (neqC rB rC) (Command.seq (.clear rA) (Command.seq (.clear rB)
            (.clear rC))))) e2)
      · intro h; simp [distinctThree, hac] at h
    · rw [show (!decide ((r rA).length = (r rC).length)) = true by simp [hac]] at e2
      by_cases hbc : (r rB).length = (r rC).length
      · rw [show (!decide ((r rB).length = (r rC).length)) = false by simp [hbc]] at e3
        refine ⟨t1 + (t2 + t3), r, ?_, by omega, ?_⟩
        · simpa [testThree, distinctThree, hab, hac, hbc] using Exec.seq e1 (Exec.seq e2 (Exec.seqFailure
            (second := (Command.seq (.clear rA) (Command.seq (.clear rB) (.clear rC)))) e3))
        · intro h; simp [distinctThree, hbc] at h
      · rw [show (!decide ((r rB).length = (r rC).length)) = true by simp [hbc]] at e3
        let rA' := set r rA []
        let rB' := set rA' rB []
        let rC' := set rB' rC []
        have ec : Exec (Command.seq (.clear rA) (Command.seq (.clear rB) (.clear rC))) r
            ((r rA).length + 2 + ((rA' rB).length + 2 + ((rB' rC).length + 2))) (true, rC') :=
          Exec.seq (Exec.clear rA r) (Exec.seq (Exec.clear rB rA') (Exec.clear rC rB'))
        have l1 : (rA' rB).length = (r rB).length := by
          simp [rA', StackMachine.set_other _ (show rB ≠ rA by decide)]
        have l2 : (rB' rC).length = (r rC).length := by
          simp [rB', rA', StackMachine.set_other _ (show rC ≠ rB by decide),
            StackMachine.set_other _ (show rC ≠ rA by decide)]
        refine ⟨t1 + (t2 + (t3 + ((r rA).length + 2 + ((rA' rB).length + 2 +
          ((rB' rC).length + 2))))), rC', ?_, by omega, ?_⟩
        · simpa [testThree, distinctThree, hab, hac, hbc] using Exec.seq e1 (Exec.seq e2 (Exec.seq e3 ec))
        · intro _
          refine ⟨by simp [rC', rB', rA', StackMachine.set_other _ (show rA ≠ rC by decide),
              StackMachine.set_other _ (show rA ≠ rB by decide)],
            by simp [rC', rB', StackMachine.set_other _ (show rB ≠ rC by decide)],
            by simp [rC'], ?_⟩
          intro j h1 h2 h3
          simp [rC', rB', rA', StackMachine.set_other _ h1, StackMachine.set_other _ h2,
            StackMachine.set_other _ h3]

theorem exactClause_spec (r : Regs) (hc : Clean r) :
    ∃ t r', Exec exactClause r t ((exactClauseModel (r rW)).isSome, r') ∧
      t ≤ 120 * (r rW).length + 200 ∧
      (∀ w', exactClauseModel (r rW) = some w' →
        r' rW = w' ∧ Clean r' ∧ w'.length ≤ (r rW).length) := by
  obtain ⟨t1, r1, e1, ht1, h1⟩ := readThree_spec r hc
  cases hm : readThreeModel (r rW) with
  | none =>
    rw [hm] at e1
    refine ⟨t1, r1, ?_, by omega, ?_⟩
    · simpa [exactClause, exactClauseModel, hm] using Exec.seqFailure (second := testThree) e1
    · intro w' h; simp [exactClauseModel, hm] at h
  | some val =>
    obtain ⟨w4, a, b, c⟩ := val
    rw [hm] at e1
    obtain ⟨hw4, hA, hB, hC, hT1, hT2, hS, hG, hl4, hla, hlb, hlc⟩ := h1 w4 a b c hm
    obtain ⟨t2, r2, e2, ht2, h2⟩ := testThree_spec r1 hT1 hT2 hS
    rw [hA, hB, hC] at e2 ht2 h2
    refine ⟨t1 + t2, r2, ?_, by omega, ?_⟩
    · have := Exec.seq e1 e2
      cases hd : distinctThree a b c <;> simpa [exactClause, exactClauseModel, hm, hd] using this
    · intro w' h
      cases hd : distinctThree a b c with
      | false => simp [exactClauseModel, hm, hd] at h
      | true =>
        simp [exactClauseModel, hm, hd] at h
        subst h
        obtain ⟨gA, gB, gC, gfr⟩ := h2 hd
        refine ⟨by rw [gfr rW (by decide) (by decide) (by decide)]; exact hw4,
          ⟨gA, gB, gC, ?_, ?_, ?_, ?_⟩, hl4⟩
        · rw [gfr rT1 (by decide) (by decide) (by decide)]; exact hT1
        · rw [gfr rT2 (by decide) (by decide) (by decide)]; exact hT2
        · rw [gfr rS (by decide) (by decide) (by decide)]; exact hS
        · rw [gfr rG (by decide) (by decide) (by decide)]; exact hG

/-! ### All clauses -/

def exactLoopModel : Nat → Word → Option Word
  | 0, w => some w
  | m + 1, w =>
    match exactClauseModel w with
    | none => none
    | some w' => exactLoopModel m w'

theorem exactLoop_spec : ∀ (m : Nat) (r : Regs), (r rKC).length = m → Clean r →
    ∃ t r', Exec (.repeat rKC exactClause) r t ((exactLoopModel m (r rW)).isSome, r') ∧
      t ≤ m * (120 * (r rW).length + 201) + 2 := by
  intro m
  induction m with
  | zero =>
    intro r hm _
    exact ⟨2, r, Exec.repeatDone (List.eq_nil_of_length_eq_zero hm), by omega⟩
  | succ m ih =>
    intro r hm hc
    obtain ⟨b, tail, hkc⟩ : ∃ b tail, r rKC = b :: tail := by
      cases h : r rKC with
      | nil => rw [h] at hm; simp at hm
      | cons b tail => exact ⟨b, tail, rfl⟩
    let r₀ := set r rKC tail
    have hc₀ : Clean r₀ := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc
      exact ⟨by simp +decide [r₀, h1], by simp +decide [r₀, h2], by simp +decide [r₀, h3], by simp +decide [r₀, h4],
        by simp +decide [r₀, h5], by simp +decide [r₀, h6], by simp +decide [r₀, h7]⟩
    have hw₀ : r₀ rW = r rW := by simp +decide [r₀]
    obtain ⟨t1, r1, e1, ht1, h1⟩ := exactClause_spec r₀ hc₀
    rw [hw₀] at e1 ht1 h1
    cases hmod : exactClauseModel (r rW) with
    | none =>
      rw [hmod] at e1
      refine ⟨t1 + 1, r1, ?_, ?_⟩
      · simpa [exactLoopModel, hmod] using Exec.repeatFailure hkc e1
      · have : 0 ≤ m * (120 * (r rW).length + 201) := Nat.zero_le _
        rw [Nat.succ_mul] <;> omega
    | some w' =>
      rw [hmod] at e1
      obtain ⟨hw1, hc1, hl1⟩ := h1 w' hmod
      have hkc1 : (r1 rKC).length = m := by
        have := exec_frame e1 rKC (by decide)
        simp only at this
        rw [this]
        simp [r₀]
        rw [hkc] at hm
        simpa using hm
      obtain ⟨t2, r2, e2, ht2⟩ := ih r1 hkc1 hc1
      rw [hw1] at e2 ht2
      refine ⟨t1 + t2 + 1, r2, ?_, ?_⟩
      · simpa [exactLoopModel, hmod] using Exec.repeatNext hkc e1 e2
      · have := Nat.mul_le_mul_left m (show 120 * w'.length + 201 ≤ 120 * (r rW).length + 201 by
          omega)
        rw [Nat.succ_mul] <;> omega

/-! ### The whole check -/

def exactCheck : Command 23 :=
  .seq (.copy rIn rW rS) (.seq (readUnaryC rW rKC rG) (.repeat rKC exactClause))

/-- The decision of `exactCheck` on an input word. -/
def exactModel (x : Word) : Bool :=
  match unaryModel x [] with
  | (false, _, _) => false
  | (true, rest, kc) => (exactLoopModel kc.length rest).isSome

/-- Registers `7, …, 23` are empty. -/
def HighEmpty (r : Regs) : Prop := ∀ j : Fin 24, 7 ≤ j.val → r j = []

theorem exactCheck_writes : ∀ j : Fin 24, j.val < 7 → writes exactCheck j = false := by
  decide

theorem exactCheck_spec (r : Regs) (hr : HighEmpty r) :
    ∃ t r', Exec exactCheck r t (exactModel (r rIn), r') ∧
      t ≤ 250 * ((r rIn).length + 1) ^ 2 ∧ ∀ j : Fin 24, j.val < 7 → r' j = r j := by
  let r₁ := set r rW (r rIn)
  have ec : Exec (.copy rIn rW rS) r ((r rW).length + 5 * (r rIn).length + 6) (true, r₁) :=
    Exec.copy (by decide) (by decide) (by decide) (hr rS (by decide))
  have hW0 : (r rW).length = 0 := by simp [hr rW (by decide)]
  obtain ⟨t2, r₂, e2, ht2, hw2, hk2, hg2, fr2⟩ := readUnaryC_spec rW rKC rG (by decide)
    (by decide) (by decide) r₁ (by simp +decide [r₁, hr rG (by decide)])
  have e1w : r₁ rW = r rIn := by simp [r₁]
  have e1k : r₁ rKC = [] := by simp +decide [r₁, hr rKC (by decide)]
  rw [e1w, e1k] at e2 hw2 hk2
  rw [e1w] at ht2
  have hframe : ∀ (res : Bool × Regs) (t : Nat), Exec exactCheck r t res →
      ∀ j : Fin 24, j.val < 7 → res.2 j = r j := by
    intro res t h j hj
    exact exec_frame h j (exactCheck_writes j hj)
  cases hu : unaryModel (r rIn) [] with
  | mk b rest =>
    obtain ⟨rest, kc⟩ := rest
    rw [hu] at e2 hw2 hk2
    dsimp only at hw2 hk2
    cases b with
    | false =>
      have he : Exec exactCheck r _ (false, r₂) :=
        Exec.seq ec (Exec.seqFailure (second := .repeat rKC exactClause) e2)
      refine ⟨_, r₂, by simpa [exactModel, hu] using he, ?_, hframe _ _ he⟩
      have : (r rIn).length + 1 ≤ ((r rIn).length + 1) ^ 2 := Nat.le_self_pow (by decide) _
      omega
    | true =>
      have hlen := unaryModel_length (r rIn) []
      rw [hu] at hlen
      simp only [List.length_nil, Nat.add_zero] at hlen
      have hc₂ : Clean r₂ := by
        have z : ∀ j : Fin 24, j ≠ rW → j ≠ rKC → j ≠ rG → 7 ≤ j.val → r₂ j = [] := by
          intro j h1 h2 h3 h4
          rw [fr2 j h1 h2 h3]
          simp [r₁, StackMachine.set_other _ h1, hr j h4]
        exact ⟨z rA (by decide) (by decide) (by decide) (by decide),
          z rB (by decide) (by decide) (by decide) (by decide),
          z rC (by decide) (by decide) (by decide) (by decide),
          z rT1 (by decide) (by decide) (by decide) (by decide),
          z rT2 (by decide) (by decide) (by decide) (by decide),
          z rS (by decide) (by decide) (by decide) (by decide), hg2⟩
      obtain ⟨t3, r₃, e3, ht3⟩ := exactLoop_spec kc.length r₂ (by rw [hk2]) hc₂
      rw [hw2] at e3 ht3
      have he : Exec exactCheck r _ ((exactLoopModel kc.length rest).isSome, r₃) :=
        Exec.seq ec (Exec.seq e2 e3)
      refine ⟨_, r₃, by simpa [exactModel, hu] using he, ?_, hframe _ _ he⟩
      have hk : kc.length ≤ (r rIn).length := by omega
      have hrest : rest.length ≤ (r rIn).length := by omega
      have h1 := Nat.mul_le_mul hk
        (show 120 * rest.length + 201 ≤ 120 * (r rIn).length + 201 by omega)
      generalize (r rIn).length = n at *
      have h2 : (n + 1) ^ 2 = n * n + 2 * n + 1 := by
        rw [Nat.pow_two]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      rw [h2]
      have h3 : n * (120 * n + 201) = 120 * (n * n) + 201 * n := by
        simp only [Nat.mul_add, Nat.mul_left_comm n 120 n, Nat.mul_comm n 201]
      omega

/-! ### Semantics on encoded formulas -/

theorem header3Model_writeNat (n : Nat) (rest : Word) :
    header3Model (writeNat n ++ rest) = if n = 3 then some rest else none := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 4 => simp [writeNat, header3Model]

abbrev exactOK (c : Clause) : Prop := c.length = 3 ∧ (c.map Literal.var).Nodup

theorem exactClauseModel_encode (c : Clause) (rest : Word) :
    exactClauseModel (encodeClause c ++ rest) = if exactOK c then some rest else none := by
  unfold encodeClause writeList
  rw [List.append_assoc, exactClauseModel, readThreeModel, header3Model_writeNat]
  by_cases h3 : c.length = 3
  · match c, h3 with
    | [l1, l2, l3], _ =>
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, ↓reduceIte,
        writeValues, List.append_assoc, List.append_nil]
      rw [litModel_encodeLiteral]; dsimp only; rw [litModel_encodeLiteral]; dsimp only
      rw [litModel_encodeLiteral]; dsimp only
      simp only [distinctThree, List.length_replicate, List.append_nil]
      by_cases e12 : l1.var = l2.var <;> by_cases e13 : l1.var = l3.var <;>
        by_cases e23 : l2.var = l3.var <;> simp [exactOK, e12, e13, e23]
  · simp [h3, exactOK]

theorem exactLoopModel_encode (f : CNF) (rest : Word) :
    exactLoopModel f.length (writeValues encodeClause f ++ rest) =
      if ∀ c ∈ f, exactOK c then some rest else none := by
  induction f with
  | nil => simp [exactLoopModel, writeValues]
  | cons c f ih =>
    simp only [List.length_cons, exactLoopModel, writeValues, List.append_assoc,
      exactClauseModel_encode, List.forall_mem_cons]
    by_cases hc : exactOK c
    · rw [ite_eq_left hc]
      dsimp only
      rw [ih]
      by_cases hf : ∀ a ∈ f, exactOK a
      · rw [ite_eq_left hf, ite_eq_left ⟨hc, hf⟩]
      · rw [ite_eq_right hf, ite_eq_right (fun h => hf h.2)]
    · rw [ite_eq_right hc]
      dsimp only
      rw [ite_eq_right (fun h => hc h.1)]

theorem exactModel_encode (f : CNF) : exactModel (encode f) = true ↔ IsExactThreeCNF f := by
  have h := unaryModel_writeNat f.length (writeValues encodeClause f) []
  simp only [List.append_nil] at h
  unfold encode writeList
  rw [exactModel, h]
  simp only [List.length_replicate]
  have := exactLoopModel_encode f []
  simp only [List.append_nil] at this
  rw [this]
  by_cases hf : ∀ c ∈ f, exactOK c
  · rw [ite_eq_left hf]
    simp only [Option.isSome_some, true_iff]
    exact hf
  · rw [ite_eq_right hf]
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact hf

end Complexity.Restricted
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Restricted/Embed.lean` (module `CobhamLean.Vendor.Complexity.Restricted.Embed`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Restricted/Embed.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Running a program on the low registers of a larger register file

`embed h p` runs the stack program `p` (with registers `0, …, k`) on the registers
`0, …, k` of a register file `0, …, K`; the other registers are untouched. Execution counts
are unchanged.
-/

@[expose] public section

namespace Complexity.Restricted

open StackProgram
open StackMachine (Registers set branch)

variable {k K : Nat}

def liftReg (h : k ≤ K) (j : Fin (k + 1)) : Fin (K + 1) := Fin.castLE (by omega) j

def embedOp (h : k ≤ K) {L : Type} : Op k L → Op K L
  | .halt b => .halt b
  | .goto q => .goto q
  | .push j b q => .push (liftReg h j) b q
  | .pop j e z o => .pop (liftReg h j) e z o
  | .peek j e z o => .peek (liftReg h j) e z o

def embed (h : k ≤ K) {L : Type} (p : Program k L) : Program K L where
  start := p.start
  code := fun q => embedOp h (p.code q)

/-- The low registers of a larger register file. -/
def low (h : k ≤ K) (R : Registers K) : Registers k := fun j => R (liftReg h j)

/-- Replace the low registers of `R` by `r`. -/
def merge (_h : k ≤ K) (R : Registers K) (r : Registers k) : Registers K :=
  fun i => if hi : i.val < k + 1 then r ⟨i.val, hi⟩ else R i

theorem liftReg_inj (h : k ≤ K) {i j : Fin (k + 1)} (hij : liftReg h i = liftReg h j) : i = j := by
  apply Fin.ext
  have := congrArg Fin.val hij
  simpa [liftReg] using this

@[simp] theorem low_merge (h : k ≤ K) (R : Registers K) (r : Registers k) :
    low h (merge h R r) = r := by
  funext j
  simp [low, merge, liftReg]

@[simp] theorem merge_low (h : k ≤ K) (R : Registers K) : merge h R (low h R) = R := by
  funext i
  simp only [merge, low, liftReg]
  split
  · rfl
  · rfl

@[simp] theorem merge_merge (h : k ≤ K) (R : Registers K) (r r' : Registers k) :
    merge h (merge h R r) r' = merge h R r' := by
  funext i
  simp only [merge]
  split <;> rfl

theorem merge_high (h : k ≤ K) (R : Registers K) (r : Registers k) (i : Fin (K + 1))
    (hi : k + 1 ≤ i.val) : merge h R r i = R i := by
  simp only [merge]
  split
  · omega
  · rfl

theorem merge_set (h : k ≤ K) (R : Registers K) (r : Registers k) (j : Fin (k + 1)) (v : List Bool) :
    merge h R (set r j v) = set (merge h R r) (liftReg h j) v := by
  funext i
  simp only [merge, StackMachine.set, liftReg]
  by_cases hi : i.val < k + 1
  · simp only [hi, dite_true]
    by_cases hij : i = Fin.castLE (by omega) j
    · simp [hij]
    · have : (⟨i.val, hi⟩ : Fin (k + 1)) ≠ j := by
        intro e
        apply hij
        apply Fin.ext
        simp [← e]
      simp [this, hij]
  · simp only [hi, dite_false]
    have : i ≠ Fin.castLE (by omega) j := by
      intro e
      apply hi
      rw [e]
      simp
    simp [this]

theorem step_embed (h : k ≤ K) {L : Type} (p : Program k L) (q : L) (R : Registers K) :
    StackProgram.step (embed h p) q R = match StackProgram.step p q (low h R) with
      | .inl (b, r') => .inl (b, merge h R r')
      | .inr (q', r') => .inr (q', merge h R r') := by
  have hl : ∀ j, low h R j = R (liftReg h j) := fun j => rfl
  cases hc : p.code q with
  | halt b => simp [StackProgram.step, embed, embedOp, hc]
  | goto q' => simp [StackProgram.step, embed, embedOp, hc]
  | push j b q' =>
    simp only [StackProgram.step, embed, embedOp, hc]
    rw [merge_set, merge_low, hl]
  | pop j e z o =>
    simp only [StackProgram.step, embed, embedOp, hc]
    rw [merge_set, merge_low, hl]
  | peek j e z o => simp [StackProgram.step, embed, embedOp, hc, hl]

theorem exec_embed (h : k ≤ K) {L : Type} {p : Program k L} {q : L} {r : Registers k} {t : Nat}
    {res : Bool × Registers k} (hx : Exec p q r t res) :
    ∀ R : Registers K, low h R = r → Exec (embed h p) q R t (res.1, merge h R res.2) := by
  induction hx with
  | halt hs =>
    intro R hR
    apply Exec.halt
    rw [step_embed, hR, hs]
  | @next q r q' r' t result hs _ ih =>
    intro R hR
    apply Exec.next (q' := q') (r' := merge h R r')
    · rw [step_embed, hR, hs]
    · have := ih (merge h R r') (low_merge h R r')
      simpa using this

end Complexity.Restricted
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Restricted/CheckedVerifier.lean` (module `CobhamLean.Vendor.Complexity.Restricted.CheckedVerifier`). Core-only source: compatibility preamble. 4 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Restricted/CheckedVerifier.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# The 3-SAT verifier with an extra syntactic check

`checkedVerifier check` unpacks the verifier input `pairWords x w`, runs the command `check`
on `x` (in registers `7, …, 23`, leaving registers `0, …, 6` unchanged) and, if it accepts,
runs the 3-SAT verifier of `Complexity.StackThreeCNFVerifier` on `x` and `w`. A check that
halts within a cubic bound gives an NP verifier for every language between "3-SAT words
accepted by the check" and 3-SAT (`inNP_of_check`).
-/

@[expose] public section

namespace Complexity.Restricted

open StackProgram
open StackTableauProgram (Command)
open StackMachine (Registers set)

theorem h6 : 6 ≤ 23 := by decide

def checkedVerifier (check : Command 23) :=
  StackProgram.seq (embed h6 StackPair.unpack)
    (StackProgram.seq (StackTableauProgram.compile check)
      (embed h6 StackThreeCNFVerifier.threeVerifier))

def checkedEncoding (check : Command 23) :=
  StackPair.unpackEncoding.sum
    ((StackTableauProgram.encoding check).sum StackThreeCNFVerifier.threeVerifierEncoding)

def checkedMachine (check : Command 23) : StackMachine.Machine :=
  StackProgram.compile (checkedVerifier check) (checkedEncoding check)

def checkedDecision (model : Word → Bool) (word : Word) : Bool :=
  match StackPair.decodePair word with
  | none => false
  | some (x, w) => model x && SATVerifier.verifyThree x w

/-- A correct check of the input word with a cubic instruction bound. -/
structure CheckSpec (check : Command 23) (model : Word → Bool) (cc : Nat) : Prop where
  writes_low : ∀ j : Fin 24, j.val < 7 → writes check j = false
  runs : ∀ r : Regs, HighEmpty r →
    ∃ t r', StackTableauProgram.Exec check r t (model (r rIn), r') ∧
      t ≤ cc * ((r rIn).length + 1) ^ 3

theorem low_initial (word : Word) :
    low h6 (fun j : Fin 24 => if j = 0 then word else []) = StackPair.initial word := by
  funext j
  simp only [low, liftReg, StackPair.initial, StackPair.input]
  congr 1
  apply propext
  constructor
  · intro h; apply Fin.ext; have := congrArg Fin.val h; simpa using this
  · intro h; subst h; rfl

theorem checkedVerifier_runs {check : Command 23} {model : Word → Bool} {cc : Nat}
    (hc : CheckSpec check model cc) (word : Word) :
    ∃ t out, t ≤ (cc + 80) * (word.length + 1) ^ 3 ∧
      Exec (checkedVerifier check) (checkedVerifier check).start
        (fun j : Fin 24 => if j = 0 then word else []) t (checkedDecision model word, out) := by
  let R0 : Regs := fun j => if j = 0 then word else []
  obtain ⟨t1, out1, ht1, e1, hout1⟩ := StackPair.unpack_runs word
  have E1 := exec_embed h6 e1 R0 (low_initial word)
  have hpow1 : word.length + 1 ≤ (word.length + 1) ^ 3 := Nat.le_self_pow (by decide) _
  cases hd : StackPair.decodePair word with
  | none =>
    rw [hd] at E1
    refine ⟨t1, merge h6 R0 out1, ?_, ?_⟩
    · have : 0 ≤ cc * (word.length + 1) ^ 3 := Nat.zero_le _
      rw [Nat.add_mul] <;> omega
    · have h := exec_seq_failure (embed h6 StackPair.unpack) (StackProgram.seq
        (StackTableauProgram.compile check) (embed h6 StackThreeCNFVerifier.threeVerifier)) E1
      have hdec : checkedDecision model word = false := by simp [checkedDecision, hd]
      rw [hdec]
      exact h
  | some val =>
    obtain ⟨x, w⟩ := val
    rw [hd] at E1
    have hw := (StackPair.decodePair_eq_some_iff word x w).mp hd
    have hlen : word.length = 2 * x.length + w.length + 1 := by simp [hw, pairWords] <;> omega
    rw [hout1 x w hd] at E1
    let R1 := merge h6 R0 (StackPair.unpacked x w)
    have hR1high : HighEmpty R1 := by
      intro j hj
      have : R1 j = R0 j := merge_high h6 R0 _ j (by omega)
      rw [this]
      simp only [R0]
      split
      · rename_i h; subst h; simp at hj
      · rfl
    have hR1in : R1 rIn = x := by simp [R1, merge, StackPair.unpacked, StackPair.input]
    have E1' : Exec (embed h6 StackPair.unpack) StackPair.unpack.start R0 t1 (true, R1) := E1
    obtain ⟨t2, r2, e2, ht2⟩ := hc.runs R1 hR1high
    rw [hR1in] at e2 ht2
    have E2 := e2.compile
    have hframe : ∀ j : Fin 24, j.val < 7 → r2 j = R1 j :=
      fun j hj => exec_frame e2 j (hc.writes_low j hj)
    have hx1 : x.length + 1 ≤ word.length + 1 := by omega
    have hsq : (x.length + 1) ^ 3 ≤ (word.length + 1) ^ 3 := Nat.pow_le_pow_left hx1 3
    have ht2' : t2 ≤ cc * (word.length + 1) ^ 3 :=
      Nat.le_trans ht2 (Nat.mul_le_mul_left cc hsq)
    cases hm : model x with
    | false =>
      rw [hm] at E2
      refine ⟨t1 + t2, r2, ?_, ?_⟩
      · rw [Nat.add_mul] <;> omega
      · have h := exec_seq _ _ E1' (exec_seq_failure (StackTableauProgram.compile check)
          (embed h6 StackThreeCNFVerifier.threeVerifier) E2)
        have hdec : checkedDecision model word = false := by simp [checkedDecision, hd, hm]
        rw [hdec]
        exact h
    | true =>
      rw [hm] at E2
      have hlow2 : low h6 r2 = StackCNFVerifier.initialRegisters x w := by
        funext j
        simp only [low]
        rw [hframe (liftReg h6 j) (by simp [liftReg])]
        show low h6 R1 j = _
        rw [low_merge]
        rfl
      obtain ⟨t3, out3, ht3, e3⟩ := StackThreeCNFVerifier.threeVerifier_runs
        (x.length + w.length) w (StackCNFVerifier.initialRegisters x w)
        (StackCNFVerifier.initialRegisters_bounded x w)
      have E3 := exec_embed h6 e3 r2 hlow2
      have hin : StackCNFVerifier.initialRegisters x w StackCNFVerifier.input = x := by
        simp [StackCNFVerifier.initialRegisters]
      rw [hin] at E3
      refine ⟨t1 + (t2 + t3), merge h6 r2 out3, ?_, ?_⟩
      · have hcube := StackThreeCNFVerifier.threeVerifierCost_le_cubic (x.length + w.length)
        have hb : x.length + w.length + 1 ≤ word.length + 1 := by omega
        have := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hb 3)
        rw [Nat.add_mul] <;> omega
      · have h := exec_seq _ _ E1' (exec_seq _ _ E2 E3)
        have hdec : checkedDecision model word = SATVerifier.verifyThree x w := by
          simp [checkedDecision, hd, hm]
        rw [hdec]
        exact h

theorem checkedMachine_runs {check : Command 23} {model : Word → Bool} {cc : Nat}
    (hc : CheckSpec check model cc) (word : Word) :
    ∃ out, StackMachine.runInput (checkedMachine check) ((cc + 80) * (word.length + 1) ^ 3) word =
      some (checkedDecision model word, out) := by
  obtain ⟨t, out, ht, he⟩ := checkedVerifier_runs hc word
  exact ⟨out, StackMachine.run_mono _ ht _ _ (compile_exec (checkedEncoding check) he)⟩

theorem checkedMachine_accepts_iff {check : Command 23} {model : Word → Bool} {cc : Nat}
    (hc : CheckSpec check model cc) (x w : Word) :
    Accepts (StackCompile.compile (checkedMachine check)) (pairWords x w) ↔
      (model x && SATVerifier.verifyThree x w) = true := by
  obtain ⟨out₀, hrun⟩ := checkedMachine_runs hc (pairWords x w)
  rw [StackCompile.accepts_iff _ _ ⟨_, _, _, hrun⟩]
  have hdec : checkedDecision model (pairWords x w) = (model x && SATVerifier.verifyThree x w) := by
    simp [checkedDecision]
  rw [hdec] at hrun
  constructor
  · rintro ⟨t, out, h⟩
    have heq := StackMachine.run_deterministic _ _ h hrun
    exact (congrArg Prod.fst heq).symm
  · intro h
    rw [h] at hrun
    exact ⟨_, _, hrun⟩

theorem checkedMachine_polynomial {check : Command 23} {model : Word → Bool} {cc : Nat}
    (hc : CheckSpec check model cc) :
    PolynomialTimeMachine (StackCompile.compile (checkedMachine check)) := by
  apply StackCompile.polynomialTimeMachine_of_stack (checkedMachine check)
    (powerBound (cc + 80) 3) (PolynomialBound.power (cc + 80) 3)
  intro input
  obtain ⟨out, h⟩ := checkedMachine_runs hc input
  exact ⟨_, _, out, by simp [powerBound_eq], h⟩

/-- A language of 3-SAT words cut out by a bounded check is in NP. -/
theorem inNP_of_check {L : Language} {check : Command 23} {model : Word → Bool} {cc : Nat}
    (hc : CheckSpec check model cc)
    (hsound : ∀ x, model x = true → SAT.ThreeSAT x → L x)
    (hcomplete : ∀ x, L x → model x = true ∧ SAT.ThreeSAT x) : InNP L := by
  refine ⟨StackCompile.compile (checkedMachine check), 1, 1, checkedMachine_polynomial hc, ?_⟩
  intro input
  constructor
  · intro hL
    obtain ⟨hm, h3⟩ := hcomplete input hL
    obtain ⟨w, hlen, hv⟩ := SATVerifier.verifyThree_complete h3
    refine ⟨w, ?_, (checkedMachine_accepts_iff hc input w).mpr (by simp [hm, hv])⟩
    simpa [powerBound_eq] using Nat.le_trans hlen (Nat.le_succ input.length)
  · rintro ⟨w, _, hacc⟩
    have h := (checkedMachine_accepts_iff hc input w).mp hacc
    simp only [Bool.and_eq_true] at h
    exact hsound input h.1 (SATVerifier.verifyThree_sound h.2)

end Complexity.Restricted
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Restricted/ExactMembership.lean` (module `CobhamLean.Vendor.Complexity.Restricted.ExactMembership`). Core-only source: compatibility preamble. 1 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Restricted/ExactMembership.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Exactly-3-SAT is in NP

The verifier checks the exactly-3 shape with `exactCheck` and then runs the 3-SAT verifier.
-/

@[expose] public section

namespace Complexity.Restricted

theorem exactCheck_checkSpec : CheckSpec exactCheck exactModel 250 where
  writes_low := exactCheck_writes
  runs := by
    intro r hr
    obtain ⟨t, r', e, ht, _⟩ := exactCheck_spec r hr
    refine ⟨t, r', e, Nat.le_trans ht (Nat.mul_le_mul_left 250 ?_)⟩
    exact Nat.pow_le_pow_right (by omega) (by decide)

theorem exactThreeSAT_inNP : InNP SAT.ExactThreeSAT := by
  apply inNP_of_check exactCheck_checkSpec
  · rintro x hm ⟨f, rfl, _, hs⟩
    exact ⟨f, rfl, (exactModel_encode f).mp hm, hs⟩
  · rintro x ⟨f, rfl, hex, hs⟩
    refine ⟨(exactModel_encode f).mpr hex, f, rfl, ?_, hs⟩
    intro c hc
    rw [(hex c hc).1] <;> exact Nat.le_refl 3

end Complexity.Restricted
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Restricted/Chain.lean` (module `CobhamLean.Vendor.Complexity.Restricted.Chain`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Restricted/Chain.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Implication chains over an abstract literal type

A clause `a₀ ∨ a₁ ∨ … ∨ a_(k-1)` with `k ≥ 4` is split into the three-literal clauses
`a₀ ∨ a₁ ∨ z₁`, `¬z₁ ∨ a₂ ∨ z₂`, …, `¬z_(k-3) ∨ a_(k-2) ∨ a_(k-1)`; clauses with two or three
literals are kept. The literal type is abstract (`zp j` and `zn j` are the two signs of the
chain variable `z_j`), so the same definition serves for literal expressions and for literal
values. This file proves the semantic facts used by the restricted-SAT reductions.
-/

@[expose] public section

namespace Complexity.Restricted

/-- The chain of clauses for `a :: rest`, starting with chain variable number `j`. -/
def chainFrom {α : Type} (zp zn : Nat → α) : α → List α → Nat → List (List α)
  | a, [], _ => [[a]]
  | a, [b], _ => [[a, b]]
  | a, [b, c], _ => [[a, b, c]]
  | a, b :: c :: d :: rest, j => [a, b, zp j] :: chainFrom zp zn (zn j) (c :: d :: rest) (j + 1)

/-- The chain of a clause; chain variables are numbered from `1`. -/
def gadget {α : Type} (zp zn : Nat → α) : List α → List (List α)
  | [] => []
  | a :: rest => chainFrom zp zn a rest 1

theorem chainFrom_map {α β : Type} (f : α → β) (zp zn : Nat → α) (a : α) (rest : List α)
    (j : Nat) :
    chainFrom (fun i => f (zp i)) (fun i => f (zn i)) (f a) (rest.map f) j =
      (chainFrom zp zn a rest j).map (List.map f) := by
  induction rest generalizing a j with
  | nil => rfl
  | cons b tail ih =>
    match tail, ih with
    | [], _ => rfl
    | [c], _ => rfl
    | c :: d :: rest, ih =>
      simp only [List.map_cons, chainFrom]
      have h := ih (zn j) (j + 1)
      simp only [List.map_cons] at h
      rw [h]
      rfl

theorem gadget_map {α β : Type} (f : α → β) (zp zn : Nat → α) (xs : List α) :
    gadget (fun i => f (zp i)) (fun i => f (zn i)) (xs.map f) = (gadget zp zn xs).map (List.map f) := by
  cases xs with
  | nil => rfl
  | cons a rest => exact chainFrom_map f zp zn a rest 1

/-- Every clause of a chain built from at least two literals has two or three literals. -/
theorem chainFrom_length {α : Type} (zp zn : Nat → α) (a : α) (rest : List α) (j : Nat)
    (hrest : rest ≠ []) :
    ∀ c ∈ chainFrom zp zn a rest j, c.length = 2 ∨ c.length = 3 := by
  induction rest generalizing a j with
  | nil => exact absurd rfl hrest
  | cons b tail ih =>
    match tail, ih with
    | [], _ => intro c hc; simp [chainFrom] at hc; subst hc; simp
    | [c], _ => intro c' hc; simp [chainFrom] at hc; subst hc; simp
    | c :: d :: rest, ih =>
      intro c' hc
      simp only [chainFrom, List.mem_cons] at hc
      rcases hc with hc | hc
      · subst hc; simp
      · exact ih (zn j) (j + 1) (by simp) c' hc

/-- If every clause of the chain holds, the original clause holds. -/
theorem chainFrom_sound {α : Type} (val : α → Bool) (zp zn : Nat → α)
    (hz : ∀ i, val (zn i) = !val (zp i)) (a : α) (rest : List α) (j : Nat)
    (h : ∀ c ∈ chainFrom zp zn a rest j, c.any val = true) :
    (val a || rest.any val) = true := by
  induction rest generalizing a j with
  | nil => simpa [chainFrom] using h
  | cons b tail ih =>
    match tail, ih with
    | [], _ => simpa [chainFrom] using h
    | [c], _ => simpa [chainFrom, Bool.or_assoc] using h
    | c :: d :: rest, ih =>
      have h₁ : ([a, b, zp j] : List α).any val = true := h _ (by simp [chainFrom])
      have h₂ := ih (zn j) (j + 1) (fun c hc => h c (by simp [chainFrom, hc]))
      rw [hz] at h₂
      cases hzj : val (zp j)
      · simp only [hzj, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at h₁
        simp only [List.any_cons, Bool.or_eq_true]
        rcases h₁ with h | h <;> simp [h]
      · have key : (c :: d :: rest).any val = true := by simpa [hzj] using h₂
        rw [List.any_cons, key]
        simp

/-- With the intended values of the chain variables, every clause of the chain holds. -/
theorem chainFrom_complete {α : Type} (val : α → Bool) (zp zn : Nat → α) (a : α)
    (rest : List α) (j : Nat)
    (hz : ∀ i, i + 2 < rest.length →
      val (zp (j + i)) = !(val a || (rest.take (i + 1)).any val) ∧
      val (zn (j + i)) = (val a || (rest.take (i + 1)).any val))
    (h : (val a || rest.any val) = true) :
    ∀ c ∈ chainFrom zp zn a rest j, c.any val = true := by
  induction rest generalizing a j with
  | nil => intro c hc; simp [chainFrom] at hc; subst hc; simpa using h
  | cons b tail ih =>
    match tail, ih, hz with
    | [], _, _ => intro c hc; simp [chainFrom] at hc; subst hc; simpa using h
    | [c], _, _ => intro c' hc; simp [chainFrom] at hc; subst hc; simpa [Bool.or_assoc] using h
    | c :: d :: rest, ih, hz =>
      intro c' hc
      simp only [chainFrom, List.mem_cons] at hc
      have h0 := hz 0 (by simp)
      simp only [Nat.add_zero, List.take_succ_cons, List.take_zero, List.any_cons,
        List.any_nil, Bool.or_false] at h0
      rcases hc with hc | hc
      · subst hc
        simp only [List.any_cons, List.any_nil, Bool.or_false, h0.1]
        cases val a <;> cases val b <;> rfl
      · refine ih (zn j) (j + 1) ?_ ?_ c' hc
        · intro i hi
          have hi' := hz (i + 1) (by simp at hi ⊢; omega)
          have e1 : j + 1 + i = j + (i + 1) := by omega
          rw [e1, h0.2]
          simp only [List.take_succ_cons, List.any_cons] at hi'
          simpa [Bool.or_assoc] using hi'
        · rw [h0.2]
          simpa [Bool.or_assoc] using h

/-- Distinct variables in the clause and fresh chain variables give distinct variables in
every clause of the chain. -/
theorem chainFrom_nodup {α : Type} (vars : α → Nat) (zp zn : Nat → α)
    (hzn : ∀ i, vars (zn i) = vars (zp i))
    (hinj : ∀ i i', vars (zp i) = vars (zp i') → i = i') (a : α) (rest : List α) (j : Nat)
    (hnodup : ((a :: rest).map vars).Nodup)
    (hfresh : ∀ i, j ≤ i → vars (zp i) ∉ (a :: rest).map vars) :
    ∀ c ∈ chainFrom zp zn a rest j, (c.map vars).Nodup := by
  induction rest generalizing a j with
  | nil => intro c hc; simp [chainFrom] at hc; subst hc; simp
  | cons b tail ih =>
    match tail, ih with
    | [], _ => intro c hc; simp [chainFrom] at hc; subst hc; simpa using hnodup
    | [c], _ => intro c' hc; simp [chainFrom] at hc; subst hc; simpa using hnodup
    | c :: d :: rest, ih =>
      intro c' hc
      simp only [chainFrom, List.mem_cons] at hc
      have hj := hfresh j (Nat.le_refl j)
      have h1 := (List.nodup_cons.mp hnodup).1
      have h2 : (List.map vars (c :: d :: rest)).Nodup :=
        (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).2
      rcases hc with hc | hc
      · subst hc
        have hab : vars a ≠ vars b := fun h => h1 (by rw [h]; simp)
        have hza : vars (zp j) ≠ vars a := fun h => hj (by rw [h]; simp)
        have hzb : vars (zp j) ≠ vars b := fun h => hj (by rw [h]; simp)
        simp [List.nodup_cons, hab, Ne.symm hza, Ne.symm hzb]
      · refine ih (zn j) (j + 1) ?_ ?_ c' hc
        · refine List.nodup_cons.mpr ⟨?_, h2⟩
          rw [hzn]
          exact fun h => hj (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        · intro i hi h
          rcases List.mem_cons.mp h with h | h
          · rw [hzn] at h
            have := hinj _ _ h
            omega
          · exact hfresh i (by omega) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))

end Complexity.Restricted
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Restricted/Copies.lean` (module `CobhamLean.Vendor.Complexity.Restricted.Copies`). Core-only source: compatibility preamble. 3 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Restricted/Copies.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Occurrence copies and implication cycles

The list-level core of the restricted-SAT reductions. The input is a list of *entries*
`(c, r, lits)`: a clause `lits` whose literal number `i` sits at the static position `c + i`
of a clause program, emitted at the dynamic *slot* `r`. Distinct entries own distinct
position–slot pairs.

Every literal occurrence `⟨v, s⟩` at position `p` and slot `r` is replaced by the negative
literal of a copy variable `wVal v p r`, which stands for `x_v` if `s` is negative and for
`¬x_v` if `s` is positive. Long clauses are split by implication chains with chain variables
`zVal q r`. For every variable `v < N`, a cycle of two-literal implications through all
positions and slots forces all copies of `v` to agree. The resulting formula `output` is
equisatisfiable with the clauses of the entries, its clauses have two or three literals on
distinct variables, and (see `Complexity.Restricted.Counting`) every variable occurs at most
once positively and at most twice negatively.
-/

@[expose] public section

namespace Complexity.Restricted

open Complexity.SAT

/-- The copy of variable `v` at literal position `p` and slot `r` (even). -/
def wVal (Pt R v p r : Nat) : Nat := 2 * ((v * Pt + p) * R + r)

/-- The chain variable of literal position `q` and slot `r` (odd). -/
def zVal (R q r : Nat) : Nat := 2 * (q * R + r) + 1

theorem divR {q r R : Nat} (h : r < R) : (q * R + r) / R = q := by
  rw [Nat.add_comm, Nat.add_mul_div_right r q (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

theorem modR {q r R : Nat} (h : r < R) : (q * R + r) % R = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

theorem wVal_mod_two (Pt R v p r : Nat) : wVal Pt R v p r % 2 = 0 := by
  unfold wVal; omega

theorem wVal_div_two (Pt R v p r : Nat) : wVal Pt R v p r / 2 = (v * Pt + p) * R + r := by
  unfold wVal; omega

theorem zVal_mod_two (R q r : Nat) : zVal R q r % 2 = 1 := by
  unfold zVal; omega

theorem zVal_div_two (R q r : Nat) : zVal R q r / 2 = q * R + r := by
  unfold zVal; omega

theorem wVal_ne_zVal (Pt R v p r q r' : Nat) : wVal Pt R v p r ≠ zVal R q r' := by
  unfold wVal zVal; omega

theorem wVal_inj {Pt R v p r v' p' r' : Nat} (hp : p < Pt) (hp' : p' < Pt) (hr : r < R)
    (hr' : r' < R) (h : wVal Pt R v p r = wVal Pt R v' p' r') : v = v' ∧ p = p' ∧ r = r' := by
  have h2 : (v * Pt + p) * R + r = (v' * Pt + p') * R + r' := by unfold wVal at h; omega
  have hq : v * Pt + p = v' * Pt + p' := by
    have := congrArg (· / R) h2
    simpa only [divR hr, divR hr'] using this
  have hrr : r = r' := by
    have := congrArg (· % R) h2
    simpa only [modR hr, modR hr'] using this
  have hpp : p = p' := by
    have := congrArg (· % Pt) hq
    simpa only [Nat.mul_comm v Pt, Nat.mul_comm v' Pt, Nat.mul_add_mod, Nat.mod_eq_of_lt hp,
      Nat.mod_eq_of_lt hp'] using this
  have hvv : v = v' := by
    have := congrArg (· / Pt) hq
    have hPt : 0 < Pt := by omega
    simp only [Nat.mul_comm v Pt, Nat.mul_comm v' Pt] at this
    rwa [Nat.mul_add_div hPt, Nat.mul_add_div hPt, Nat.div_eq_of_lt hp, Nat.div_eq_of_lt hp',
      Nat.add_zero, Nat.add_zero] at this
  exact ⟨hvv, hpp, hrr⟩

theorem zVal_inj {R q r q' r' : Nat} (hr : r < R) (hr' : r' < R)
    (h : zVal R q r = zVal R q' r') : q = q' ∧ r = r' := by
  have h2 : q * R + r = q' * R + r' := by unfold zVal at h; omega
  constructor
  · have := congrArg (· / R) h2
    simpa only [divR hr, divR hr'] using this
  · have := congrArg (· % R) h2
    simpa only [modR hr, modR hr'] using this

/-- An emitted clause: its first literal position, its slot, and its literals. -/
abbrev Entry := Nat × Nat × Clause

/-- The negative copy literals of a clause whose first literal sits at position `p`. -/
def copiesV (Pt R r : Nat) : Nat → Clause → Clause
  | _, [] => []
  | p, l :: ls => ⟨wVal Pt R l.var p r, false⟩ :: copiesV Pt R r (p + 1) ls

@[simp] theorem copiesV_length (Pt R r p : Nat) (lits : Clause) :
    (copiesV Pt R r p lits).length = lits.length := by
  induction lits generalizing p with
  | nil => rfl
  | cons l ls ih => simp [copiesV, ih]

def zpV (R c r j : Nat) : Literal := ⟨zVal R (c + j) r, true⟩
def znV (R c r j : Nat) : Literal := ⟨zVal R (c + j) r, false⟩

/-- The clauses replacing one entry. -/
def gadgetVal (Pt R : Nat) (e : Entry) : CNF :=
  gadget (zpV R e.1 e.2.1) (znV R e.1 e.2.1) (copiesV Pt R e.2.1 e.1 e.2.2)

/-- The successor of a position–slot pair in the cycle order. -/
def nextSlot (Pt R p r : Nat) : Nat × Nat :=
  if r + 2 ≤ R then (p, r + 1) else ((p + 1) % Pt, 0)

/-- The implication from the copy of `v` at `(p, r)` to the copy at the next pair. -/
def cycleClause (Pt R : Nat) (σ : Nat → Bool) (v p r : Nat) : Clause :=
  [⟨wVal Pt R v p r, σ p⟩,
    ⟨wVal Pt R v (nextSlot Pt R p r).1 (nextSlot Pt R p r).2, !σ (nextSlot Pt R p r).1⟩]

/-- All implication cycles, in the order of the emitting program. -/
def cyclesVal (N Pt R : Nat) (σ : Nat → Bool) : CNF :=
  (List.range N).reverse.flatMap (fun v => (List.range Pt).flatMap (fun p =>
    (List.range R).reverse.map (fun r => cycleClause Pt R σ v p r)))

theorem mem_cyclesVal {N Pt R : Nat} {σ : Nat → Bool} {c : Clause} :
    c ∈ cyclesVal N Pt R σ ↔ ∃ v < N, ∃ p < Pt, ∃ r < R, c = cycleClause Pt R σ v p r := by
  simp only [cyclesVal, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨v, hv, p, hp, r, hr, rfl⟩
    exact ⟨v, hv, p, hp, r, hr, rfl⟩
  · rintro ⟨v, hv, p, hp, r, hr, rfl⟩
    exact ⟨v, hv, p, hp, r, hr, rfl⟩

/-- `e` owns literal position `p` at slot `r`. -/
def owns (p r : Nat) (e : Entry) : Bool :=
  decide (e.1 ≤ p ∧ p < e.1 + e.2.2.length ∧ e.2.1 = r)

/-- The signs of the literals of a clause starting at position `p` are given by `σ`. -/
def SignsFrom (σ : Nat → Bool) : Nat → Clause → Prop
  | _, [] => True
  | p, l :: ls => l.positive = σ p ∧ SignsFrom σ (p + 1) ls

/-- Well-formed entry lists. -/
structure WF (Pt R N : Nat) (σ : Nat → Bool) (L : List Entry) : Prop where
  len : ∀ e ∈ L, 2 ≤ e.2.2.length
  pos : ∀ e ∈ L, e.1 + e.2.2.length ≤ Pt
  slot : ∀ e ∈ L, e.2.1 < R
  var : ∀ e ∈ L, ∀ l ∈ e.2.2, l.var < N
  sign : ∀ e ∈ L, SignsFrom σ e.1 e.2.2
  unique : ∀ p r, L.countP (owns p r) ≤ 1

/-- The transformed formula. -/
def output (Pt R N : Nat) (σ : Nat → Bool) (L : List Entry) : CNF :=
  L.flatMap (gadgetVal Pt R) ++ cyclesVal N Pt R σ

theorem find?_owner {L : List Entry} {p r : Nat} (hu : L.countP (owns p r) ≤ 1) {e : Entry}
    (he : e ∈ L) (ho : owns p r e = true) : L.find? (owns p r) = some e := by
  induction L with
  | nil => simp at he
  | cons x xs ih =>
    cases hx : owns p r x with
    | true =>
      rw [List.find?_cons_of_pos hx]
      rcases List.mem_cons.mp he with h | h
      · rw [h]
      · exfalso
        have h1 : 0 < xs.countP (owns p r) := List.countP_pos_iff.mpr ⟨e, h, ho⟩
        rw [List.countP_cons, hx] at hu
        simp only [↓reduceIte] at hu
        omega
    | false =>
      rw [List.find?_cons_of_neg (by simp [hx])]
      rcases List.mem_cons.mp he with h | h
      · subst h; rw [ho] at hx; cases hx
      · rw [List.countP_cons, hx] at hu
        exact ih (by simpa using hu) h

/-! ### Satisfying the output from a satisfying assignment -/

/-- The assignment of the output induced by an assignment of the input. -/
def liftAssign (Pt R : Nat) (σ : Nat → Bool) (L : List Entry) (a : Assignment) : Assignment :=
  fun u =>
    if u % 2 = 0 then
      (if σ (u / 2 / R % Pt) then !(a (u / 2 / R / Pt)) else a (u / 2 / R / Pt))
    else
      match L.find? (owns (u / 2 / R) (u / 2 % R)) with
      | none => false
      | some e => !((e.2.2.take (u / 2 / R - e.1 + 1)).any (evalLiteral a))

theorem liftAssign_w {Pt R : Nat} (σ : Nat → Bool) (L : List Entry) (a : Assignment)
    {v p r : Nat} (hp : p < Pt) (hr : r < R) :
    liftAssign Pt R σ L a (wVal Pt R v p r) = if σ p then !(a v) else a v := by
  have hPt : 0 < Pt := by omega
  have h1 : (v * Pt + p) % Pt = p := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
  have h2 : (v * Pt + p) / Pt = v := by
    rw [Nat.mul_comm, Nat.mul_add_div hPt, Nat.div_eq_of_lt hp, Nat.add_zero]
  simp only [liftAssign, wVal_mod_two, wVal_div_two, divR hr, h1, h2, ite_true]

theorem liftAssign_z {Pt R : Nat} (σ : Nat → Bool) (L : List Entry) (a : Assignment)
    {q r : Nat} (hr : r < R) :
    liftAssign Pt R σ L a (zVal R q r) =
      match L.find? (owns q r) with
      | none => false
      | some e => !((e.2.2.take (q - e.1 + 1)).any (evalLiteral a)) := by
  simp only [liftAssign, zVal_mod_two, zVal_div_two, divR hr, modR hr]
  rfl

/-- The values of the copy literals agree with the values of the original literals. -/
theorem copiesV_map_eval (Pt R r : Nat) (σ : Nat → Bool) (a' b : Assignment) :
    ∀ (lits : Clause) (p : Nat), SignsFrom σ p lits →
      (∀ l ∈ lits, ∀ q, p ≤ q → q < p + lits.length →
        evalLiteral a' ⟨wVal Pt R l.var q r, false⟩ = (if σ q then b l.var else !(b l.var))) →
      (copiesV Pt R r p lits).map (evalLiteral a') = lits.map (evalLiteral b) := by
  intro lits
  induction lits with
  | nil => intro p _ _; rfl
  | cons l ls ih =>
    intro p hs h
    simp only [SignsFrom] at hs
    simp only [copiesV, List.map_cons]
    congr 1
    · rw [h l (by simp) p (Nat.le_refl p) (by simp)]
      rcases l with ⟨v, s⟩
      have hs1 : s = σ p := hs.1
      subst hs1
      cases σ p <;> simp [evalLiteral]
    · apply ih (p + 1) hs.2
      intro l' hl' q hq1 hq2
      exact h l' (by simp [hl']) q (by omega) (by simp <;> omega)

theorem any_eq_of_map_eq {α β : Type} {f : α → Bool} {g : β → Bool} {xs : List α} {ys : List β}
    (h : xs.map f = ys.map g) : xs.any f = ys.any g := by
  have h1 : xs.any f = (xs.map f).any id := by simp [List.any_map]
  have h2 : ys.any g = (ys.map g).any id := by simp [List.any_map]
  rw [h1, h2, h]

theorem take_any_eq_of_map_eq {α β : Type} {f : α → Bool} {g : β → Bool} {xs : List α}
    {ys : List β} (h : xs.map f = ys.map g) (n : Nat) :
    (xs.take n).any f = (ys.take n).any g := by
  apply any_eq_of_map_eq
  rw [List.map_take, List.map_take, h]

theorem evalLiteral_flip (a : Assignment) (u : Nat) (s : Bool) :
    evalLiteral a ⟨u, s⟩ = !evalLiteral a ⟨u, !s⟩ := by
  cases s <;> simp [evalLiteral]

theorem nextSlot_lt {Pt R p r : Nat} (hp : p < Pt) (hR : 0 < R) :
    (nextSlot Pt R p r).1 < Pt ∧ (nextSlot Pt R p r).2 < R := by
  unfold nextSlot
  split
  · exact ⟨hp, by omega⟩
  · exact ⟨Nat.mod_lt _ (by omega), hR⟩

theorem evalLiteral_mk (a : Assignment) (u : Nat) (s : Bool) :
    evalLiteral a ⟨u, s⟩ = if s then a u else !(a u) := rfl

theorem evalClause_eq_any (a : Assignment) (c : Clause) :
    evalClause a c = c.any (evalLiteral a) := rfl

theorem exists_copies_cons (Pt R r c0 : Nat) {lits : Clause} (hlen : 2 ≤ lits.length) :
    ∃ m0 ms', copiesV Pt R r c0 lits = m0 :: ms' ∧ ms'.length + 1 = lits.length := by
  cases lits with
  | nil => simp at hlen
  | cons l ls => exact ⟨_, _, rfl, by simp⟩

theorem gadget_complete {Pt R N : Nat} {σ : Nat → Bool} {L : List Entry}
    (hWF : WF Pt R N σ L) (a : Assignment) {e : Entry} (he : e ∈ L)
    (hsat : evalClause a e.2.2 = true) :
    ∀ c ∈ gadgetVal Pt R e, evalClause (liftAssign Pt R σ L a) c = true := by
  obtain ⟨c0, r, lits⟩ := e
  have hlen := hWF.len _ he
  have hpos := hWF.pos _ he
  have hr := hWF.slot _ he
  have hsign := hWF.sign _ he
  simp only at hlen hpos hr hsign hsat
  have hmap : (copiesV Pt R r c0 lits).map (evalLiteral (liftAssign Pt R σ L a)) =
      lits.map (evalLiteral a) := by
    apply copiesV_map_eval Pt R r σ _ a lits c0 hsign
    intro l _ q hq1 hq2
    rw [evalLiteral_mk, liftAssign_w σ L a (by omega) hr]
    cases σ q <;> simp
  obtain ⟨m0, ms', hms, hlen'⟩ := exists_copies_cons Pt R r c0 hlen
  have hgad : gadgetVal Pt R (c0, r, lits) = chainFrom (zpV R c0 r) (znV R c0 r) m0 ms' 1 := by
    simp only [gadgetVal, hms, gadget]
  rw [hgad]
  rw [hms] at hmap
  intro c hc
  rw [evalClause_eq_any]
  refine chainFrom_complete (evalLiteral (liftAssign Pt R σ L a)) (zpV R c0 r) (znV R c0 r)
    m0 ms' 1 ?_ ?_ c hc
  · intro i hi
    have hown : owns (c0 + (1 + i)) r (c0, r, lits) = true := by
      simp [owns] <;> omega
    have hfind := find?_owner (hWF.unique _ _) he hown
    have hz : liftAssign Pt R σ L a (zVal R (c0 + (1 + i)) r) =
        !((lits.take (i + 2)).any (evalLiteral a)) := by
      rw [liftAssign_z σ L a hr, hfind]
      have e1 : c0 + (1 + i) - c0 + 1 = i + 2 := by omega
      simp only [e1]
    have hpre : (evalLiteral (liftAssign Pt R σ L a) m0 ||
        (ms'.take (i + 1)).any (evalLiteral (liftAssign Pt R σ L a))) =
        (lits.take (i + 2)).any (evalLiteral a) := by
      have := take_any_eq_of_map_eq hmap (i + 2)
      simpa [List.take_succ_cons] using this
    simp only [zpV, znV, evalLiteral_mk, ite_true, Bool.false_eq_true, ite_false]
    rw [hpre, hz]
    simp
  · have := any_eq_of_map_eq hmap
    simp only [List.any_cons] at this
    rw [this]
    exact hsat

theorem cycle_complete {Pt R : Nat} (σ : Nat → Bool) (L : List Entry) (hR : 0 < R)
    (a : Assignment) {v p r : Nat} (hp : p < Pt) (hr : r < R) :
    evalClause (liftAssign Pt R σ L a) (cycleClause Pt R σ v p r) = true := by
  obtain ⟨h1, h2⟩ := nextSlot_lt (Pt := Pt) (R := R) (p := p) (r := r) hp hR
  simp only [cycleClause, evalClause_cons, evalClause_nil, Bool.or_false, evalLiteral_mk]
  rw [liftAssign_w σ L a hp hr, liftAssign_w σ L a h1 h2]
  cases σ p <;> cases σ (nextSlot Pt R p r).1 <;> cases a v <;> rfl

theorem output_complete {Pt R N : Nat} {σ : Nat → Bool} {L : List Entry}
    (hWF : WF Pt R N σ L) (hR : 0 < R) (a : Assignment)
    (ha : ∀ e ∈ L, evalClause a e.2.2 = true) :
    ∀ c ∈ output Pt R N σ L, evalClause (liftAssign Pt R σ L a) c = true := by
  intro c hc
  simp only [output, List.mem_append, List.mem_flatMap] at hc
  rcases hc with ⟨e, he, hc⟩ | hc
  · exact gadget_complete hWF a he (ha e he) c hc
  · obtain ⟨v, _, p, hp, r, hr, rfl⟩ := mem_cyclesVal.mp hc
    exact cycle_complete σ L hR a hp hr

/-! ### Reading a satisfying assignment of the input from one of the output -/

/-- The assignment of the input read from the copies at position `0`, slot `0`. -/
def lowerAssign (Pt R : Nat) (σ : Nat → Bool) (a' : Assignment) : Assignment :=
  fun v => evalLiteral a' ⟨wVal Pt R v 0 0, !σ 0⟩

/-- A cycle of implications through all position–slot pairs forces equal values. -/
theorem cycle_const (Pt R : Nat) (hR : 0 < R) (T : Nat → Nat → Bool)
    (step : ∀ p < Pt, ∀ r < R, T p r = true →
      T (nextSlot Pt R p r).1 (nextSlot Pt R p r).2 = true) :
    ∀ p < Pt, ∀ r < R, T p r = T 0 0 := by
  have row : ∀ p < Pt, T p 0 = true → ∀ r < R, T p r = true := by
    intro p hp h0 r
    induction r with
    | zero => intro _; exact h0
    | succ r ih =>
      intro hr
      have hs := step p hp r (by omega) (ih (by omega))
      simpa [nextSlot, show r + 2 ≤ R by omega] using hs
  have fwd : T 0 0 = true → ∀ p < Pt, T p 0 = true := by
    intro h00 p
    induction p with
    | zero => intro _; exact h00
    | succ p ih =>
      intro hp
      have hlast := row p (by omega) (ih (by omega)) (R - 1) (by omega)
      have hs := step p (by omega) (R - 1) (by omega) hlast
      have hn : ¬ (R - 1 + 2 ≤ R) := by omega
      simpa [nextSlot, hn, Nat.mod_eq_of_lt hp] using hs
  have rowEnd : ∀ p < Pt, ∀ k r, r + k = R - 1 → T p r = true → T p (R - 1) = true := by
    intro p hp k
    induction k with
    | zero => intro r hr h; rw [← hr]; simpa using h
    | succ k ih =>
      intro r hr h
      have hs := step p hp r (by omega) h
      have hs' : T p (r + 1) = true := by simpa [nextSlot, show r + 2 ≤ R by omega] using hs
      exact ih (r + 1) (by omega) hs'
  have bwd : ∀ k p, p + k = Pt - 1 → p < Pt → T p (R - 1) = true →
      T (Pt - 1) (R - 1) = true := by
    intro k
    induction k with
    | zero => intro p hp _ h; rw [← hp]; simpa using h
    | succ k ih =>
      intro p hp hlt h
      have hs := step p hlt (R - 1) (by omega) h
      have hn : ¬ (R - 1 + 2 ≤ R) := by omega
      have hs' : T (p + 1) 0 = true := by
        simpa [nextSlot, hn, Nat.mod_eq_of_lt (show p + 1 < Pt by omega)] using hs
      exact ih (p + 1) (by omega) (by omega)
        (rowEnd (p + 1) (by omega) (R - 1) 0 (by omega) hs')
  intro p hp r hr
  cases h00 : T 0 0 with
  | true => exact row p hp (fwd h00 p hp) r hr
  | false =>
    cases hpr : T p r with
    | false => rfl
    | true =>
      exfalso
      have h1 := rowEnd p hp (R - 1 - r) r (by omega) hpr
      have h2 := bwd (Pt - 1 - p) p (by omega) hp h1
      have hs := step (Pt - 1) (by omega) (R - 1) (by omega) h2
      have hn : ¬ (R - 1 + 2 ≤ R) := by omega
      have hm : (Pt - 1 + 1) % Pt = 0 := by
        rw [show Pt - 1 + 1 = Pt by omega, Nat.mod_self]
      simp [nextSlot, hn, hm, h00] at hs

theorem output_sound {Pt R N : Nat} {σ : Nat → Bool} {L : List Entry}
    (hWF : WF Pt R N σ L) (hR : 0 < R) (a' : Assignment)
    (h : ∀ c ∈ output Pt R N σ L, evalClause a' c = true) :
    ∀ e ∈ L, evalClause (lowerAssign Pt R σ a') e.2.2 = true := by
  have hconst : ∀ v < N, ∀ p < Pt, ∀ r < R,
      evalLiteral a' ⟨wVal Pt R v p r, !σ p⟩ = lowerAssign Pt R σ a' v := by
    intro v hv
    apply cycle_const Pt R hR (fun p r => evalLiteral a' ⟨wVal Pt R v p r, !σ p⟩)
    intro p hp r hr hT
    have hc := h (cycleClause Pt R σ v p r)
      (by simp only [output, List.mem_append]; exact Or.inr (mem_cyclesVal.mpr ⟨v, hv, p, hp, r, hr, rfl⟩))
    simp only [cycleClause, evalClause_cons, evalClause_nil, Bool.or_false] at hc
    rw [evalLiteral_flip a' _ (σ p), hT] at hc
    simpa using hc
  intro e he
  obtain ⟨c0, r, lits⟩ := e
  have hlen := hWF.len _ he
  have hpos := hWF.pos _ he
  have hr := hWF.slot _ he
  have hsign := hWF.sign _ he
  have hvar := hWF.var _ he
  simp only at hlen hpos hr hsign hvar ⊢
  have hmap : (copiesV Pt R r c0 lits).map (evalLiteral a') =
      lits.map (evalLiteral (lowerAssign Pt R σ a')) := by
    apply copiesV_map_eval Pt R r σ a' _ lits c0 hsign
    intro l hl q hq1 hq2
    rw [← hconst l.var (hvar l hl) q (by omega) r hr]
    cases σ q <;> simp [evalLiteral_mk]
  obtain ⟨m0, ms', hms, hlen'⟩ := exists_copies_cons Pt R r c0 hlen
  have hgad : gadgetVal Pt R (c0, r, lits) = chainFrom (zpV R c0 r) (znV R c0 r) m0 ms' 1 := by
    simp only [gadgetVal, hms, gadget]
  have hall : ∀ c ∈ chainFrom (zpV R c0 r) (znV R c0 r) m0 ms' 1, c.any (evalLiteral a') = true := by
    intro c hc
    rw [← evalClause_eq_any]
    apply h c
    simp only [output, List.mem_append, List.mem_flatMap]
    exact Or.inl ⟨(c0, r, lits), he, by rw [hgad]; exact hc⟩
  have hs := chainFrom_sound (evalLiteral a') (zpV R c0 r) (znV R c0 r)
    (by intro i; simp [zpV, znV, evalLiteral_mk]) m0 ms' 1 hall
  rw [hms] at hmap
  have := any_eq_of_map_eq hmap
  simp only [List.any_cons] at this
  rw [evalClause_eq_any, ← this]
  exact hs

/-! ### Clause shapes -/

theorem mem_copiesV_var {Pt R r : Nat} :
    ∀ (lits : Clause) (p x : Nat), x ∈ (copiesV Pt R r p lits).map Literal.var →
      ∃ v q, p ≤ q ∧ q < p + lits.length ∧ x = wVal Pt R v q r := by
  intro lits
  induction lits with
  | nil => intro p x hx; simp [copiesV] at hx
  | cons l ls ih =>
    intro p x hx
    simp only [copiesV, List.map_cons, List.mem_cons] at hx
    rcases hx with hx | hx
    · exact ⟨l.var, p, Nat.le_refl p, by simp, hx⟩
    · obtain ⟨v, q, h1, h2, h3⟩ := ih (p + 1) x hx
      exact ⟨v, q, by omega, by simp <;> omega, h3⟩

theorem copiesV_vars_nodup {Pt R r : Nat} (hr : r < R) :
    ∀ (lits : Clause) (p : Nat), p + lits.length ≤ Pt →
      ((copiesV Pt R r p lits).map Literal.var).Nodup := by
  intro lits
  induction lits with
  | nil => intro p _; simp [copiesV]
  | cons l ls ih =>
    intro p hp
    simp only [List.length_cons] at hp
    simp only [copiesV, List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih (p + 1) (by omega)⟩
    intro hx
    obtain ⟨v, q, h1, h2, h3⟩ := mem_copiesV_var ls (p + 1) _ hx
    have := (wVal_inj (by omega) (by omega) hr hr h3).2.1
    omega

theorem gadget_shape {Pt R N : Nat} {σ : Nat → Bool} {L : List Entry}
    (hWF : WF Pt R N σ L) {e : Entry} (he : e ∈ L) :
    ∀ c ∈ gadgetVal Pt R e, (c.length = 2 ∨ c.length = 3) ∧ (c.map Literal.var).Nodup := by
  obtain ⟨c0, r, lits⟩ := e
  have hlen := hWF.len _ he
  have hpos := hWF.pos _ he
  have hr := hWF.slot _ he
  simp only at hlen hpos hr
  obtain ⟨m0, ms', hms, hlen'⟩ := exists_copies_cons Pt R r c0 hlen
  have hgad : gadgetVal Pt R (c0, r, lits) = chainFrom (zpV R c0 r) (znV R c0 r) m0 ms' 1 := by
    simp only [gadgetVal, hms, gadget]
  rw [hgad]
  intro c hc
  constructor
  · apply chainFrom_length _ _ m0 ms' 1 _ c hc
    intro h
    rw [h] at hlen'
    simp at hlen'
    omega
  · have hnd := copiesV_vars_nodup hr lits c0 hpos
    rw [hms] at hnd
    refine chainFrom_nodup Literal.var (zpV R c0 r) (znV R c0 r) (fun _ => rfl) ?_ m0 ms' 1 hnd
      ?_ c hc
    · intro i i' h
      have := (zVal_inj hr hr h).1
      omega
    · intro i _ hx
      rw [← hms] at hx
      obtain ⟨v, q, _, _, h3⟩ := mem_copiesV_var lits c0 _ hx
      exact wVal_ne_zVal Pt R v q r (c0 + i) r h3.symm

theorem cycle_shape {Pt R : Nat} (σ : Nat → Bool) (hR : 2 ≤ R) {v p r : Nat} (hp : p < Pt)
    (hr : r < R) :
    (cycleClause Pt R σ v p r).length = 2 ∧
      ((cycleClause Pt R σ v p r).map Literal.var).Nodup := by
  obtain ⟨h1, h2⟩ := nextSlot_lt (Pt := Pt) (R := R) (p := p) (r := r) hp (by omega)
  refine ⟨rfl, ?_⟩
  simp only [cycleClause, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, List.nodup_nil, and_true, not_false_eq_true]
  intro h
  have := wVal_inj hp h1 hr h2 h
  unfold nextSlot at this
  split at this
  · simp at this
  · simp at this
    omega

theorem output_shape {Pt R N : Nat} {σ : Nat → Bool} {L : List Entry}
    (hWF : WF Pt R N σ L) (hR : 2 ≤ R) :
    ∀ c ∈ output Pt R N σ L, (c.length = 2 ∨ c.length = 3) ∧ (c.map Literal.var).Nodup := by
  intro c hc
  simp only [output, List.mem_append, List.mem_flatMap] at hc
  rcases hc with ⟨e, he, hc⟩ | hc
  · exact gadget_shape hWF he c hc
  · obtain ⟨v, _, p, hp, r, hr, rfl⟩ := mem_cyclesVal.mp hc
    obtain ⟨h1, h2⟩ := cycle_shape σ hR (v := v) hp hr
    exact ⟨Or.inl h1, h2⟩

end Complexity.Restricted
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Restricted/Annotate.lean` (module `CobhamLean.Vendor.Complexity.Restricted.Annotate`). Core-only source: compatibility preamble. 1 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Restricted/Annotate.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Static measures and annotated emission of clause programs

For a first-order clause program (`StackTableauEmitter.ClauseProgram`) this file defines

* its literal positions (`width`, `signs`): every literal of every `clause` node of the
  program text gets a position, numbered in program order;
* its loop depth (`depth`);
* syntactic upper bounds, as numeric expressions in the input length, for all loop bounds
  (`loopSum`) and all emitted variable indices (`varSum`);
* the *annotated emission* `annot`, which lists every emitted clause together with the
  position of its first literal and a *slot* computed from the loop indices.

The main results say that the annotated emission is a well-formed entry list in the sense
of `Complexity.Restricted.WF`: different emitted clauses own different position–slot pairs.
-/

@[expose] public section

namespace Complexity.Restricted

open Complexity.SAT StackTableauEmitter

/-- The number of literal positions of a program. -/
def width : {n : Nat} → ClauseProgram n → Nat
  | _, .clause lits => lits.length
  | _, .seq a b => width a + width b
  | _, .forDown _ body => width body
  | _, .ifLe _ _ y no => width y + width no
  | _, .ifInput _ e z o => width e + width z + width o

/-- The signs of the literals at all positions of a program. -/
def signs : {n : Nat} → ClauseProgram n → List Bool
  | _, .clause lits => lits.map (·.positive)
  | _, .seq a b => signs a ++ signs b
  | _, .forDown _ body => signs body
  | _, .ifLe _ _ y no => signs y ++ signs no
  | _, .ifInput _ e z o => signs e ++ signs z ++ signs o

theorem signs_length : ∀ {n : Nat} (P : ClauseProgram n), (signs P).length = width P
  | _, .clause lits => by simp [signs, width]
  | _, .seq a b => by simp [signs, width, signs_length a, signs_length b]
  | _, .forDown _ body => by simp [signs, width, signs_length body]
  | _, .ifLe _ _ y no => by simp [signs, width, signs_length y, signs_length no]
  | _, .ifInput _ e z o => by
      simp [signs, width, signs_length e, signs_length z, signs_length o, Nat.add_assoc]

/-- The nesting depth of loops. -/
def depth : {n : Nat} → ClauseProgram n → Nat
  | _, .clause _ => 0
  | _, .seq a b => max (depth a) (depth b)
  | _, .forDown _ body => depth body + 1
  | _, .ifLe _ _ y no => max (depth y) (depth no)
  | _, .ifInput _ e z o => max (max (depth e) (depth z)) (depth o)

/-! ### Upper-bound expressions -/

/-- An expression in the input length bounding `e`, given bounds `ctx` for the variables. -/
def ub {n : Nat} (ctx : Fin n → NumExpr 1) : NumExpr n → NumExpr 1
  | .var i => ctx i
  | .const c => .const c
  | .add a b => .add (ub ctx a) (ub ctx b)
  | .mul a b => .mul (ub ctx a) (ub ctx b)
  | .sub a _ => ub ctx a
  | .pred a => ub ctx a

def extendCtx {n : Nat} (u : NumExpr 1) (ctx : Fin n → NumExpr 1) : Fin (n + 1) → NumExpr 1 :=
  Fin.cases u ctx

/-- The variables of `env` are bounded by the expressions `ctx`. -/
def CtxOK {n : Nat} (ctx : Fin n → NumExpr 1) (env : Env n) (env0 : Env 1) : Prop :=
  ∀ i, env i ≤ (ctx i).eval env0

theorem eval_le_ub {n : Nat} {ctx : Fin n → NumExpr 1} {env : Env n} {env0 : Env 1}
    (h : CtxOK ctx env env0) : ∀ e : NumExpr n, e.eval env ≤ (ub ctx e).eval env0
  | .var i => h i
  | .const c => Nat.le_refl c
  | .add a b => Nat.add_le_add (eval_le_ub h a) (eval_le_ub h b)
  | .mul a b => Nat.mul_le_mul (eval_le_ub h a) (eval_le_ub h b)
  | .sub a _ => Nat.le_trans (Nat.sub_le _ _) (eval_le_ub h a)
  | .pred a => Nat.le_trans (Nat.sub_le _ _) (eval_le_ub h a)

theorem CtxOK.extend {n : Nat} {ctx : Fin n → NumExpr 1} {env : Env n} {env0 : Env 1}
    (h : CtxOK ctx env env0) {u : NumExpr 1} {i : Nat} (hi : i ≤ u.eval env0) :
    CtxOK (extendCtx u ctx) (StackTableauEmitter.extend i env) env0 := by
  intro j
  refine Fin.cases ?_ ?_ j
  · exact hi
  · intro k
    exact h k

def sumExpr : List (NumExpr 1) → NumExpr 1
  | [] => .const 0
  | e :: es => .add e (sumExpr es)

theorem le_sumExpr (env0 : Env 1) : ∀ (es : List (NumExpr 1)), ∀ e ∈ es,
    e.eval env0 ≤ (sumExpr es).eval env0
  | [], e, he => by simp at he
  | x :: xs, e, he => by
    rcases List.mem_cons.mp he with h | h
    · subst h; simp only [sumExpr, NumExpr.eval]; omega
    · have := le_sumExpr env0 xs e h
      simp only [sumExpr, NumExpr.eval]; omega

/-- A bound for the sum of all loop bounds of a program. -/
def loopSum : {n : Nat} → (Fin n → NumExpr 1) → ClauseProgram n → NumExpr 1
  | _, _, .clause _ => .const 0
  | _, ctx, .seq a b => .add (loopSum ctx a) (loopSum ctx b)
  | _, ctx, .forDown bound body =>
      .add (ub ctx bound) (loopSum (extendCtx (ub ctx bound) ctx) body)
  | _, ctx, .ifLe _ _ y no => .add (loopSum ctx y) (loopSum ctx no)
  | _, ctx, .ifInput _ e z o => .add (.add (loopSum ctx e) (loopSum ctx z)) (loopSum ctx o)

/-- A bound for all variable indices emitted by a program. -/
def varSum : {n : Nat} → (Fin n → NumExpr 1) → ClauseProgram n → NumExpr 1
  | _, ctx, .clause lits => sumExpr (lits.map (fun l => ub ctx l.index))
  | _, ctx, .seq a b => .add (varSum ctx a) (varSum ctx b)
  | _, ctx, .forDown bound body => varSum (extendCtx (ub ctx bound) ctx) body
  | _, ctx, .ifLe _ _ y no => .add (varSum ctx y) (varSum ctx no)
  | _, ctx, .ifInput _ e z o => .add (.add (varSum ctx e) (varSum ctx z)) (varSum ctx o)

/-! ### Annotated emission -/

/-- The emitted clauses with the position of their first literal and their slot. The slot of
a clause at loop depth `d` with accumulated loop index `acc` is `acc * B ^ (D - d)`. -/
def annot (B D : Nat) (input : Word) :
    {n : Nat} → ClauseProgram n → Env n → Nat → Nat → Nat → List Entry
  | _, .clause lits, env, off, d, acc => [(off, acc * B ^ (D - d), lits.map (fun l => l.eval env))]
  | _, .seq a b, env, off, d, acc =>
      annot B D input a env off d acc ++ annot B D input b env (off + width a) d acc
  | _, .forDown bound body, env, off, d, acc =>
      (List.range (bound.eval env)).reverse.flatMap (fun i =>
        annot B D input body (StackTableauEmitter.extend i env) off (d + 1) (acc * B + i))
  | _, .ifLe l r y no, env, off, d, acc =>
      if l.eval env ≤ r.eval env then annot B D input y env off d acc
      else annot B D input no env (off + width y) d acc
  | _, .ifInput idx e z o, env, off, d, acc =>
      match input[idx.eval env]? with
      | none => annot B D input e env off d acc
      | some false => annot B D input z env (off + width e) d acc
      | some true => annot B D input o env (off + width e + width z) d acc

theorem annot_map (B D : Nat) (input : Word) :
    ∀ {n : Nat} (P : ClauseProgram n) (env : Env n) (off d acc : Nat),
      (annot B D input P env off d acc).map (fun e => e.2.2) = P.emit input env
  | _, .clause lits, env, off, d, acc => rfl
  | _, .seq a b, env, off, d, acc => by
      simp [annot, ClauseProgram.emit, annot_map B D input a, annot_map B D input b]
  | _, .forDown bound body, env, off, d, acc => by
      simp only [annot, ClauseProgram.emit, List.map_flatMap]
      congr 1
      funext i
      exact annot_map B D input body _ _ _ _
  | _, .ifLe l r y no, env, off, d, acc => by
      simp only [annot, ClauseProgram.emit]
      split
      · exact annot_map B D input y _ _ _ _
      · exact annot_map B D input no _ _ _ _
  | _, .ifInput idx e z o, env, off, d, acc => by
      simp only [annot, ClauseProgram.emit]
      cases input[idx.eval env]? with
      | none => exact annot_map B D input e _ _ _ _
      | some b =>
        cases b
        · exact annot_map B D input z _ _ _ _
        · exact annot_map B D input o _ _ _ _

/-- Positions of entries lie in the range of the subprogram. -/
theorem annot_pos (B D : Nat) (input : Word) :
    ∀ {n : Nat} (P : ClauseProgram n) (env : Env n) (off d acc : Nat),
      ∀ e ∈ annot B D input P env off d acc, off ≤ e.1 ∧ e.1 + e.2.2.length ≤ off + width P
  | _, .clause lits, env, off, d, acc => by
      intro e he
      simp [annot] at he
      subst he
      simp [width]
  | _, .seq a b, env, off, d, acc => by
      intro e he
      simp only [annot, List.mem_append] at he
      rcases he with he | he
      · have := annot_pos B D input a env off d acc e he
        simp only [width]; omega
      · have := annot_pos B D input b env (off + width a) d acc e he
        simp only [width]; omega
  | _, .forDown bound body, env, off, d, acc => by
      intro e he
      simp only [annot, List.mem_flatMap] at he
      obtain ⟨i, _, he⟩ := he
      exact annot_pos B D input body _ off (d + 1) _ e he
  | _, .ifLe l r y no, env, off, d, acc => by
      intro e he
      simp only [annot] at he
      split at he
      · have := annot_pos B D input y env off d acc e he
        simp only [width]; omega
      · have := annot_pos B D input no env (off + width y) d acc e he
        simp only [width]; omega
  | _, .ifInput idx e z o, env, off, d, acc => by
      intro x hx
      simp only [annot] at hx
      split at hx
      · have := annot_pos B D input e env off d acc x hx
        simp only [width]; omega
      · have := annot_pos B D input z env (off + width e) d acc x hx
        simp only [width]; omega
      · have := annot_pos B D input o env (off + width e + width z) d acc x hx
        simp only [width]; omega

theorem slot_step {B W acc i : Nat} (hi : i < B) :
    acc * (B * W) ≤ (acc * B + i) * W ∧ (acc * B + i + 1) * W ≤ (acc + 1) * (B * W) := by
  constructor
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right W (Nat.le_add_right _ _)
  · rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul_right W
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Slots of entries lie in the interval of the accumulated loop index. -/
theorem annot_slot (B D : Nat) (input : Word) (env0 : Env 1) :
    ∀ {n : Nat} (P : ClauseProgram n) (ctx : Fin n → NumExpr 1) (env : Env n) (off d acc : Nat),
      0 < B → CtxOK ctx env env0 → (loopSum ctx P).eval env0 ≤ B → d + depth P ≤ D →
      ∀ e ∈ annot B D input P env off d acc,
        acc * B ^ (D - d) ≤ e.2.1 ∧ e.2.1 < (acc + 1) * B ^ (D - d)
  | _, .clause lits, ctx, env, off, d, acc, hB0, _, hB, hD => by
      intro e he
      simp [annot] at he
      subst he
      simp only
      have : 0 < B ^ (D - d) := Nat.pow_pos hB0
      constructor
      · exact Nat.le_refl _
      · rw [Nat.add_mul, Nat.one_mul]
        omega
  | _, .seq a b, ctx, env, off, d, acc, hB0, hc, hB, hD => by
      intro e he
      simp only [loopSum, NumExpr.eval, depth] at hB hD
      simp only [annot, List.mem_append] at he
      rcases he with he | he
      · exact annot_slot B D input env0 a ctx env off d acc hB0 hc (by omega) (by omega) e he
      · exact annot_slot B D input env0 b ctx env _ d acc hB0 hc (by omega) (by omega) e he
  | _, .forDown bound body, ctx, env, off, d, acc, hB0, hc, hB, hD => by
      intro e he
      simp only [loopSum, NumExpr.eval, depth] at hB hD
      simp only [annot, List.mem_flatMap, List.mem_reverse, List.mem_range] at he
      obtain ⟨i, hi, he⟩ := he
      have hib := eval_le_ub hc bound
      have hiB : i < B := by omega
      have hc' := hc.extend (u := ub ctx bound) (i := i) (by omega)
      have := annot_slot B D input env0 body _ _ off (d + 1) (acc * B + i) hB0 hc' (by omega)
        (by omega) e he
      have hpow : B ^ (D - d) = B * B ^ (D - (d + 1)) := by
        rw [show D - d = D - (d + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hs := slot_step (W := B ^ (D - (d + 1))) (acc := acc) hiB
      omega
  | _, .ifLe l r y no, ctx, env, off, d, acc, hB0, hc, hB, hD => by
      intro e he
      simp only [loopSum, NumExpr.eval, depth] at hB hD
      simp only [annot] at he
      split at he
      · exact annot_slot B D input env0 y ctx env off d acc hB0 hc (by omega) (by omega) e he
      · exact annot_slot B D input env0 no ctx env _ d acc hB0 hc (by omega) (by omega) e he
  | _, .ifInput idx e z o, ctx, env, off, d, acc, hB0, hc, hB, hD => by
      intro x hx
      simp only [loopSum, NumExpr.eval, depth] at hB hD
      simp only [annot] at hx
      split at hx
      · exact annot_slot B D input env0 e ctx env off d acc hB0 hc (by omega) (by omega) x hx
      · exact annot_slot B D input env0 z ctx env _ d acc hB0 hc (by omega) (by omega) x hx
      · exact annot_slot B D input env0 o ctx env _ d acc hB0 hc (by omega) (by omega) x hx



/-- Variables of entries are bounded by `varSum`. -/
theorem annot_var (B D : Nat) (input : Word) (env0 : Env 1) :
    ∀ {n : Nat} (P : ClauseProgram n) (ctx : Fin n → NumExpr 1) (env : Env n) (off d acc : Nat),
      CtxOK ctx env env0 →
      ∀ e ∈ annot B D input P env off d acc, ∀ l ∈ e.2.2, l.var ≤ (varSum ctx P).eval env0
  | _, .clause lits, ctx, env, off, d, acc, hc => by
      intro e he l hl
      simp [annot] at he
      subst he
      simp only [List.mem_map] at hl
      obtain ⟨x, hx, rfl⟩ := hl
      simp only [varSum, LiteralExpr.eval]
      exact Nat.le_trans (eval_le_ub hc x.index)
        (le_sumExpr env0 _ _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
  | _, .seq a b, ctx, env, off, d, acc, hc => by
      intro e he l hl
      simp only [varSum, NumExpr.eval]
      simp only [annot, List.mem_append] at he
      rcases he with he | he
      · have := annot_var B D input env0 a ctx env off d acc hc e he l hl; omega
      · have := annot_var B D input env0 b ctx env _ d acc hc e he l hl; omega
  | _, .forDown bound body, ctx, env, off, d, acc, hc => by
      intro e he l hl
      simp only [varSum]
      simp only [annot, List.mem_flatMap, List.mem_reverse, List.mem_range] at he
      obtain ⟨i, hi, he⟩ := he
      have hib := eval_le_ub hc bound
      exact annot_var B D input env0 body _ _ off (d + 1) _ (hc.extend (by omega)) e he l hl
  | _, .ifLe lft rgt y no, ctx, env, off, d, acc, hc => by
      intro e he l hl
      simp only [varSum, NumExpr.eval]
      simp only [annot] at he
      split at he
      · have := annot_var B D input env0 y ctx env off d acc hc e he l hl; omega
      · have := annot_var B D input env0 no ctx env _ d acc hc e he l hl; omega
  | _, .ifInput idx e z o, ctx, env, off, d, acc, hc => by
      intro x hx l hl
      simp only [varSum, NumExpr.eval]
      simp only [annot] at hx
      split at hx
      · have := annot_var B D input env0 e ctx env off d acc hc x hx l hl; omega
      · have := annot_var B D input env0 z ctx env _ d acc hc x hx l hl; omega
      · have := annot_var B D input env0 o ctx env _ d acc hc x hx l hl; omega

theorem getD_append_left {l₁ l₂ : List Bool} {i : Nat} (h : i < l₁.length) :
    (l₁ ++ l₂).getD i false = l₁.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right {l₁ l₂ : List Bool} (i : Nat) :
    (l₁ ++ l₂).getD (l₁.length + i) false = l₂.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem signsFrom_map {n : Nat} (σ : Nat → Bool) (env : Env n) :
    ∀ (lits : List (LiteralExpr n)) (p : Nat),
      (∀ i, i < lits.length → σ (p + i) = (lits.map (·.positive)).getD i false) →
      SignsFrom σ p (lits.map (fun l => l.eval env))
  | [], _, _ => trivial
  | l :: ls, p, h => by
      refine ⟨?_, ?_⟩
      · have := h 0 (by simp)
        simpa [LiteralExpr.eval] using this.symm
      · apply signsFrom_map σ env ls (p + 1)
        intro i hi
        have := h (i + 1) (by simp <;> omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- Signs of entries agree with the static signs of the program. -/
theorem annot_sign (B D : Nat) (input : Word) (σ : Nat → Bool) :
    ∀ {n : Nat} (P : ClauseProgram n) (env : Env n) (off d acc : Nat),
      (∀ i, i < width P → σ (off + i) = (signs P).getD i false) →
      ∀ e ∈ annot B D input P env off d acc, SignsFrom σ e.1 e.2.2
  | _, .clause lits, env, off, d, acc, hσ => by
      intro e he
      simp [annot] at he
      subst he
      exact signsFrom_map σ env lits off hσ
  | _, .seq a b, env, off, d, acc, hσ => by
      intro e he
      simp only [annot, List.mem_append] at he
      rcases he with he | he
      · apply annot_sign B D input σ a env off d acc _ e he
        intro i hi
        rw [hσ i (by simp only [width]; omega), signs,
          getD_append_left (by rw [signs_length]; exact hi)]
      · apply annot_sign B D input σ b env _ d acc _ e he
        intro i hi
        have := hσ (width a + i) (by simp only [width]; omega)
        rw [Nat.add_assoc, this, signs, ← signs_length a, getD_append_right]
  | _, .forDown bound body, env, off, d, acc, hσ => by
      intro e he
      simp only [annot, List.mem_flatMap] at he
      obtain ⟨i, _, he⟩ := he
      exact annot_sign B D input σ body _ off (d + 1) _ hσ e he
  | _, .ifLe lft rgt y no, env, off, d, acc, hσ => by
      intro e he
      simp only [annot] at he
      split at he
      · apply annot_sign B D input σ y env off d acc _ e he
        intro i hi
        rw [hσ i (by simp only [width]; omega), signs,
          getD_append_left (by rw [signs_length]; exact hi)]
      · apply annot_sign B D input σ no env _ d acc _ e he
        intro i hi
        have := hσ (width y + i) (by simp only [width]; omega)
        rw [Nat.add_assoc, this, signs, ← signs_length y, getD_append_right]
  | _, .ifInput idx e z o, env, off, d, acc, hσ => by
      intro x hx
      simp only [annot] at hx
      split at hx
      · apply annot_sign B D input σ e env off d acc _ x hx
        intro i hi
        rw [hσ i (by simp only [width]; omega), signs, List.append_assoc,
          getD_append_left (by rw [signs_length]; exact hi)]
      · apply annot_sign B D input σ z env _ d acc _ x hx
        intro i hi
        have := hσ (width e + i) (by simp only [width]; omega)
        rw [Nat.add_assoc, this, signs, List.append_assoc, ← signs_length e, getD_append_right,
          getD_append_left (by rw [signs_length]; exact hi)]
      · apply annot_sign B D input σ o env _ d acc _ x hx
        intro i hi
        have := hσ (width e + width z + i) (by simp only [width]; omega)
        rw [show off + width e + width z + i = off + (width e + width z + i) by omega, this, signs,
          List.append_assoc, ← signs_length e, Nat.add_assoc, getD_append_right, ← signs_length z,
          getD_append_right]

theorem sum_zero_of_forall {l : List Nat} (f : Nat → Nat) (h : ∀ i ∈ l, f i = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (by simp), ih (fun i hi => h i (by simp [hi]))]

theorem sum_map_le_one {l : List Nat} (hl : l.Nodup) (f : Nat → Nat) (h1 : ∀ i ∈ l, f i ≤ 1)
    (h2 : ∀ i ∈ l, ∀ j ∈ l, 0 < f i → 0 < f j → i = j) : (l.map f).sum ≤ 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := List.nodup_cons.mp hl
    by_cases hfx : f x = 0
    · rw [hfx, Nat.zero_add]
      exact ih hx.2 (fun i hi => h1 i (by simp [hi]))
        (fun i hi j hj => h2 i (by simp [hi]) j (by simp [hj]))
    · have hzero : (xs.map f).sum = 0 := by
        apply sum_zero_of_forall
        intro i hi
        by_cases hfi : f i = 0
        · exact hfi
        · exfalso
          have := h2 x (by simp) i (by simp [hi]) (by omega) (by omega)
          subst this
          exact hx.1 hi
      rw [hzero]
      have := h1 x (by simp)
      omega

theorem nodup_reverse_of {l : List Nat} (h : l.Nodup) : l.reverse.Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_reverse]
  exact h.imp (fun hab => Ne.symm hab)

theorem interval_unique {x y W r : Nat} (hx : x * W ≤ r ∧ r < (x + 1) * W)
    (hy : y * W ≤ r ∧ r < (y + 1) * W) : x = y := by
  rcases Nat.lt_trichotomy x y with h | h | h
  · have := Nat.mul_le_mul_right W (show x + 1 ≤ y by omega)
    omega
  · exact h
  · have := Nat.mul_le_mul_right W (show y + 1 ≤ x by omega)
    omega

theorem owns_spec {p r : Nat} {e : Entry} (h : owns p r e = true) :
    e.1 ≤ p ∧ p < e.1 + e.2.2.length ∧ e.2.1 = r := by
  simpa [owns] using h

/-- Different entries own different position–slot pairs. -/
theorem annot_unique (B D : Nat) (input : Word) (env0 : Env 1) (p r : Nat) :
    ∀ {n : Nat} (P : ClauseProgram n) (ctx : Fin n → NumExpr 1) (env : Env n) (off d acc : Nat),
      0 < B → CtxOK ctx env env0 → (loopSum ctx P).eval env0 ≤ B → d + depth P ≤ D →
      (annot B D input P env off d acc).countP (owns p r) ≤ 1
  | _, .clause lits, ctx, env, off, d, acc, _, _, _, _ => by
      simp only [annot]
      exact Nat.le_trans List.countP_le_length (by simp)
  | _, .seq a b, ctx, env, off, d, acc, hB0, hc, hB, hD => by
      simp only [loopSum, NumExpr.eval, depth] at hB hD
      simp only [annot, List.countP_append]
      have ha := annot_unique B D input env0 p r a ctx env off d acc hB0 hc (by omega) (by omega)
      have hb := annot_unique B D input env0 p r b ctx env (off + width a) d acc hB0 hc
        (by omega) (by omega)
      by_cases hca : (annot B D input a env off d acc).countP (owns p r) = 0
      · omega
      · by_cases hcb : (annot B D input b env (off + width a) d acc).countP (owns p r) = 0
        · omega
        · exfalso
          obtain ⟨e, he, hoe⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero hca)
          obtain ⟨e', he', hoe'⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero hcb)
          have h1 := annot_pos B D input a env off d acc e he
          have h2 := annot_pos B D input b env (off + width a) d acc e' he'
          have h3 := owns_spec hoe
          have h4 := owns_spec hoe'
          omega
  | _, .forDown bound body, ctx, env, off, d, acc, hB0, hc, hB, hD => by
      simp only [loopSum, NumExpr.eval, depth] at hB hD
      have hib := eval_le_ub hc bound
      simp only [annot, List.countP_flatMap]
      apply sum_map_le_one (nodup_reverse_of List.nodup_range)
      · intro i hi
        simp only [List.mem_reverse, List.mem_range] at hi
        exact annot_unique B D input env0 p r body _ _ off (d + 1) _ hB0
          (hc.extend (u := ub ctx bound) (by omega)) (by omega) (by omega)
      · intro i hi j hj hfi hfj
        simp only [List.mem_reverse, List.mem_range] at hi hj
        simp only [Function.comp] at hfi hfj
        obtain ⟨e, he, hoe⟩ := List.countP_pos_iff.mp hfi
        obtain ⟨e', he', hoe'⟩ := List.countP_pos_iff.mp hfj
        have hsi := annot_slot B D input env0 body _ _ off (d + 1) (acc * B + i) hB0
          (hc.extend (u := ub ctx bound) (by omega)) (by omega) (by omega) e he
        have hsj := annot_slot B D input env0 body _ _ off (d + 1) (acc * B + j) hB0
          (hc.extend (u := ub ctx bound) (by omega)) (by omega) (by omega) e' he'
        have h3 := owns_spec hoe
        have h4 := owns_spec hoe'
        rw [h3.2.2] at hsi
        rw [h4.2.2] at hsj
        have := interval_unique hsi hsj
        omega
  | _, .ifLe lft rgt y no, ctx, env, off, d, acc, hB0, hc, hB, hD => by
      simp only [loopSum, NumExpr.eval, depth] at hB hD
      simp only [annot]
      split
      · exact annot_unique B D input env0 p r y ctx env off d acc hB0 hc (by omega) (by omega)
      · exact annot_unique B D input env0 p r no ctx env _ d acc hB0 hc (by omega) (by omega)
  | _, .ifInput idx e z o, ctx, env, off, d, acc, hB0, hc, hB, hD => by
      simp only [loopSum, NumExpr.eval, depth] at hB hD
      simp only [annot]
      split
      · exact annot_unique B D input env0 p r e ctx env off d acc hB0 hc (by omega) (by omega)
      · exact annot_unique B D input env0 p r z ctx env _ d acc hB0 hc (by omega) (by omega)
      · exact annot_unique B D input env0 p r o ctx env _ d acc hB0 hc (by omega) (by omega)

/-! ### The annotated emission of a whole program -/

def ctx0 : Fin 1 → NumExpr 1 := fun _ => .var 0

/-- Loop indices are below `loopBound P input`. -/
def loopBound (P : ClauseProgram 1) (input : Word) : Nat :=
  (loopSum ctx0 P).eval (CookLevinEmitter.inputEnv input) + 2

def slotCount (P : ClauseProgram 1) (input : Word) : Nat :=
  loopBound P input ^ (depth P + 1)

def varCount (P : ClauseProgram 1) (input : Word) : Nat :=
  (varSum ctx0 P).eval (CookLevinEmitter.inputEnv input) + 1

def signAt (P : ClauseProgram 1) (p : Nat) : Bool := (signs P).getD p false

def entries (P : ClauseProgram 1) (input : Word) : List Entry :=
  annot (loopBound P input) (depth P + 1) input P (CookLevinEmitter.inputEnv input) 0 0 0

theorem entries_map (P : ClauseProgram 1) (input : Word) :
    (entries P input).map (fun e => e.2.2) = P.emit input (CookLevinEmitter.inputEnv input) :=
  annot_map _ _ _ _ _ _ _ _

theorem ctx0_ok (input : Word) :
    CtxOK ctx0 (CookLevinEmitter.inputEnv input) (CookLevinEmitter.inputEnv input) := by
  intro i
  simp [ctx0, NumExpr.eval, CookLevinEmitter.inputEnv]

theorem two_le_slotCount (P : ClauseProgram 1) (input : Word) : 2 ≤ slotCount P input := by
  unfold slotCount loopBound
  rw [Nat.pow_succ]
  have h1 : 1 ≤ ((loopSum ctx0 P).eval (CookLevinEmitter.inputEnv input) + 2) ^ depth P :=
    Nat.pow_pos (by omega)
  have := Nat.mul_le_mul h1
    (show 2 ≤ (loopSum ctx0 P).eval (CookLevinEmitter.inputEnv input) + 2 by omega)
  omega

theorem entries_WF (P : ClauseProgram 1) (input : Word)
    (hlen : ∀ c ∈ P.emit input (CookLevinEmitter.inputEnv input), 2 ≤ c.length) :
    WF (width P) (slotCount P input) (varCount P input) (signAt P) (entries P input) where
  len := by
    intro e he
    apply hlen
    rw [← entries_map]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  pos := by
    intro e he
    have := annot_pos _ _ input P _ 0 0 0 e he
    omega
  slot := by
    intro e he
    have := annot_slot (loopBound P input) (depth P + 1) input (CookLevinEmitter.inputEnv input)
      P ctx0 _ 0 0 0 (by unfold loopBound; omega) (ctx0_ok input)
      (by unfold loopBound; omega) (by omega) e he
    simpa [slotCount] using this.2
  var := by
    intro e he l hl
    have := annot_var _ _ input (CookLevinEmitter.inputEnv input) P ctx0 _ 0 0 0 (ctx0_ok input)
      e he l hl
    unfold varCount
    omega
  sign := by
    intro e he
    exact annot_sign _ _ input (signAt P) P _ 0 0 0 (by intro i _; simp [signAt]) e he
  unique := by
    intro p r
    exact annot_unique (loopBound P input) (depth P + 1) input (CookLevinEmitter.inputEnv input)
      p r P ctx0 _ 0 0 0 (by unfold loopBound; omega) (ctx0_ok input)
      (by unfold loopBound; omega) (by omega)

end Complexity.Restricted
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Restricted/Transform.lean` (module `CobhamLean.Vendor.Complexity.Restricted.Transform`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Restricted/Transform.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Transformations of clause programs

Syntactic transformations of first-order clause programs (`ClauseProgram`), with the exact
formulas they emit:

* `mapClauses` replaces every `clause` node by a fixed clause program;
* `unitG` and `pad2G` are local rewritings (no fresh variables): the empty clause becomes eight
  unsatisfiable three-literal clauses over the variables `0, 1, 2`, a unit clause `a` becomes
  the four clauses `a ∨ ±y ∨ ±z`, and a two-literal clause `a ∨ b` becomes
  `a ∨ b ∨ y`, `a ∨ b ∨ ¬y`, with `y`, `z` distinct from the variables of the clause;
* `occFull` replaces every literal occurrence by a copy variable, splits long clauses by
  implication chains and adds the implication cycles of `Complexity.Restricted.output`.
-/

@[expose] public section

namespace Complexity.Restricted

open Complexity.SAT StackTableauEmitter

/-! ### Clause lists as programs -/

def clausesProg {n : Nat} : List (List (LiteralExpr n)) → ClauseProgram n
  | [] => .skip
  | c :: cs => .seq (.clause c) (clausesProg cs)

theorem emit_clausesProg {n : Nat} (input : Word) (env : Env n) :
    ∀ cs : List (List (LiteralExpr n)),
      (clausesProg cs).emit input env = cs.map (fun c => c.map (fun l => l.eval env))
  | [] => rfl
  | c :: cs => by simp [clausesProg, emit_clausesProg input env cs]

/-! ### Replacing clause nodes -/

def mapClauses (g : (n : Nat) → List (LiteralExpr n) → ClauseProgram n) :
    {n : Nat} → ClauseProgram n → ClauseProgram n
  | n, .clause lits => g n lits
  | _, .seq a b => .seq (mapClauses g a) (mapClauses g b)
  | _, .forDown bound body => .forDown bound (mapClauses g body)
  | _, .ifLe l r y no => .ifLe l r (mapClauses g y) (mapClauses g no)
  | _, .ifInput idx e z o => .ifInput idx (mapClauses g e) (mapClauses g z) (mapClauses g o)

theorem emit_mapClauses (g : (n : Nat) → List (LiteralExpr n) → ClauseProgram n)
    (h : Clause → CNF)
    (hg : ∀ (n : Nat) (lits : List (LiteralExpr n)) (input : Word) (env : Env n),
      (g n lits).emit input env = h (lits.map (fun l => l.eval env))) (input : Word) :
    ∀ {n : Nat} (P : ClauseProgram n) (env : Env n),
      (mapClauses g P).emit input env = (P.emit input env).flatMap h
  | _, .clause lits, env => by simp [mapClauses, hg]
  | _, .seq a b, env => by
      simp [mapClauses, emit_mapClauses g h hg input a, emit_mapClauses g h hg input b]
  | _, .forDown bound body, env => by
      simp only [mapClauses, ClauseProgram.emit, List.flatMap_assoc]
      congr 1
      funext i
      exact emit_mapClauses g h hg input body _
  | _, .ifLe l r y no, env => by
      simp only [mapClauses, ClauseProgram.emit]
      split
      · exact emit_mapClauses g h hg input y env
      · exact emit_mapClauses g h hg input no env
  | _, .ifInput idx e z o, env => by
      simp only [mapClauses, ClauseProgram.emit]
      cases input[idx.eval env]? with
      | none => exact emit_mapClauses g h hg input e env
      | some b =>
        cases b
        · exact emit_mapClauses g h hg input z env
        · exact emit_mapClauses g h hg input o env

theorem evalCNF_flatMap_of_equiv (a : Assignment) (h : Clause → CNF)
    (hh : ∀ c, evalCNF a (h c) = evalClause a c) :
    ∀ F : CNF, evalCNF a (F.flatMap h) = evalCNF a F
  | [] => rfl
  | c :: F => by
      simp only [List.flatMap_cons, evalCNF_append, evalCNF_cons, hh,
        evalCNF_flatMap_of_equiv a h hh F]

theorem satisfiable_flatMap_iff (h : Clause → CNF)
    (hh : ∀ a c, evalCNF a (h c) = evalClause a c) (F : CNF) :
    Satisfiable (F.flatMap h) ↔ Satisfiable F := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by rwa [evalCNF_flatMap_of_equiv a h (hh a)] at ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by rwa [evalCNF_flatMap_of_equiv a h (hh a)]⟩

/-! ### Removing empty and unit clauses -/

def signPatterns : List (Bool × Bool × Bool) :=
  [true, false].flatMap (fun s0 => [true, false].flatMap (fun s1 =>
    [true, false].map (fun s2 => (s0, s1, s2))))

/-- The eight clauses over the variables `0, 1, 2` with all sign patterns. -/
def uVal : CNF :=
  signPatterns.map (fun s => [⟨0, s.1⟩, ⟨1, s.2.1⟩, ⟨2, s.2.2⟩])

def uExprs {n : Nat} : List (List (LiteralExpr n)) :=
  signPatterns.map (fun s => [⟨.const 0, s.1⟩, ⟨.const 1, s.2.1⟩, ⟨.const 2, s.2.2⟩])

def unitVal : Clause → CNF
  | [] => uVal
  | [l] => [[l, ⟨l.var + 1, true⟩, ⟨l.var + 2, true⟩], [l, ⟨l.var + 1, true⟩, ⟨l.var + 2, false⟩],
      [l, ⟨l.var + 1, false⟩, ⟨l.var + 2, true⟩], [l, ⟨l.var + 1, false⟩, ⟨l.var + 2, false⟩]]
  | c => [c]

def unitG (n : Nat) : List (LiteralExpr n) → ClauseProgram n
  | [] => clausesProg uExprs
  | [l] => clausesProg
      [[l, ⟨.add l.index (.const 1), true⟩, ⟨.add l.index (.const 2), true⟩],
        [l, ⟨.add l.index (.const 1), true⟩, ⟨.add l.index (.const 2), false⟩],
        [l, ⟨.add l.index (.const 1), false⟩, ⟨.add l.index (.const 2), true⟩],
        [l, ⟨.add l.index (.const 1), false⟩, ⟨.add l.index (.const 2), false⟩]]
  | l :: m :: rest => .clause (l :: m :: rest)

theorem unitG_emit (n : Nat) (lits : List (LiteralExpr n)) (input : Word) (env : Env n) :
    (unitG n lits).emit input env = unitVal (lits.map (fun l => l.eval env)) := by
  match lits with
  | [] => simp [unitG, emit_clausesProg, uExprs, uVal, unitVal, signPatterns, LiteralExpr.eval,
      NumExpr.eval]
  | [l] => simp [unitG, emit_clausesProg, unitVal, LiteralExpr.eval, NumExpr.eval]
  | l :: m :: rest => simp [unitG, unitVal]

theorem unitVal_eval (a : Assignment) (c : Clause) : evalCNF a (unitVal c) = evalClause a c := by
  match c with
  | [] =>
    simp only [unitVal, uVal, signPatterns, evalClause_nil]
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
      simp [evalCNF, evalClause, evalLiteral, h0, h1, h2]
  | [l] =>
    simp only [unitVal]
    cases hl : evalLiteral a l <;> cases h1 : a (l.var + 1) <;> cases h2 : a (l.var + 2) <;>
      simp [evalCNF, evalClause, evalLiteral, h1, h2]
  | l :: m :: rest => simp [unitVal, evalCNF]

theorem unitVal_length (c : Clause) : ∀ c' ∈ unitVal c, 2 ≤ c'.length := by
  match c with
  | [] => simp [unitVal, uVal, signPatterns]
  | [l] => simp [unitVal]
  | l :: m :: rest => simp [unitVal]

/-! ### Padding two-literal clauses -/

def pad2Val : Clause → CNF
  | [a, b] => [[a, b, ⟨a.var + b.var + 1, true⟩], [a, b, ⟨a.var + b.var + 1, false⟩]]
  | c => [c]

def pad2G (n : Nat) : List (LiteralExpr n) → ClauseProgram n
  | [a, b] => .seq (.clause [a, b, ⟨.add (.add a.index b.index) (.const 1), true⟩])
      (.clause [a, b, ⟨.add (.add a.index b.index) (.const 1), false⟩])
  | [] => .clause []
  | [a] => .clause [a]
  | a :: b :: c :: rest => .clause (a :: b :: c :: rest)

theorem pad2G_emit (n : Nat) (lits : List (LiteralExpr n)) (input : Word) (env : Env n) :
    (pad2G n lits).emit input env = pad2Val (lits.map (fun l => l.eval env)) := by
  match lits with
  | [a, b] => simp [pad2G, pad2Val, LiteralExpr.eval, NumExpr.eval]
  | [] => rfl
  | [a] => rfl
  | a :: b :: c :: rest => simp [pad2G, pad2Val]

theorem pad2Val_eval (a : Assignment) (c : Clause) : evalCNF a (pad2Val c) = evalClause a c := by
  match c with
  | [x, y] =>
    simp only [pad2Val]
    cases h : a (x.var + y.var + 1) <;> simp [evalCNF, evalClause, h]
  | [] => simp [pad2Val, evalCNF]
  | [x] => simp [pad2Val, evalCNF]
  | x :: y :: z :: rest => simp [pad2Val, evalCNF]

theorem pad2Val_shape (c : Clause)
    (hc : (c.length = 2 ∨ c.length = 3) ∧ (c.map Literal.var).Nodup) :
    ∀ c' ∈ pad2Val c, c'.length = 3 ∧ (c'.map Literal.var).Nodup := by
  match c, hc with
  | [x, y], ⟨_, hnd⟩ =>
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, List.nodup_nil, and_true] at hnd
    intro c' hc'
    simp only [pad2Val, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl <;>
      simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    all_goals
      have := hnd.1
      refine ⟨trivial, ?_, ?_, fun h => h⟩ <;> omega
  | [], ⟨h, _⟩ => simp at h
  | [x], ⟨h, _⟩ => simp at h
  | [x, y, z], ⟨_, hnd⟩ =>
    intro c' hc'
    simp only [pad2Val, List.mem_cons, List.not_mem_nil, or_false] at hc'
    subst hc'
    exact ⟨rfl, hnd⟩
  | x :: y :: z :: w :: rest, ⟨h, _⟩ => simp at h

/-! ### Copies, chains and cycles as a program -/

def wExpr {n : Nat} (Pt : Nat) (R v : NumExpr n) (p : Nat) (r : NumExpr n) : NumExpr n :=
  .mul (.const 2) (.add (.mul (.add (.mul v (.const Pt)) (.const p)) R) r)

def zExpr {n : Nat} (R : NumExpr n) (q : Nat) (r : NumExpr n) : NumExpr n :=
  .add (.mul (.const 2) (.add (.mul (.const q) R) r)) (.const 1)

@[simp] theorem eval_wExpr {n : Nat} (Pt : Nat) (R v : NumExpr n) (p : Nat) (r : NumExpr n)
    (env : Env n) :
    (wExpr Pt R v p r).eval env = wVal Pt (R.eval env) (v.eval env) p (r.eval env) := rfl

@[simp] theorem eval_zExpr {n : Nat} (R : NumExpr n) (q : Nat) (r : NumExpr n) (env : Env n) :
    (zExpr R q r).eval env = zVal (R.eval env) q (r.eval env) := rfl

def copiesE {n : Nat} (Pt : Nat) (R r : NumExpr n) : Nat → List (LiteralExpr n) →
    List (LiteralExpr n)
  | _, [] => []
  | p, l :: ls => ⟨wExpr Pt R l.index p r, false⟩ :: copiesE Pt R r (p + 1) ls

theorem copiesE_eval {n : Nat} (Pt : Nat) (R r : NumExpr n) (env : Env n) :
    ∀ (p : Nat) (lits : List (LiteralExpr n)),
      (copiesE Pt R r p lits).map (fun l => l.eval env) =
        copiesV Pt (R.eval env) (r.eval env) p (lits.map (fun l => l.eval env))
  | _, [] => rfl
  | p, l :: ls => by
      simp only [copiesE, List.map_cons, copiesV, copiesE_eval Pt R r env (p + 1) ls]
      rfl

/-- The slot expression of a clause node at loop depth `d`. -/
def slotE {n : Nat} (D : Nat) (B acc : NumExpr n) (d : Nat) : NumExpr n :=
  .mul acc (CookLevinEmitter.powerExpr B (D - d))

/-- Replace every clause node by its chain of copy literals. -/
def occ (Pt D : Nat) : {n : Nat} → NumExpr n → NumExpr n → NumExpr n → ClauseProgram n →
    Nat → Nat → ClauseProgram n
  | _, B, R, acc, .clause lits, off, d =>
      clausesProg (gadget (fun j => ⟨zExpr R (off + j) (slotE D B acc d), true⟩)
        (fun j => ⟨zExpr R (off + j) (slotE D B acc d), false⟩)
        (copiesE Pt R (slotE D B acc d) off lits))
  | _, B, R, acc, .seq a b, off, d =>
      .seq (occ Pt D B R acc a off d) (occ Pt D B R acc b (off + width a) d)
  | _, B, R, acc, .forDown bound body, off, d =>
      .forDown bound (occ Pt D B.lift R.lift (.add (.mul acc.lift B.lift) (.var 0)) body off (d + 1))
  | _, B, R, acc, .ifLe l r y no, off, d =>
      .ifLe l r (occ Pt D B R acc y off d) (occ Pt D B R acc no (off + width y) d)
  | _, B, R, acc, .ifInput idx e z o, off, d =>
      .ifInput idx (occ Pt D B R acc e off d) (occ Pt D B R acc z (off + width e) d)
        (occ Pt D B R acc o (off + width e + width z) d)

theorem occ_emit (Pt D : Nat) (input : Word) :
    ∀ {n : Nat} (P : ClauseProgram n) (B R acc : NumExpr n) (env : Env n) (off d : Nat),
      (occ Pt D B R acc P off d).emit input env =
        (annot (B.eval env) D input P env off d (acc.eval env)).flatMap
          (gadgetVal Pt (R.eval env))
  | _, .clause lits, B, R, acc, env, off, d => by
      simp only [occ, emit_clausesProg, annot, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, gadgetVal]
      rw [← gadget_map (fun l : LiteralExpr _ => l.eval env), copiesE_eval]
      congr 1
      · funext j
        simp [LiteralExpr.eval, zpV, slotE, NumExpr.eval]
      · funext j
        simp [LiteralExpr.eval, znV, slotE, NumExpr.eval]
      · simp [slotE, NumExpr.eval]
  | _, .seq a b, B, R, acc, env, off, d => by
      simp [occ, annot, occ_emit Pt D input a, occ_emit Pt D input b]
  | _, .forDown bound body, B, R, acc, env, off, d => by
      simp only [occ, annot, ClauseProgram.emit, List.flatMap_assoc]
      congr 1
      funext i
      rw [occ_emit Pt D input body]
      simp [NumExpr.eval]
  | _, .ifLe l r y no, B, R, acc, env, off, d => by
      simp only [occ, annot, ClauseProgram.emit]
      split
      · exact occ_emit Pt D input y _ _ _ _ _ _
      · exact occ_emit Pt D input no _ _ _ _ _ _
  | _, .ifInput idx e z o, B, R, acc, env, off, d => by
      simp only [occ, annot, ClauseProgram.emit]
      cases input[idx.eval env]? with
      | none => exact occ_emit Pt D input e _ _ _ _ _ _
      | some b =>
        cases b
        · exact occ_emit Pt D input z _ _ _ _ _ _
        · exact occ_emit Pt D input o _ _ _ _ _ _

/-- The implication cycles of all variables below `N`. -/
def cycleProg (Pt : Nat) (σ : Nat → Bool) (N R : NumExpr 1) : ClauseProgram 1 :=
  .forDown N (ConstraintEmitter.sequence ((List.range Pt).map (fun p =>
    .forDown R.lift
      (.ifLe (.add (.var 0) (.const 2)) R.lift.lift
        (.clause [⟨wExpr Pt R.lift.lift (.var 1) p (.var 0), σ p⟩,
          ⟨wExpr Pt R.lift.lift (.var 1) p (.add (.var 0) (.const 1)), !σ p⟩])
        (.clause [⟨wExpr Pt R.lift.lift (.var 1) p (.var 0), σ p⟩,
          ⟨wExpr Pt R.lift.lift (.var 1) ((p + 1) % Pt) (.const 0), !σ ((p + 1) % Pt)⟩])))))

theorem emit_cycleProg (Pt : Nat) (σ : Nat → Bool) (N R : NumExpr 1) (input : Word)
    (env : Env 1) :
    (cycleProg Pt σ N R).emit input env = cyclesVal (N.eval env) Pt (R.eval env) σ := by
  simp only [cycleProg, ClauseProgram.emit_forDown, cyclesVal]
  congr 1
  funext v
  rw [ConstraintEmitter.emit_sequence, List.flatMap_map]
  congr 1
  funext p
  rw [ClauseProgram.emit_forDown, List.map_eq_flatMap]
  simp only [NumExpr.eval_lift]
  congr 1
  funext r
  have e1 : extend r (extend v env) (1 : Fin 3) = v := rfl
  have e2 : R.lift.lift.eval (extend r (extend v env)) = R.eval env := by
    simp only [NumExpr.eval_lift]
  simp only [ClauseProgram.emit, NumExpr.eval, e1, e2, extend_zero, cycleClause, nextSlot,
    List.map_cons, List.map_nil, LiteralExpr.eval, eval_wExpr]
  split <;> simp_all

end Complexity.Restricted
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Restricted/Occurrence.lean` (module `CobhamLean.Vendor.Complexity.Restricted.Occurrence`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Restricted/Occurrence.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# The occurrence transformation of a clause program

`occFull P` emits, on every input, the formula `output` of
`Complexity.Restricted.Copies` for the annotated emission of `P`. Provided every clause
emitted by `P` has at least two literals, the result is equisatisfiable with the formula
emitted by `P`, and its clauses have two or three literals on distinct variables.

`exactProgram P` first removes empty and unit clauses, applies `occFull`, and pads the
two-literal clauses; it emits an exactly-3 CNF formula equisatisfiable with that of `P`.
-/

@[expose] public section

namespace Complexity.Restricted

open Complexity.SAT StackTableauEmitter

def boundExpr (P : ClauseProgram 1) : NumExpr 1 := .add (loopSum ctx0 P) (.const 2)

def slotExpr (P : ClauseProgram 1) : NumExpr 1 :=
  CookLevinEmitter.powerExpr (boundExpr P) (depth P + 1)

def varExpr (P : ClauseProgram 1) : NumExpr 1 := .add (varSum ctx0 P) (.const 1)

/-- Copies, chains and cycles for the whole program. -/
def occFull (P : ClauseProgram 1) : ClauseProgram 1 :=
  .seq (occ (width P) (depth P + 1) (boundExpr P) (slotExpr P) (.const 0) P 0 0)
    (cycleProg (width P) (signAt P) (varExpr P) (slotExpr P))

theorem occFull_emit (P : ClauseProgram 1) (input : Word) :
    (occFull P).emit input (CookLevinEmitter.inputEnv input) =
      output (width P) (slotCount P input) (varCount P input) (signAt P) (entries P input) := by
  have hB : (boundExpr P).eval (CookLevinEmitter.inputEnv input) = loopBound P input := rfl
  have hR : (slotExpr P).eval (CookLevinEmitter.inputEnv input) = slotCount P input := by
    simp [slotExpr, slotCount, hB]
  have hN : (varExpr P).eval (CookLevinEmitter.inputEnv input) = varCount P input := rfl
  simp only [occFull, ClauseProgram.emit_seq, occ_emit, emit_cycleProg, hB, hR, hN, output,
    entries]
  rfl

theorem evalCNF_iff_forall (a : Assignment) (F : CNF) :
    evalCNF a F = true ↔ ∀ c ∈ F, evalClause a c = true := by
  simp [evalCNF, List.all_eq_true]

theorem occFull_satisfiable_iff (P : ClauseProgram 1) (input : Word)
    (hlen : ∀ c ∈ P.emit input (CookLevinEmitter.inputEnv input), 2 ≤ c.length) :
    Satisfiable ((occFull P).emit input (CookLevinEmitter.inputEnv input)) ↔
      Satisfiable (P.emit input (CookLevinEmitter.inputEnv input)) := by
  have hWF := entries_WF P input hlen
  have hR : 0 < slotCount P input := Nat.lt_of_lt_of_le (by decide) (two_le_slotCount P input)
  rw [occFull_emit, ← entries_map]
  constructor
  · rintro ⟨a', ha'⟩
    refine ⟨lowerAssign (width P) (slotCount P input) (signAt P) a', ?_⟩
    rw [evalCNF_iff_forall] at ha' ⊢
    intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    exact output_sound hWF hR a' ha' e he
  · rintro ⟨a, ha⟩
    refine ⟨liftAssign (width P) (slotCount P input) (signAt P) (entries P input) a, ?_⟩
    rw [evalCNF_iff_forall] at ha ⊢
    exact output_complete hWF hR a (fun e he => ha e.2.2 (List.mem_map.mpr ⟨e, he, rfl⟩))

theorem occFull_shape (P : ClauseProgram 1) (input : Word)
    (hlen : ∀ c ∈ P.emit input (CookLevinEmitter.inputEnv input), 2 ≤ c.length) :
    ∀ c ∈ (occFull P).emit input (CookLevinEmitter.inputEnv input),
      (c.length = 2 ∨ c.length = 3) ∧ (c.map Literal.var).Nodup := by
  rw [occFull_emit]
  exact output_shape (entries_WF P input hlen) (two_le_slotCount P input)

/-- Programs without empty and unit clauses. -/
def unitFree (P : ClauseProgram 1) : ClauseProgram 1 := mapClauses unitG P

theorem unitFree_emit (P : ClauseProgram 1) (input : Word) (env : Env 1) :
    (unitFree P).emit input env = (P.emit input env).flatMap unitVal :=
  emit_mapClauses unitG unitVal unitG_emit input P env

theorem unitFree_length (P : ClauseProgram 1) (input : Word) (env : Env 1) :
    ∀ c ∈ (unitFree P).emit input env, 2 ≤ c.length := by
  intro c hc
  rw [unitFree_emit] at hc
  obtain ⟨c0, _, hc⟩ := List.mem_flatMap.mp hc
  exact unitVal_length c0 c hc

theorem unitFree_satisfiable_iff (P : ClauseProgram 1) (input : Word) (env : Env 1) :
    Satisfiable ((unitFree P).emit input env) ↔ Satisfiable (P.emit input env) := by
  rw [unitFree_emit]
  exact satisfiable_flatMap_iff unitVal unitVal_eval _

/-- An exactly-3 CNF program equisatisfiable with `P`. -/
def exactProgram (P : ClauseProgram 1) : ClauseProgram 1 :=
  mapClauses pad2G (occFull (unitFree P))

theorem exactProgram_correct (P : ClauseProgram 1) (input : Word) :
    IsExactThreeCNF ((exactProgram P).emit input (CookLevinEmitter.inputEnv input)) ∧
      (Satisfiable ((exactProgram P).emit input (CookLevinEmitter.inputEnv input)) ↔
        Satisfiable (P.emit input (CookLevinEmitter.inputEnv input))) := by
  have hemit := emit_mapClauses pad2G pad2Val pad2G_emit input (occFull (unitFree P))
    (CookLevinEmitter.inputEnv input)
  have hlen := unitFree_length P input (CookLevinEmitter.inputEnv input)
  constructor
  · intro c hc
    rw [exactProgram, hemit] at hc
    obtain ⟨c0, hc0, hc⟩ := List.mem_flatMap.mp hc
    exact pad2Val_shape c0 (occFull_shape (unitFree P) input hlen c0 hc0) c hc
  · rw [exactProgram, hemit, satisfiable_flatMap_iff pad2Val pad2Val_eval,
      occFull_satisfiable_iff _ _ hlen, unitFree_satisfiable_iff]

end Complexity.Restricted
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Restricted/ExactReduction.lean` (module `CobhamLean.Vendor.Complexity.Restricted.ExactReduction`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Restricted/ExactReduction.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Every NP language reduces to exactly-3-SAT

Cook–Levin gives, for every NP language, a first-order clause program emitting an
equisatisfiable CNF formula; `exactProgram` turns it into a program emitting an exactly-3
CNF formula, and the verified emitter compiler makes the reduction polynomial-time.
-/

@[expose] public section

namespace Complexity.Restricted

open StackTableauEmitter

theorem polyRed_exactThreeSAT {L : Language} (hL : InNP L) : PolyRed L SAT.ExactThreeSAT := by
  obtain ⟨P, hP⟩ := CookLevinEmitter.inNP_emitter hL
  refine ⟨fun input => SAT.encode ((exactProgram P).emit input (CookLevinEmitter.inputEnv input)),
    StackTableauEmitter.polyTime_emitter (exactProgram P), ?_⟩
  intro input
  obtain ⟨h3, hsat⟩ := exactProgram_correct P input
  rw [hP input, SAT.SAT_encode_iff, ← hsat]
  constructor
  · intro hs
    exact ⟨_, rfl, h3, hs⟩
  · rintro ⟨f, hf, _, hs⟩
    rwa [SAT.encode_injective _ _ hf] at hs

end Complexity.Restricted
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Restricted/LeExtract.lean` (module `CobhamLean.Vendor.Complexity.Restricted.LeExtract`). Core-only source: compatibility preamble. 7 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Restricted/LeExtract.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Extracting the literals of an encoded formula

`pass1` copies the input word into a work register and parses it as a formula whose clauses
have two or three literals, moving the code of every literal onto register `rL` (in reverse
order). On every word it halts within a cubic number of instructions; on success `rL`
contains the codes of a list of literals, which for `encode f` is the reversed list of all
literal occurrences of `f`.
-/

@[expose] public section

namespace Complexity.Restricted

open StackTableauProgram (Command Exec)
open StackMachine (Registers set)
open Complexity.SAT

abbrev rL : Fin 24 := 16
abbrev rL2 : Fin 24 := 17
abbrev rR : Fin 24 := 18
abbrev rF : Fin 24 := 19
abbrev rG2 : Fin 24 := 20
abbrev rG3 : Fin 24 := 21

/-! ### Unary numerals and `readNat` -/

theorem unaryModel_of_readNat {w rest d : Word} {v : Nat} (h : readNat w = some (v, rest)) :
    unaryModel w d = (true, rest, List.replicate v true ++ d) := by
  rw [readNat_eq_some h, unaryModel_writeNat]

theorem unaryModel_of_readNat_none : ∀ {w : Word} (d : Word), readNat w = none →
    (unaryModel w d).1 = false
  | [], _, _ => rfl
  | false :: _, _, h => by simp [readNat] at h
  | true :: rest, d, h => by
    have : readNat rest = none := by
      cases hr : readNat rest with
      | none => rfl
      | some p => obtain ⟨n, t⟩ := p; simp [readNat, hr] at h
    simp only [unaryModel]
    exact unaryModel_of_readNat_none (true :: d) this

theorem writeValues_length_le_two (ls : List Literal) :
    2 * ls.length ≤ (writeValues encodeLiteral ls).length := by
  induction ls with
  | nil => simp [writeValues]
  | cons l ls ih =>
    simp only [writeValues, List.length_append, SATBounds.encodeLiteral_length, List.length_cons]
    omega

/-! ### Moving one literal -/

def moveLit : Command 23 :=
  .branch rW (.stop false)
    (.seq (.pop rW) (.seq (readUnaryC rW rA rG) (.seq (.push rL false)
      (.seq (.add rA rL rS) (.seq (.push rL false) (.clear rA))))))
    (.seq (.pop rW) (.seq (readUnaryC rW rA rG) (.seq (.push rL false)
      (.seq (.add rA rL rS) (.seq (.push rL true) (.clear rA))))))

theorem exec_frame' {c : Command 23} {r : Regs} {t : Nat} {b : Bool} {r' : Regs}
    (h : Exec c r t (b, r')) : ∀ i, writes c i = false → r' i = r i :=
  exec_frame h

theorem moveLit_writes : ∀ j : Fin 24, j ∉ [rW, rL, rA, rG] →
    writes moveLit j = false := by decide

theorem moveLit_spec (r : Regs) (hA : r rA = []) (hG : r rG = []) (hS : r rS = []) :
    ∃ t r', Exec moveLit r t ((readLiteral (r rW)).isSome, r') ∧ t ≤ 15 * (r rW).length + 30 ∧
      ∀ l rest, readLiteral (r rW) = some (l, rest) →
        r' rW = rest ∧ r' rL = encodeLiteral l ++ r rL ∧ r' rA = [] ∧ r' rG = [] := by
  cases hw : r rW with
  | nil =>
    refine ⟨2, r, Exec.branchEmpty hw (Exec.stop _ _), by omega, ?_⟩
    intro l rest h; simp [readLiteral] at h
  | cons s rest =>
    let r₁ := set r rW rest
    have hp : Exec (.pop rW) r 2 (true, r₁) := by
      have := Exec.pop (k := 23) rW r; rwa [hw] at this
    obtain ⟨t2, r₂, e2, ht2, h2w, h2a, h2g, fr2⟩ := readUnaryC_spec rW rA rG (by decide)
      (by decide) (by decide) r₁ (by simp +decide [r₁, hG])
    have e1w : r₁ rW = rest := by simp [r₁]
    have e1a : r₁ rA = [] := by simp +decide [r₁, hA]
    rw [e1w, e1a] at e2 h2w h2a
    rw [e1w] at ht2
    cases hn : readNat rest with
    | none =>
      have hf := unaryModel_of_readNat_none [] hn
      rw [hf] at e2
      have hlit : readLiteral (s :: rest) = none := by simp [readLiteral, hn]
      refine ⟨2 + t2 + 1, r₂, ?_, by simp <;> omega, ?_⟩
      · rw [hlit]
        cases s
        · exact Exec.branchZero hw (Exec.seq hp (Exec.seqFailure e2))
        · exact Exec.branchOne hw (Exec.seq hp (Exec.seqFailure e2))
      · intro l rest' h; rw [hlit] at h; simp at h
    | some p =>
      obtain ⟨v, tail⟩ := p
      have hu := unaryModel_of_readNat (d := []) hn
      rw [hu] at e2 h2w h2a
      simp only [List.append_nil] at h2w h2a
      have hlit : readLiteral (s :: rest) = some (⟨v, s⟩, tail) := by simp [readLiteral, hn]
      have hv : v ≤ rest.length := by
        have := congrArg List.length (readNat_eq_some hn)
        simp only [List.length_append, SATBounds.writeNat_length] at this
        omega
      have hS2 : r₂ rS = [] := by
        rw [fr2 rS (by decide) (by decide) (by decide)]; simp +decide [r₁, hS]
      have hL2 : r₂ rL = r rL := by
        rw [fr2 rL (by decide) (by decide) (by decide)]; simp +decide [r₁]
      let r₃ := set r₂ rL (false :: r rL)
      have e3 : Exec (.push rL false) r₂ 2 (true, r₃) := by
        have := Exec.push (k := 23) rL false r₂; rwa [hL2] at this
      let r₄ := set r₃ rL (List.replicate v true ++ false :: r rL)
      have e4 : Exec (.add rA rL rS) r₃ (5 * v + 4) (true, r₄) := by
        have := Exec.add (k := 23) (r := r₃) (src := rA) (dst := rL) (scratch := rS)
          (by decide) (by decide) (by decide) (by simp +decide [r₃, hS2])
        have ea : r₃ rA = List.replicate v true := by simp +decide [r₃, h2a]
        have el : r₃ rL = false :: r rL := by simp [r₃]
        rw [ea, el, List.length_replicate] at this
        simpa [r₄, r₃] using this
      let r₅ := set r₄ rL (s :: List.replicate v true ++ false :: r rL)
      have e5 : Exec (.push rL s) r₄ 2 (true, r₅) := by
        have := Exec.push (k := 23) rL s r₄
        simpa [r₄, r₅] using this
      let r₆ := set r₅ rA []
      have e6 : Exec (.clear rA) r₅ (v + 2) (true, r₆) := by
        have := Exec.clear (k := 23) rA r₅
        have ea : r₅ rA = List.replicate v true := by simp +decide [r₅, r₄, r₃, h2a]
        rw [ea, List.length_replicate] at this
        exact this
      have hrest : Exec (.seq (.push rL false) (.seq (.add rA rL rS) (.seq (.push rL s)
          (.clear rA)))) r₂ (2 + (5 * v + 4 + (2 + (v + 2)))) (true, r₆) :=
        Exec.seq e3 (Exec.seq e4 (Exec.seq e5 e6))
      refine ⟨2 + (t2 + (2 + (5 * v + 4 + (2 + (v + 2))))) + 1, r₆, ?_, by simp <;> omega, ?_⟩
      · rw [hlit]
        cases s
        · exact Exec.branchZero hw (Exec.seq hp (Exec.seq e2 hrest))
        · exact Exec.branchOne hw (Exec.seq hp (Exec.seq e2 hrest))
      · intro l rest' h
        rw [hlit] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, ?_, by simp [r₆], ?_⟩
        · simp +decide [r₆, r₅, r₄, r₃, h2w]
        · simp +decide [r₆, r₅, encodeLiteral, StackParse.writeNat_eq]
        · simp +decide [r₆, r₅, r₄, r₃, h2g]



/-! ### Moving the literals of a clause -/

def moveModel : Nat → Word → List Literal → Option (Word × List Literal)
  | 0, w, acc => some (w, acc)
  | n + 1, w, acc =>
    match readLiteral w with
    | none => none
    | some (l, w') => moveModel n w' (l :: acc)

/-- The temporaries of `moveLit` are empty. -/
def MClean (r : Regs) : Prop := r rA = [] ∧ r rG = [] ∧ r rS = []

theorem moveLoop_writes : ∀ j : Fin 24, j ∉ [rW, rL, rA, rG, rR] →
    writes (.repeat rR moveLit) j = false := by decide

theorem moveLoop_spec : ∀ (n : Nat) (acc : List Literal) (r : Regs), (r rR).length = n →
    r rL = writeValues encodeLiteral acc → MClean r →
    ∃ t r', Exec (.repeat rR moveLit) r t ((moveModel n (r rW) acc).isSome, r') ∧
      t ≤ n * (15 * (r rW).length + 31) + 2 ∧
      ∀ w' acc', moveModel n (r rW) acc = some (w', acc') →
        r' rW = w' ∧ r' rL = writeValues encodeLiteral acc' ∧ MClean r' ∧ r' rR = [] ∧
        w'.length + (writeValues encodeLiteral acc').length =
          (r rW).length + (writeValues encodeLiteral acc).length := by
  intro n
  induction n with
  | zero =>
    intro acc r hn hL hc
    refine ⟨2, r, Exec.repeatDone (List.eq_nil_of_length_eq_zero hn), by omega, ?_⟩
    intro w' acc' h
    simp only [moveModel, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hL, hc, List.eq_nil_of_length_eq_zero hn, rfl⟩
  | succ n ih =>
    intro acc r hn hL hc
    obtain ⟨hA, hG, hS⟩ := hc
    obtain ⟨b, tail, hR⟩ : ∃ b tail, r rR = b :: tail := by
      cases h : r rR with
      | nil => rw [h] at hn; simp at hn
      | cons b tail => exact ⟨b, tail, rfl⟩
    let r₀ := set r rR tail
    obtain ⟨t1, r₁, e1, ht1, h1⟩ := moveLit_spec r₀ (by simp +decide [r₀, hA])
      (by simp +decide [r₀, hG]) (by simp +decide [r₀, hS])
    have e0w : r₀ rW = r rW := by simp +decide [r₀]
    rw [e0w] at e1 ht1 h1
    cases hl : readLiteral (r rW) with
    | none =>
      rw [hl] at e1
      refine ⟨t1 + 1, r₁, ?_, ?_, ?_⟩
      · simpa [moveModel, hl] using Exec.repeatFailure hR e1
      · have h2 : 15 * (r rW).length + 31 ≤ (n + 1) * (15 * (r rW).length + 31) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      · intro w' acc' h
        simp [moveModel, hl] at h
    | some p =>
      obtain ⟨l, w'⟩ := p
      rw [hl] at e1
      obtain ⟨h1w, h1L, h1A, h1G⟩ := h1 l w' hl
      have fr := fun j hj => exec_frame' e1 j (moveLit_writes j hj)
      have h1R : (r₁ rR).length = n := by
        rw [fr rR (by decide)]
        simp [r₀]
        rw [hR] at hn; simpa using hn
      have h1S : r₁ rS = [] := by
        rw [fr rS (by decide)]
        simp +decide [r₀, hS]
      have h1L' : r₁ rL = writeValues encodeLiteral (l :: acc) := by
        rw [h1L, show r₀ rL = r rL by simp +decide [r₀], hL]
        rfl
      have hlen := congrArg List.length (readLiteral_eq_some hl)
      simp only [List.length_append, SATBounds.encodeLiteral_length] at hlen
      obtain ⟨t2, r₂, e2, ht2, h2⟩ := ih (l :: acc) r₁ h1R h1L' ⟨h1A, h1G, h1S⟩
      rw [h1w] at e2 ht2 h2
      refine ⟨t1 + t2 + 1, r₂, ?_, ?_, ?_⟩
      · simpa [moveModel, hl] using Exec.repeatNext hR e1 e2
      · have := Nat.mul_le_mul_left n (show 15 * w'.length + 31 ≤ 15 * (r rW).length + 31 by
          omega)
        rw [Nat.succ_mul] <;> omega
      · intro w'' acc'' h
        simp only [moveModel, hl] at h
        obtain ⟨g1, g2, g3, g5, g4⟩ := h2 w'' acc'' h
        refine ⟨g1, g2, g3, g5, ?_⟩
        rw [g4]
        simp only [writeValues, List.length_append, SATBounds.encodeLiteral_length]
        omega

/-! ### Clause lengths two or three -/

def len23 (x : Fin 24) : Command 23 :=
  .branch x (.stop false) (.stop false) (.seq (.pop x)
    (.branch x (.stop false) (.stop false) (.seq (.pop x)
      (.branch x (.stop true) (.stop false) (.seq (.pop x)
        (.branch x (.stop true) (.stop false) (.stop false)))))))

theorem len23_spec (x : Fin 24) (r : Regs) (n : Nat) (hx : r x = List.replicate n true) :
    ∃ t r', Exec (len23 x) r t (decide (n = 2 ∨ n = 3), r') ∧ t ≤ 12 ∧
      (n = 2 ∨ n = 3 → r' x = []) := by
  match n, hx with
  | 0, hx =>
    exact ⟨2, r, Exec.branchEmpty hx (Exec.stop _ _), by omega, by simp⟩
  | 1, hx =>
    have h1 : (set r x []) x = [] := by simp
    have p1 : Exec (.pop x) r 2 (true, set r x []) := by
      have := Exec.pop (k := 23) x r; rw [hx] at this; exact this
    exact ⟨_, _, Exec.branchOne hx (Exec.seq p1 (Exec.branchEmpty h1 (Exec.stop _ _))),
      by omega, by simp⟩
  | 2, hx =>
    have p1 : Exec (.pop x) r 2 (true, set r x [true]) := by
      have := Exec.pop (k := 23) x r; rw [hx] at this; exact this
    have h1 : (set r x [true]) x = true :: [] := by simp
    have p2 : Exec (.pop x) (set r x [true]) 2 (true, set (set r x [true]) x []) := by
      have := Exec.pop (k := 23) x (set r x [true]); rw [h1] at this; exact this
    have h2 : (set (set r x [true]) x []) x = [] := by simp
    exact ⟨_, _, Exec.branchOne hx (Exec.seq p1 (Exec.branchOne h1 (Exec.seq p2
      (Exec.branchEmpty h2 (Exec.stop _ _))))), by omega, by simp⟩
  | 3, hx =>
    have p1 : Exec (.pop x) r 2 (true, set r x [true, true]) := by
      have := Exec.pop (k := 23) x r; rw [hx] at this; exact this
    have h1 : (set r x [true, true]) x = true :: [true] := by simp
    have p2 : Exec (.pop x) (set r x [true, true]) 2
        (true, set (set r x [true, true]) x [true]) := by
      have := Exec.pop (k := 23) x (set r x [true, true]); rw [h1] at this; exact this
    have h2 : (set (set r x [true, true]) x [true]) x = true :: [] := by simp
    have p3 : Exec (.pop x) (set (set r x [true, true]) x [true]) 2
        (true, set (set (set r x [true, true]) x [true]) x []) := by
      have := Exec.pop (k := 23) x (set (set r x [true, true]) x [true])
      rw [h2] at this; exact this
    have h3 : (set (set (set r x [true, true]) x [true]) x []) x = [] := by simp
    exact ⟨_, _, Exec.branchOne hx (Exec.seq p1 (Exec.branchOne h1 (Exec.seq p2
      (Exec.branchOne h2 (Exec.seq p3 (Exec.branchEmpty h3 (Exec.stop _ _))))))),
      by omega, by simp⟩
  | n + 4, hx =>
    have hx' : r x = true :: true :: true :: true :: List.replicate n true := by
      rw [hx]; simp [List.replicate_succ]
    have p1 : Exec (.pop x) r 2 (true, set r x (true :: true :: true :: List.replicate n true)) := by
      have := Exec.pop (k := 23) x r; rw [hx'] at this; exact this
    let r₁ := set r x (true :: true :: true :: List.replicate n true)
    have h1 : r₁ x = true :: (true :: true :: List.replicate n true) := by simp [r₁]
    have p2 : Exec (.pop x) r₁ 2 (true, set r₁ x (true :: true :: List.replicate n true)) := by
      have := Exec.pop (k := 23) x r₁; rw [h1] at this; exact this
    let r₂ := set r₁ x (true :: true :: List.replicate n true)
    have h2 : r₂ x = true :: (true :: List.replicate n true) := by simp [r₂]
    have p3 : Exec (.pop x) r₂ 2 (true, set r₂ x (true :: List.replicate n true)) := by
      have := Exec.pop (k := 23) x r₂; rw [h2] at this; exact this
    let r₃ := set r₂ x (true :: List.replicate n true)
    have h3 : r₃ x = true :: List.replicate n true := by simp [r₃]
    have hd : decide (n + 4 = 2 ∨ n + 4 = 3) = false := by simp
    rw [hd]
    exact ⟨_, _, Exec.branchOne hx' (Exec.seq p1 (Exec.branchOne h1 (Exec.seq p2
      (Exec.branchOne h2 (Exec.seq p3 (Exec.branchOne h3 (Exec.stop false r₃))))))), by omega,
      fun h => absurd h (by omega)⟩

/-! ### One clause -/

def clauseLe : Command 23 :=
  .seq (readUnaryC rW rR rG) (.seq (.copy rR rT1 rS) (.seq (len23 rT1) (.repeat rR moveLit)))

def clauseLeModel (w : Word) (acc : List Literal) : Option (Word × List Literal) :=
  match readNat w with
  | none => none
  | some (n, rest) => if n = 2 ∨ n = 3 then moveModel n rest acc else none

/-- The temporaries of `clauseLe` are empty. -/
def CClean (r : Regs) : Prop := r rA = [] ∧ r rG = [] ∧ r rS = [] ∧ r rT1 = [] ∧ r rR = []

theorem clauseLe_writes : ∀ j : Fin 24, j ∉ [rW, rL, rA, rG, rR, rT1] →
    writes clauseLe j = false := by decide

theorem clauseLe_spec (acc : List Literal) (r : Regs) (hL : r rL = writeValues encodeLiteral acc)
    (hc : CClean r) :
    ∃ t r', Exec clauseLe r t ((clauseLeModel (r rW) acc).isSome, r') ∧
      t ≤ 50 * ((r rW).length + 1) ^ 2 ∧
      ∀ w' acc', clauseLeModel (r rW) acc = some (w', acc') →
        r' rW = w' ∧ r' rL = writeValues encodeLiteral acc' ∧ CClean r' ∧
        w'.length + (writeValues encodeLiteral acc').length ≤
          (r rW).length + (writeValues encodeLiteral acc).length := by
  obtain ⟨hA, hG, hS, hT1, hR⟩ := hc
  obtain ⟨t1, r₁, e1, ht1, h1w, h1r, h1g, fr1⟩ := readUnaryC_spec rW rR rG (by decide)
    (by decide) (by decide) r hG
  rw [hR] at e1 h1w h1r
  have hsq : (r rW).length + 1 ≤ ((r rW).length + 1) ^ 2 := Nat.le_self_pow (by decide) _
  cases hn : readNat (r rW) with
  | none =>
    have hf := unaryModel_of_readNat_none [] hn
    rw [hf] at e1
    refine ⟨t1, r₁, ?_, by omega, ?_⟩
    · simpa [clauseLe, clauseLeModel, hn] using Exec.seqFailure (second :=
        Command.seq (.copy rR rT1 rS) (.seq (len23 rT1) (.repeat rR moveLit))) e1
    · intro w' acc' h; simp [clauseLeModel, hn] at h
  | some p =>
    obtain ⟨n, rest⟩ := p
    have hu := unaryModel_of_readNat (d := []) hn
    rw [hu] at e1 h1w h1r
    simp only [List.append_nil] at h1w h1r
    have hlen := congrArg List.length (readNat_eq_some hn)
    simp only [List.length_append, SATBounds.writeNat_length] at hlen
    let r₂ := set r₁ rT1 (List.replicate n true)
    have e2 : Exec (.copy rR rT1 rS) r₁ (0 + 5 * n + 6) (true, r₂) := by
      have := Exec.copy (k := 23) (r := r₁) (src := rR) (dst := rT1) (scratch := rS)
        (by decide) (by decide) (by decide)
        (by rw [fr1 rS (by decide) (by decide) (by decide)]; exact hS)
      rwa [fr1 rT1 (by decide) (by decide) (by decide), hT1, h1r, List.length_replicate] at this
    obtain ⟨t3, r₃, e3, ht3, h3⟩ := len23_spec rT1 r₂ n (by simp [r₂])
    have fr3 : ∀ j : Fin 24, j ≠ rT1 → r₃ j = r₁ j := by
      intro j hj
      rw [exec_frame' e3 j (by revert hj; revert j; decide)]
      simp [r₂, StackMachine.set_other _ hj]
    have hw2 : (r rW).length + 1 ≤ ((r rW).length + 1) ^ 2 := hsq
    by_cases h23 : n = 2 ∨ n = 3
    · rw [show decide (n = 2 ∨ n = 3) = true by simp [h23]] at e3
      have h3t : r₃ rT1 = [] := h3 h23
      have g : ∀ j : Fin 24, j ≠ rT1 → j ≠ rW → j ≠ rR → j ≠ rG → r₃ j = r j := by
        intro j hj1 hj2 hj3 hj4
        rw [fr3 j hj1, fr1 j hj2 hj3 hj4]
      have g3w : r₃ rW = rest := by rw [fr3 rW (by decide), h1w]
      have g3r : r₃ rR = List.replicate n true := by rw [fr3 rR (by decide), h1r]
      have g3g : r₃ rG = [] := by rw [fr3 rG (by decide), h1g]
      obtain ⟨t4, r₄, e4, ht4, h4⟩ := moveLoop_spec n acc r₃ (by rw [g3r]; simp)
        (by rw [g rL (by decide) (by decide) (by decide) (by decide), hL])
        ⟨by rw [g rA (by decide) (by decide) (by decide) (by decide)]; exact hA, g3g,
          by rw [g rS (by decide) (by decide) (by decide) (by decide)]; exact hS⟩
      rw [g3w] at e4 ht4 h4
      have hmodel : clauseLeModel (r rW) acc = moveModel n rest acc := by
        simp [clauseLeModel, hn, h23]
      refine ⟨t1 + ((0 + 5 * n + 6) + (t3 + t4)), r₄, ?_, ?_, ?_⟩
      · rw [hmodel]
        exact Exec.seq e1 (Exec.seq e2 (Exec.seq e3 e4))
      · have h5 := Nat.mul_le_mul (show n ≤ (r rW).length by omega)
          (show 15 * rest.length + 31 ≤ 15 * (r rW).length + 31 by omega)
        generalize (r rW).length = w at *
        have h6 : (w + 1) ^ 2 = w * w + 2 * w + 1 := by
          rw [Nat.pow_two]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        have h7 : w * (15 * w + 31) = 15 * (w * w) + 31 * w := by
          simp only [Nat.mul_add, Nat.mul_left_comm w 15 w, Nat.mul_comm w 31]
        rw [h6]
        omega
      · intro w' acc' h
        rw [hmodel] at h
        obtain ⟨k1, k2, ⟨k3, k4, k5⟩, k6, k7⟩ := h4 w' acc' h
        have k8 : r₄ rT1 = [] := by
          rw [exec_frame' e4 rT1 (by decide), h3t]
        refine ⟨k1, k2, ⟨k3, k4, k5, k8, k6⟩, ?_⟩
        omega
    · rw [show decide (n = 2 ∨ n = 3) = false by simp [h23]] at e3
      refine ⟨t1 + ((0 + 5 * n + 6) + t3), r₃, ?_, by omega, ?_⟩
      · have : clauseLeModel (r rW) acc = none := by simp [clauseLeModel, hn, h23]
        rw [this]
        exact Exec.seq e1 (Exec.seq e2 (Exec.seqFailure (second := .repeat rR moveLit) e3))
      · intro w' acc' h
        simp [clauseLeModel, hn, h23] at h



theorem writeValues_append (a b : List Literal) :
    writeValues encodeLiteral (a ++ b) = writeValues encodeLiteral a ++ writeValues encodeLiteral b := by
  induction a with
  | nil => rfl
  | cons l a ih => simp [writeValues, ih, List.append_assoc]

theorem moveModel_acc : ∀ (n : Nat) (w : Word) (acc : List Literal) (w' : Word)
    (acc' : List Literal), moveModel n w acc = some (w', acc') → ∃ ls, acc' = ls ++ acc
  | 0, w, acc, w', acc', h => by
    simp only [moveModel, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], by simp [h.2]⟩
  | n + 1, w, acc, w', acc', h => by
    simp only [moveModel] at h
    cases hl : readLiteral w with
    | none => rw [hl] at h; simp at h
    | some p =>
      obtain ⟨l, w''⟩ := p
      rw [hl] at h
      obtain ⟨ls, hls⟩ := moveModel_acc n w'' (l :: acc) w' acc' h
      exact ⟨ls ++ [l], by simp [hls]⟩

theorem clauseLeModel_acc {w : Word} {acc : List Literal} {w' : Word} {acc' : List Literal}
    (h : clauseLeModel w acc = some (w', acc')) : ∃ ls, acc' = ls ++ acc := by
  unfold clauseLeModel at h
  cases hn : readNat w with
  | none => rw [hn] at h; simp at h
  | some p =>
    obtain ⟨n, rest⟩ := p
    rw [hn] at h
    dsimp only at h
    split at h
    · exact moveModel_acc n rest acc w' acc' h
    · simp at h

/-! ### All clauses -/

def leLoopModel : Nat → Word → List Literal → Option (Word × List Literal)
  | 0, w, acc => some (w, acc)
  | m + 1, w, acc =>
    match clauseLeModel w acc with
    | none => none
    | some (w', acc') => leLoopModel m w' acc'

theorem leLoop_spec (N : Nat) : ∀ (m : Nat) (acc : List Literal) (r : Regs),
    (r rKC).length = m → r rL = writeValues encodeLiteral acc → CClean r → (r rW).length ≤ N →
    ∃ t r', Exec (.repeat rKC clauseLe) r t ((leLoopModel m (r rW) acc).isSome, r') ∧
      t ≤ m * (50 * (N + 1) ^ 2 + 1) + 2 ∧
      ∀ w' acc', leLoopModel m (r rW) acc = some (w', acc') →
        r' rL = writeValues encodeLiteral acc' ∧ CClean r' ∧
        w'.length + (writeValues encodeLiteral acc').length ≤
          (r rW).length + (writeValues encodeLiteral acc).length := by
  intro m
  induction m with
  | zero =>
    intro acc r hm hL hc _
    refine ⟨2, r, Exec.repeatDone (List.eq_nil_of_length_eq_zero hm), by omega, ?_⟩
    intro w' acc' h
    simp only [leLoopModel, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hL, hc, Nat.le_refl _⟩
  | succ m ih =>
    intro acc r hm hL hc hN
    obtain ⟨hA, hG, hS, hT1, hR⟩ := hc
    obtain ⟨b, tail, hK⟩ : ∃ b tail, r rKC = b :: tail := by
      cases h : r rKC with
      | nil => rw [h] at hm; simp at hm
      | cons b tail => exact ⟨b, tail, rfl⟩
    let r₀ := set r rKC tail
    obtain ⟨t1, r₁, e1, ht1, h1⟩ := clauseLe_spec acc r₀ (by simp +decide [r₀, hL])
      ⟨by simp +decide [r₀, hA], by simp +decide [r₀, hG], by simp +decide [r₀, hS],
        by simp +decide [r₀, hT1], by simp +decide [r₀, hR]⟩
    have e0w : r₀ rW = r rW := by simp +decide [r₀]
    have e0l : r₀ rL = r rL := by simp +decide [r₀]
    rw [e0w] at e1 ht1 h1
    have hsq : ((r rW).length + 1) ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    cases hmod : clauseLeModel (r rW) acc with
    | none =>
      rw [hmod] at e1
      refine ⟨t1 + 1, r₁, ?_, ?_, ?_⟩
      · simpa [leLoopModel, hmod] using Exec.repeatFailure hK e1
      · have h2 : 50 * (N + 1) ^ 2 + 1 ≤ (m + 1) * (50 * (N + 1) ^ 2 + 1) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      · intro w' acc' h
        simp [leLoopModel, hmod] at h
    | some p =>
      obtain ⟨w1, acc1⟩ := p
      rw [hmod] at e1
      obtain ⟨g1, g2, g3, g4⟩ := h1 w1 acc1 hmod
      obtain ⟨ls, hls⟩ := clauseLeModel_acc hmod
      have g5 : (writeValues encodeLiteral acc).length ≤ (writeValues encodeLiteral acc1).length := by
        rw [hls, writeValues_append, List.length_append] <;> omega
      have hK1 : (r₁ rKC).length = m := by
        rw [exec_frame' e1 rKC (by decide)]
        simp [r₀]
        rw [hK] at hm; simpa using hm
      obtain ⟨t2, r₂, e2, ht2, h2⟩ := ih acc1 r₁ hK1 g2 g3 (by rw [g1] <;> omega)
      rw [g1] at e2 h2
      refine ⟨t1 + t2 + 1, r₂, ?_, ?_, ?_⟩
      · simpa [leLoopModel, hmod] using Exec.repeatNext hK e1 e2
      · rw [Nat.add_mul, Nat.one_mul] <;> omega
      · intro w' acc' h
        simp only [leLoopModel, hmod] at h
        obtain ⟨k1, k2, k3⟩ := h2 w' acc' h
        refine ⟨k1, k2, ?_⟩
        omega

/-! ### The extraction pass -/

def pass1 : Command 23 :=
  .seq (.copy rIn rW rS) (.seq (readUnaryC rW rKC rG) (.repeat rKC clauseLe))

def pass1Model (x : Word) : Option (List Literal) :=
  match readNat x with
  | none => none
  | some (m, rest) =>
    match leLoopModel m rest [] with
    | none => none
    | some (_, acc) => some acc

theorem pass1_writes : ∀ j : Fin 24, j ∉ [rW, rL, rA, rG, rR, rT1, rKC] →
    writes pass1 j = false := by decide

theorem cube_bound (n m : Nat) (hm : m ≤ n) :
    5 * n + 6 + (8 * n + 8 + (m * (50 * (n + 1) ^ 2 + 1) + 2)) ≤ 70 * (n + 1) ^ 3 := by
  have h1 := Nat.mul_le_mul_right (50 * (n + 1) ^ 2 + 1) hm
  have h2 : n * (50 * (n + 1) ^ 2 + 1) ≤ 50 * (n + 1) ^ 3 + n := by
    have hq : (n + 1) ^ 3 = (n + 1) ^ 2 * n + (n + 1) ^ 2 := by
      rw [Nat.pow_succ, Nat.mul_succ]
    have e1 : n * (50 * (n + 1) ^ 2) = 50 * ((n + 1) ^ 2 * n) := by
      rw [Nat.mul_left_comm, Nat.mul_comm n]
    rw [Nat.mul_add, Nat.mul_one, e1, hq]
    omega
  have h3 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) _
  omega

theorem pass1_spec (r : Regs) (hr : HighEmpty r) :
    ∃ t r', Exec pass1 r t ((pass1Model (r rIn)).isSome, r') ∧
      t ≤ 70 * ((r rIn).length + 1) ^ 3 ∧
      ∀ lits, pass1Model (r rIn) = some lits →
        r' rL = writeValues encodeLiteral lits ∧ CClean r' ∧ (r' rL).length ≤ (r rIn).length := by
  let r₁ := set r rW (r rIn)
  have ec : Exec (.copy rIn rW rS) r ((r rW).length + 5 * (r rIn).length + 6) (true, r₁) :=
    Exec.copy (by decide) (by decide) (by decide) (hr rS (by decide))
  have hW0 : (r rW).length = 0 := by simp [hr rW (by decide)]
  rw [hW0] at ec
  obtain ⟨t2, r₂, e2, ht2, h2w, h2k, h2g, fr2⟩ := readUnaryC_spec rW rKC rG (by decide)
    (by decide) (by decide) r₁ (by simp +decide [r₁, hr rG (by decide)])
  have e1w : r₁ rW = r rIn := by simp [r₁]
  have e1k : r₁ rKC = [] := by simp +decide [r₁, hr rKC (by decide)]
  rw [e1w, e1k] at e2 h2w h2k
  rw [e1w] at ht2
  have hz : ∀ j : Fin 24, j ∉ [rW, rKC, rG] → 7 ≤ j.val → r₂ j = [] := by
    intro j hj h7
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    rw [fr2 j hj.1 hj.2.1 hj.2.2]
    simp [r₁, StackMachine.set_other _ hj.1, hr j h7]
  have hcube : (r rIn).length + 1 ≤ ((r rIn).length + 1) ^ 3 := Nat.le_self_pow (by decide) _
  cases hn : readNat (r rIn) with
  | none =>
    have hf := unaryModel_of_readNat_none [] hn
    rw [hf] at e2
    refine ⟨0 + 5 * (r rIn).length + 6 + t2, r₂, ?_, by omega, ?_⟩
    · have : pass1Model (r rIn) = none := by simp [pass1Model, hn]
      rw [this]
      exact Exec.seq ec (Exec.seqFailure (second := .repeat rKC clauseLe) e2)
    · intro lits h; simp [pass1Model, hn] at h
  | some p =>
    obtain ⟨m, rest⟩ := p
    have hu := unaryModel_of_readNat (d := []) hn
    rw [hu] at e2 h2w h2k
    simp only [List.append_nil] at h2w h2k
    have hlen := congrArg List.length (readNat_eq_some hn)
    simp only [List.length_append, SATBounds.writeNat_length] at hlen
    obtain ⟨t3, r₃, e3, ht3, h3⟩ := leLoop_spec (r rIn).length m [] r₂ (by rw [h2k]; simp)
      (by rw [hz rL (by decide) (by decide)]; rfl)
      ⟨hz rA (by decide) (by decide), h2g, hz rS (by decide) (by decide),
        hz rT1 (by decide) (by decide), hz rR (by decide) (by decide)⟩ (by rw [h2w] <;> omega)
    rw [h2w] at e3 h3
    refine ⟨0 + 5 * (r rIn).length + 6 + (t2 + t3), r₃, ?_, ?_, ?_⟩
    · have he := Exec.seq ec (Exec.seq e2 e3)
      cases hl : leLoopModel m rest [] with
      | none =>
        rw [hl] at he
        have : pass1Model (r rIn) = none := by simp [pass1Model, hn, hl]
        rw [this]; exact he
      | some q =>
        rw [hl] at he
        have : pass1Model (r rIn) = some q.2 := by simp [pass1Model, hn, hl]
        rw [this]; exact he
    · exact Nat.le_trans (by omega) (cube_bound (r rIn).length m (by omega))
    · intro lits h
      cases hl : leLoopModel m rest [] with
      | none => simp [pass1Model, hn, hl] at h
      | some q =>
        obtain ⟨w', acc⟩ := q
        simp only [pass1Model, hn, hl, Option.some.injEq] at h
        subst h
        obtain ⟨k1, k2, k3⟩ := h3 w' acc hl
        refine ⟨k1, k2, ?_⟩
        rw [k1]
        simp [writeValues] at k3
        omega

/-! ### Semantics on encoded formulas -/

theorem moveModel_encode (rest : Word) :
    ∀ (c : Clause) (acc : List Literal),
      moveModel c.length (writeValues encodeLiteral c ++ rest) acc = some (rest, c.reverse ++ acc)
  | [], acc => by simp [moveModel, writeValues]
  | l :: c, acc => by
    simp only [List.length_cons, moveModel, writeValues, List.append_assoc,
      readLiteral_encodeLiteral, moveModel_encode rest c (l :: acc)]
    simp

theorem clauseLeModel_encode (c : Clause) (rest : Word) (acc : List Literal) :
    clauseLeModel (encodeClause c ++ rest) acc =
      if c.length = 2 ∨ c.length = 3 then some (rest, c.reverse ++ acc) else none := by
  unfold encodeClause writeList
  rw [List.append_assoc, clauseLeModel, readNat_writeNat]
  dsimp only
  by_cases h : c.length = 2 ∨ c.length = 3
  · rw [ite_eq_left h, ite_eq_left h, moveModel_encode]
  · rw [ite_eq_right h, ite_eq_right h]

theorem leLoopModel_encode (rest : Word) :
    ∀ (f : CNF) (acc : List Literal),
      leLoopModel f.length (writeValues encodeClause f ++ rest) acc =
        if ∀ c ∈ f, c.length = 2 ∨ c.length = 3 then some (rest, f.flatten.reverse ++ acc)
        else none
  | [], acc => by simp [leLoopModel, writeValues]
  | c :: f, acc => by
    simp only [List.length_cons, leLoopModel, writeValues, List.append_assoc,
      clauseLeModel_encode, List.forall_mem_cons]
    by_cases hc : c.length = 2 ∨ c.length = 3
    · rw [ite_eq_left hc]
      dsimp only
      rw [leLoopModel_encode rest f]
      by_cases hf : ∀ a ∈ f, a.length = 2 ∨ a.length = 3
      · rw [ite_eq_left hf, ite_eq_left ⟨hc, hf⟩]
        simp
      · rw [ite_eq_right hf, ite_eq_right (fun h => hf h.2)]
    · rw [ite_eq_right hc]
      dsimp only
      rw [ite_eq_right (fun h => hc h.1)]

theorem pass1Model_encode (f : CNF) :
    pass1Model (encode f) =
      if ∀ c ∈ f, c.length = 2 ∨ c.length = 3 then some f.flatten.reverse else none := by
  unfold pass1Model encode writeList
  rw [readNat_writeNat]
  dsimp only
  have := leLoopModel_encode [] f []
  simp only [List.append_nil] at this
  rw [this]
  by_cases hf : ∀ c ∈ f, c.length = 2 ∨ c.length = 3
  · rw [ite_eq_left hf, ite_eq_left hf]
  · rw [ite_eq_right hf, ite_eq_right hf]

end Complexity.Restricted
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Restricted/Counting.lean` (module `CobhamLean.Vendor.Complexity.Restricted.Counting`). Core-only source: compatibility preamble. 2 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Restricted/Counting.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Occurrence counts in the copy formula

Every literal occurs at most once in the clauses replacing the entries (`gadgetVal`) and at
most once in the implication cycles (`cyclesVal`). Positive literals of copy variables occur
only in the cycles and literals of chain variables only in the chains. Hence in `output`
every variable occurs at most once positively and at most twice negatively.
-/

@[expose] public section

namespace Complexity.Restricted

open Complexity.SAT

/-! ### Generic counting lemmas -/

theorem count_le_one_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, l.Nodup → ∀ x : α, l.count x ≤ 1
  | [], _, _ => by simp
  | a :: l, h, x => by
    rw [List.count_cons]
    have h' := List.nodup_cons.mp h
    by_cases hax : a = x
    · subst hax
      have : l.count a = 0 := List.count_eq_zero.mpr h'.1
      simp [this]
    · have := count_le_one_of_nodup h'.2 x
      simp [hax, this]

theorem sum_zero_of_forall' {α : Type} {l : List α} (f : α → Nat) (h : ∀ i ∈ l, f i = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (by simp), ih (fun i hi => h i (by simp [hi]))]

theorem nodup_of_map {α β : Type} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    simp only [List.map_cons] at h
    have h' := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨fun ha => h'.1 (List.mem_map_of_mem ha), nodup_of_map f h'.2⟩

theorem sum_map_le_one' {α : Type} {l : List α} (hl : l.Nodup) (f : α → Nat)
    (h1 : ∀ i ∈ l, f i ≤ 1) (h2 : ∀ i ∈ l, ∀ j ∈ l, 0 < f i → 0 < f j → i = j) :
    (l.map f).sum ≤ 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := List.nodup_cons.mp hl
    by_cases hfx : f x = 0
    · rw [hfx, Nat.zero_add]
      exact ih hx.2 (fun i hi => h1 i (by simp [hi]))
        (fun i hi j hj => h2 i (by simp [hi]) j (by simp [hj]))
    · have hzero : (xs.map f).sum = 0 := by
        apply sum_zero_of_forall'
        intro i hi
        by_cases hfi : f i = 0
        · exact hfi
        · exfalso
          have := h2 x (by simp) i (by simp [hi]) (by omega) (by omega)
          subst this
          exact hx.1 hi
      rw [hzero]
      have := h1 x (by simp)
      omega

theorem count_flatMap_le_one {α β : Type} [BEq β] [LawfulBEq β] {l : List α} (hl : l.Nodup)
    (f : α → List β) (x : β) (h1 : ∀ a ∈ l, (f a).count x ≤ 1)
    (h2 : ∀ a ∈ l, ∀ a' ∈ l, x ∈ f a → x ∈ f a' → a = a') :
    (l.flatMap f).count x ≤ 1 := by
  rw [List.count_flatMap]
  apply sum_map_le_one' hl _ h1
  intro a ha a' ha' h h'
  exact h2 a ha a' ha' (List.count_pos_iff.mp h) (List.count_pos_iff.mp h')

theorem sum_le_countP {α : Type} (L : List α) (f : α → Nat) (q : α → Bool)
    (h : ∀ e ∈ L, f e ≤ if q e then 1 else 0) : (L.map f).sum ≤ L.countP q := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    have h1 := h e (by simp)
    have h2 := ih (fun e' he' => h e' (by simp [he']))
    omega

theorem flatten_flatMap {α β : Type} (l : List α) (f : α → List (List β)) :
    (l.flatMap f).flatten = l.flatMap (fun a => (f a).flatten) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.flatten_append, ih]

theorem flatten_map {α β : Type} (l : List α) (f : α → List β) :
    (l.map f).flatten = l.flatMap f := by
  rw [List.flatMap_def]

theorem nodup_reverse_range (n : Nat) : (List.range n).reverse.Nodup := by
  unfold List.Nodup
  rw [List.pairwise_reverse]
  exact List.nodup_range.imp (fun hab => Ne.symm hab)

/-! ### Slots of variables -/

/-- The position and slot of a copy or chain variable. -/
def slotOf (Pt R u : Nat) : Nat × Nat :=
  if u % 2 = 0 then (u / 2 / R % Pt, u / 2 % R) else (u / 2 / R, u / 2 % R)

theorem slotOf_wVal {Pt R v p r : Nat} (hp : p < Pt) (hr : r < R) :
    slotOf Pt R (wVal Pt R v p r) = (p, r) := by
  have h1 : (v * Pt + p) % Pt = p := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
  simp only [slotOf, wVal_mod_two, wVal_div_two, divR hr, modR hr, h1, ↓reduceIte]

theorem slotOf_zVal {Pt R q r : Nat} (hr : r < R) : slotOf Pt R (zVal R q r) = (q, r) := by
  simp only [slotOf, zVal_mod_two, zVal_div_two, divR hr, modR hr]
  rfl

/-! ### Chains -/

def zlist {α : Type} (zp zn : Nat → α) : Nat → Nat → List α
  | _, 0 => []
  | j, n + 1 => zp j :: zn j :: zlist zp zn (j + 1) n

theorem count_chainFrom {α : Type} [BEq α] (zp zn : Nat → α) (x : α) (a : α) (rest : List α)
    (j : Nat) :
    (chainFrom zp zn a rest j).flatten.count x =
      (a :: rest).count x + (zlist zp zn j (rest.length - 2)).count x := by
  induction rest generalizing a j with
  | nil => simp [chainFrom, zlist]
  | cons b tail ih =>
    match tail, ih with
    | [], _ => simp [chainFrom, zlist]
    | [c], _ => simp [chainFrom, zlist]
    | c :: d :: rest, ih =>
      have h := ih (zn j) (j + 1)
      simp only [chainFrom, List.flatten_cons, List.count_append, h]
      simp only [List.length_cons, show rest.length + 1 + 1 + 1 - 2 = rest.length + 1 by omega,
        show rest.length + 1 + 1 - 2 = rest.length by omega, zlist, List.count_cons,
        List.count_nil]
      omega

theorem mem_zlist {α : Type} {zp zn : Nat → α} {x : α} :
    ∀ {j n : Nat}, x ∈ zlist zp zn j n → ∃ i, j ≤ i ∧ i < j + n ∧ (x = zp i ∨ x = zn i)
  | _, 0, h => by simp [zlist] at h
  | j, n + 1, h => by
    simp only [zlist, List.mem_cons] at h
    rcases h with h | h | h
    · exact ⟨j, Nat.le_refl j, by omega, Or.inl h⟩
    · exact ⟨j, Nat.le_refl j, by omega, Or.inr h⟩
    · obtain ⟨i, h1, h2, h3⟩ := mem_zlist h
      exact ⟨i, by omega, by omega, h3⟩

/-! ### The clauses replacing one entry -/

theorem zlist_nodup {R c r : Nat} (hr : r < R) :
    ∀ j n, (zlist (zpV R c r) (znV R c r) j n).Nodup
  | _, 0 => by simp [zlist]
  | j, n + 1 => by
    simp only [zlist]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, zlist_nodup hr (j + 1) n⟩⟩
    · intro h
      simp only [List.mem_cons] at h
      rcases h with h | h
      · simp [zpV, znV] at h
      · obtain ⟨i, h1, _, h3⟩ := mem_zlist h
        rcases h3 with h3 | h3 <;>
        · simp only [zpV, znV, Literal.mk.injEq] at h3
          have := (zVal_inj hr hr h3.1).1
          omega
    · intro h
      obtain ⟨i, h1, _, h3⟩ := mem_zlist h
      rcases h3 with h3 | h3 <;>
      · simp only [zpV, znV, Literal.mk.injEq] at h3
        have := (zVal_inj hr hr h3.1).1
        omega

theorem copiesV_nodup {Pt R r : Nat} (hr : r < R) (lits : Clause) (p : Nat)
    (hp : p + lits.length ≤ Pt) : (copiesV Pt R r p lits).Nodup := by
  have h := copiesV_vars_nodup hr lits p hp
  exact nodup_of_map _ h

theorem gadget_count {Pt R N : Nat} {σ : Nat → Bool} {L : List Entry}
    (hWF : WF Pt R N σ L) {e : Entry} (he : e ∈ L) (x : Literal) :
    (gadgetVal Pt R e).flatten.count x ≤
      if owns (slotOf Pt R x.var).1 (slotOf Pt R x.var).2 e then 1 else 0 := by
  obtain ⟨c0, r, lits⟩ := e
  have hlen := hWF.len _ he
  have hpos := hWF.pos _ he
  have hr := hWF.slot _ he
  simp only at hlen hpos hr
  obtain ⟨m0, ms', hms, hlen'⟩ := exists_copies_cons Pt R r c0 hlen
  have hgad : gadgetVal Pt R (c0, r, lits) = chainFrom (zpV R c0 r) (znV R c0 r) m0 ms' 1 := by
    simp only [gadgetVal, hms, gadget]
  rw [hgad, count_chainFrom, ← hms]
  have hcop := count_le_one_of_nodup (copiesV_nodup hr lits c0 hpos) x
  have hz := count_le_one_of_nodup (zlist_nodup (c := c0) hr 1 (ms'.length - 2)) x
  -- membership gives ownership
  have own_c : x ∈ copiesV Pt R r c0 lits → owns (slotOf Pt R x.var).1 (slotOf Pt R x.var).2
      (c0, r, lits) = true := by
    intro hx
    obtain ⟨v, q, h1, h2, h3⟩ := mem_copiesV_var lits c0 x.var (List.mem_map_of_mem hx)
    rw [h3, slotOf_wVal (by omega) hr]
    simp [owns] <;> omega
  have own_z : x ∈ zlist (zpV R c0 r) (znV R c0 r) 1 (ms'.length - 2) →
      owns (slotOf Pt R x.var).1 (slotOf Pt R x.var).2 (c0, r, lits) = true := by
    intro hx
    obtain ⟨i, h1, h2, h3⟩ := mem_zlist hx
    have hv : x.var = zVal R (c0 + i) r := by
      rcases h3 with h3 | h3 <;> rw [h3] <;> rfl
    rw [hv, slotOf_zVal hr]
    simp [owns] <;> omega
  have not_both : x ∈ copiesV Pt R r c0 lits → x ∉ zlist (zpV R c0 r) (znV R c0 r) 1
      (ms'.length - 2) := by
    intro hx hz'
    obtain ⟨v, q, _, _, h3⟩ := mem_copiesV_var lits c0 x.var (List.mem_map_of_mem hx)
    obtain ⟨i, _, _, h4⟩ := mem_zlist hz'
    have hv : x.var = zVal R (c0 + i) r := by
      rcases h4 with h4 | h4 <;> rw [h4] <;> rfl
    exact wVal_ne_zVal Pt R v q r (c0 + i) r (h3.symm.trans hv)
  by_cases hc : x ∈ copiesV Pt R r c0 lits
  · have h0 : (zlist (zpV R c0 r) (znV R c0 r) 1 (ms'.length - 2)).count x = 0 :=
      List.count_eq_zero.mpr (not_both hc)
    rw [own_c hc, h0]
    simpa using hcop
  · have h0 : (copiesV Pt R r c0 lits).count x = 0 := List.count_eq_zero.mpr hc
    rw [h0, Nat.zero_add]
    by_cases hzx : x ∈ zlist (zpV R c0 r) (znV R c0 r) 1 (ms'.length - 2)
    · rw [own_z hzx]; simpa using hz
    · rw [List.count_eq_zero.mpr hzx]; exact Nat.zero_le _

theorem gadgets_count {Pt R N : Nat} {σ : Nat → Bool} {L : List Entry}
    (hWF : WF Pt R N σ L) (x : Literal) : (L.flatMap (gadgetVal Pt R)).flatten.count x ≤ 1 := by
  rw [flatten_flatMap, List.count_flatMap]
  exact Nat.le_trans (sum_le_countP L _ _ (fun e he => gadget_count hWF he x))
    (hWF.unique _ _)

theorem mem_copiesV_neg {Pt R r : Nat} {x : Literal} :
    ∀ (lits : Clause) (p : Nat), x ∈ copiesV Pt R r p lits → x.positive = false
  | [], _, h => by simp [copiesV] at h
  | l :: ls, p, h => by
    simp only [copiesV, List.mem_cons] at h
    rcases h with h | h
    · rw [h]
    · exact mem_copiesV_neg ls (p + 1) h

theorem gadgets_mem {Pt R N : Nat} {σ : Nat → Bool} {L : List Entry} (hWF : WF Pt R N σ L)
    {x : Literal} (hx : x ∈ (L.flatMap (gadgetVal Pt R)).flatten) :
    x.positive = false ∨ x.var % 2 = 1 := by
  rw [flatten_flatMap, List.mem_flatMap] at hx
  obtain ⟨⟨c0, r, lits⟩, he, hx⟩ := hx
  have hlen := hWF.len _ he
  simp only at hlen
  obtain ⟨m0, ms', hms, _⟩ := exists_copies_cons Pt R r c0 hlen
  have hgad : gadgetVal Pt R (c0, r, lits) = chainFrom (zpV R c0 r) (znV R c0 r) m0 ms' 1 := by
    simp only [gadgetVal, hms, gadget]
  rw [hgad] at hx
  have hpos := List.count_pos_iff.mpr hx
  rw [count_chainFrom, ← hms] at hpos
  by_cases hc : x ∈ copiesV Pt R r c0 lits
  · left
    exact mem_copiesV_neg lits c0 hc
  · right
    have hz : x ∈ zlist (zpV R c0 r) (znV R c0 r) 1 (ms'.length - 2) := by
      rw [List.count_eq_zero.mpr hc, Nat.zero_add] at hpos
      exact List.count_pos_iff.mp hpos
    obtain ⟨i, _, _, h3⟩ := mem_zlist hz
    rcases h3 with h3 | h3 <;> rw [h3] <;> exact zVal_mod_two _ _ _

/-! ### The cycles -/

theorem succ_mod_inj {Pt p p' : Nat} (hp : p < Pt) (hp' : p' < Pt)
    (h : (p + 1) % Pt = (p' + 1) % Pt) : p = p' := by
  by_cases h1 : p + 1 < Pt <;> by_cases h2 : p' + 1 < Pt
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, show p' + 1 = Pt by omega, Nat.mod_self] at h; omega
  · rw [Nat.mod_eq_of_lt h2, show p + 1 = Pt by omega, Nat.mod_self] at h; omega
  · omega

theorem nextSlot_inj {Pt R p r p' r' : Nat} (hp : p < Pt) (hp' : p' < Pt) (hr : r < R)
    (hr' : r' < R) (h : nextSlot Pt R p r = nextSlot Pt R p' r') : p = p' ∧ r = r' := by
  unfold nextSlot at h
  split at h <;> split at h
  · simp only [Prod.mk.injEq] at h; omega
  · simp only [Prod.mk.injEq] at h; omega
  · simp only [Prod.mk.injEq] at h; omega
  · simp only [Prod.mk.injEq] at h
    exact ⟨succ_mod_inj hp hp' h.1, by omega⟩

theorem cycle_mem_unique {Pt R : Nat} (σ : Nat → Bool) (hR : 2 ≤ R) {x : Literal}
    {v p r v' p' r' : Nat} (hp : p < Pt) (hr : r < R) (hp' : p' < Pt) (hr' : r' < R)
    (h : x ∈ cycleClause Pt R σ v p r) (h' : x ∈ cycleClause Pt R σ v' p' r') :
    v = v' ∧ p = p' ∧ r = r' := by
  obtain ⟨n1, n2⟩ := nextSlot_lt (Pt := Pt) (R := R) (p := p) (r := r) hp (by omega)
  obtain ⟨n1', n2'⟩ := nextSlot_lt (Pt := Pt) (R := R) (p := p') (r := r') hp' (by omega)
  simp only [cycleClause, List.mem_cons, List.not_mem_nil, or_false] at h h'
  rcases h with h | h <;> rcases h' with h' | h' <;> rw [h] at h' <;>
    simp only [Literal.mk.injEq] at h'
  · exact wVal_inj hp hp' hr hr' h'.1
  · exfalso
    obtain ⟨_, e1, _⟩ := wVal_inj hp n1' hr n2' h'.1
    rw [e1] at h'
    cases hs : σ (nextSlot Pt R p' r').1 <;> simp [hs] at h'
  · exfalso
    obtain ⟨_, e1, _⟩ := wVal_inj n1 hp' n2 hr' h'.1
    rw [← e1] at h'
    cases hs : σ (nextSlot Pt R p r).1 <;> simp [hs] at h'
  · obtain ⟨e0, e1, e2⟩ := wVal_inj n1 n1' n2 n2' h'.1
    have := nextSlot_inj hp hp' hr hr' (Prod.ext e1 e2)
    exact ⟨e0, this⟩

theorem cycleClause_count {Pt R : Nat} (σ : Nat → Bool) (hR : 2 ≤ R) {v p r : Nat}
    (hp : p < Pt) (hr : r < R) (x : Literal) : (cycleClause Pt R σ v p r).count x ≤ 1 := by
  apply count_le_one_of_nodup _ x
  exact nodup_of_map _ (cycle_shape σ hR hp hr).2

theorem cycles_flatten (N Pt R : Nat) (σ : Nat → Bool) :
    (cyclesVal N Pt R σ).flatten = (List.range N).reverse.flatMap (fun v =>
      (List.range Pt).flatMap (fun p => (List.range R).reverse.flatMap (fun r =>
        cycleClause Pt R σ v p r))) := by
  simp only [cyclesVal, flatten_flatMap, flatten_map]

theorem cycles_count {N Pt R : Nat} (σ : Nat → Bool) (hR : 2 ≤ R) (x : Literal) :
    (cyclesVal N Pt R σ).flatten.count x ≤ 1 := by
  rw [cycles_flatten]
  apply count_flatMap_le_one (nodup_reverse_range N)
  · intro v _
    apply count_flatMap_le_one List.nodup_range
    · intro p hp
      simp only [List.mem_range] at hp
      apply count_flatMap_le_one (nodup_reverse_range R)
      · intro r hr
        simp only [List.mem_reverse, List.mem_range] at hr
        exact cycleClause_count σ hR hp hr x
      · intro r hr r' hr' h h'
        simp only [List.mem_reverse, List.mem_range] at hr hr'
        exact (cycle_mem_unique σ hR hp hr hp hr' h h').2.2
    · intro p hp p' hp' h h'
      simp only [List.mem_range, List.mem_flatMap, List.mem_reverse] at hp hp' h h'
      obtain ⟨r, hr, h⟩ := h
      obtain ⟨r', hr', h'⟩ := h'
      exact (cycle_mem_unique σ hR hp hr hp' hr' h h').2.1
  · intro v _ v' _ h h'
    simp only [List.mem_range, List.mem_flatMap, List.mem_reverse] at h h'
    obtain ⟨p, hp, r, hr, h⟩ := h
    obtain ⟨p', hp', r', hr', h'⟩ := h'
    exact (cycle_mem_unique σ hR hp hr hp' hr' h h').1

theorem cycles_mem {N Pt R : Nat} {σ : Nat → Bool} (x : Literal)
    (hx : x ∈ (cyclesVal N Pt R σ).flatten) : x.var % 2 = 0 := by
  rw [cycles_flatten] at hx
  simp only [List.mem_flatMap, List.mem_reverse, List.mem_range] at hx
  obtain ⟨v, _, p, _, r, _, hx⟩ := hx
  simp only [cycleClause, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx <;> rw [hx] <;> exact wVal_mod_two _ _ _ _ _

/-! ### Occurrence filters as counts -/

theorem beq_lit (w v : Nat) (s : Bool) : w.beq v = ((⟨w, s⟩ : Literal) == ⟨v, s⟩) := by
  cases h : w.beq v
  · have := Nat.ne_of_beq_eq_false h
    simp [this]
  · have := Nat.eq_of_beq_eq_true h
    subst this
    simp

theorem filter_pos_count (l : List Literal) (v : Nat) :
    (l.filter fun x => x.positive && Nat.beq x.var v).length = l.count ⟨v, true⟩ := by
  rw [List.count_eq_countP, List.countP_eq_length_filter]
  congr 2
  funext x
  rcases x with ⟨w, s⟩
  cases s
  · simp
  · simpa using beq_lit w v true

theorem filter_neg_count (l : List Literal) (v : Nat) :
    (l.filter fun x => !x.positive && Nat.beq x.var v).length = l.count ⟨v, false⟩ := by
  rw [List.count_eq_countP, List.countP_eq_length_filter]
  congr 2
  funext x
  rcases x with ⟨w, s⟩
  cases s
  · simpa using beq_lit w v false
  · simp

/-! ### Occurrences in the output -/

theorem output_counts {Pt R N : Nat} {σ : Nat → Bool} {L : List Entry}
    (hWF : WF Pt R N σ L) (hR : 2 ≤ R) (v : Nat) :
    (output Pt R N σ L).flatten.count ⟨v, true⟩ ≤ 1 ∧
      (output Pt R N σ L).flatten.count ⟨v, false⟩ ≤ 2 := by
  have hsplit : ∀ x, (output Pt R N σ L).flatten.count x =
      (L.flatMap (gadgetVal Pt R)).flatten.count x + (cyclesVal N Pt R σ).flatten.count x := by
    intro x
    simp only [output, List.flatten_append, List.count_append]
  constructor
  · rw [hsplit]
    by_cases hv : v % 2 = 0
    · have : (L.flatMap (gadgetVal Pt R)).flatten.count ⟨v, true⟩ = 0 := by
        apply List.count_eq_zero.mpr
        intro hx
        rcases gadgets_mem hWF hx with h | h
        · simp at h
        · simp at h; omega
      rw [this]
      exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (cycles_count σ hR _)
    · have : (cyclesVal N Pt R σ).flatten.count ⟨v, true⟩ = 0 := by
        apply List.count_eq_zero.mpr
        intro hx
        have := cycles_mem _ hx
        simp at this; omega
      rw [this, Nat.add_zero]
      exact gadgets_count hWF _
  · rw [hsplit]
    have := gadgets_count hWF ⟨v, false⟩
    have := cycles_count (N := N) (Pt := Pt) σ hR ⟨v, false⟩
    omega

end Complexity.Restricted
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Restricted/LeScan.lean` (module `CobhamLean.Vendor.Complexity.Restricted.LeScan`). Core-only source: compatibility preamble. 3 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Restricted/LeScan.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Counting repeated literals on a stack

`pass2` reads the literal codes on register `rL` one at a time; for each literal it scans the
remaining codes and fails if the same literal occurs again (for a positive literal) or occurs
twice more (for a negative literal). It accepts exactly when every positive literal occurs at
most once and every negative literal at most twice in the list, within a cubic number of
instructions.
-/

@[expose] public section

namespace Complexity.Restricted

open StackTableauProgram (Command Exec)
open StackMachine (Registers set)
open Complexity.SAT

/-! ### Comparing one literal -/

def onMatch : Bool → Command 23
  | true => .stop false
  | false => .branch rF (.push rF true) (.stop false) (.stop false)

def matchStep (s s' : Bool) : Command 23 :=
  if s = s' then .ifThenElse (eqU rA rB rT1 rT2 rS) (onMatch s) (.stop true) else .stop true

def flagReg (flag : Bool) : Word := if flag then [true] else []

/-- `none`: the scan fails; `some flag'`: the scan continues with the flag `flag'`. -/
def matchModel (s s' : Bool) (a b : Nat) (flag : Bool) : Option Bool :=
  if s = s' ∧ a = b then (if s then none else if flag then none else some true) else some flag

theorem matchStep_spec (s s' : Bool) (a b : Nat) (flag : Bool) (r : Regs)
    (hA : r rA = List.replicate a true) (hB : r rB = List.replicate b true)
    (hT1 : r rT1 = []) (hT2 : r rT2 = []) (hS : r rS = []) (hF : r rF = flagReg flag) :
    ∃ t r', Exec (matchStep s s') r t ((matchModel s s' a b flag).isSome, r') ∧
      t ≤ 10 * (a + b) + 34 ∧
      ∀ flag', matchModel s s' a b flag = some flag' →
        r' rF = flagReg flag' ∧ ∀ j, j ≠ rF → r' j = r j := by
  by_cases hs : s = s'
  · subst hs
    have hm : matchStep s s = .ifThenElse (eqU rA rB rT1 rT2 rS) (onMatch s) (.stop true) := by
      simp [matchStep]
    rw [hm]
    obtain ⟨t0, r0, e0, ht0, hr0⟩ := eqU_spec rA rB rT1 rT2 rS (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r
      hT1 hT2 hS
    rw [hr0, hA, hB] at e0
    simp only [List.length_replicate] at e0 ht0
    rw [hA, hB] at ht0
    simp only [List.length_replicate] at ht0
    by_cases hab : a = b
    · rw [show decide (a = b) = true by simp [hab]] at e0
      cases s with
      | true =>
        refine ⟨t0 + 1, r, ?_, by omega, ?_⟩
        · have : matchModel true true a b flag = none := by simp [matchModel, hab]
          rw [this]
          exact Exec.ifTrue e0 (Exec.stop false r)
        · intro flag' h; simp [matchModel, hab] at h
      | false =>
        cases flag with
        | false =>
          have hF' : r rF = [] := by simpa [flagReg] using hF
          refine ⟨t0 + (2 + 1), set r rF [true], ?_, by omega, ?_⟩
          · have : matchModel false false a b false = some true := by simp [matchModel, hab]
            rw [this]
            have hp := Exec.push (k := 23) rF true r
            rw [hF'] at hp
            exact Exec.ifTrue e0 (Exec.branchEmpty hF' hp)
          · intro flag' h
            simp [matchModel, hab] at h
            subst h
            refine ⟨by simp [flagReg], fun j hj => StackMachine.set_other _ hj _⟩
        | true =>
          have hF' : r rF = true :: [] := by simpa [flagReg] using hF
          refine ⟨t0 + (1 + 1), r, ?_, by omega, ?_⟩
          · have : matchModel false false a b true = none := by simp [matchModel, hab]
            rw [this]
            exact Exec.ifTrue e0 (Exec.branchOne hF' (Exec.stop false r))
          · intro flag' h; simp [matchModel, hab] at h
    · rw [show decide (a = b) = false by simp [hab]] at e0
      refine ⟨t0 + 1, r, ?_, by omega, ?_⟩
      · have : matchModel s s a b flag = some flag := by simp [matchModel, hab]
        rw [this]
        exact Exec.ifFalse e0 (Exec.stop true r)
      · intro flag' h
        simp [matchModel, hab] at h
        subst h
        exact ⟨hF, fun _ _ => rfl⟩
  · have hm : matchStep s s' = .stop true := by simp [matchStep, hs]
    rw [hm]
    refine ⟨1, r, ?_, by omega, ?_⟩
    · have : matchModel s s' a b flag = some flag := by simp [matchModel, hs]
      rw [this]
      exact Exec.stop true r
    · intro flag' h
      simp [matchModel, hs] at h
      subst h
      exact ⟨hF, fun _ _ => rfl⟩

/-! ### Scanning the remaining literals -/

def litStep (s s' : Bool) : Command 23 :=
  .seq (.pop rL2) (.seq (readUnaryC rL2 rB rG) (.seq (matchStep s s')
    (.seq (.clear rB) (.push rG3 true))))

def scanBody (s : Bool) : Command 23 :=
  .branch rL2 (.stop true) (litStep s false) (litStep s true)

def scan (s : Bool) : Command 23 := .seq (.push rG3 true) (.repeat rG3 (scanBody s))

def scanModel (s : Bool) (a : Nat) : Bool → List Literal → Bool
  | _, [] => true
  | flag, l :: ls =>
    match matchModel s l.positive a l.var flag with
    | none => false
    | some flag' => scanModel s a flag' ls

theorem scanBody_writes (s : Bool) : ∀ j : Fin 24, j ∉ [rL2, rB, rG, rG3, rF, rT1, rT2] →
    writes (scanBody s) j = false := by
  cases s <;> decide

/-- The registers of the scan loop, apart from the literal codes, the variable and the flag. -/
structure ScanRegs (r : Regs) : Prop where
  b : r rB = []
  t1 : r rT1 = []
  t2 : r rT2 = []
  s : r rS = []
  g : r rG = []

theorem litStep_spec (s s' : Bool) (a v n : Nat) (flag : Bool) (b : Bool) (rest : Word)
    (r : Regs) (hL2 : r rL2 = b :: (writeNat v ++ rest)) (hG3 : r rG3 = [])
    (hA : r rA = List.replicate a true) (ha : a ≤ n) (hlen : v + 1 + rest.length ≤ n)
    (hr : ScanRegs r) (hF : r rF = flagReg flag) :
    ∃ t r', Exec (litStep s s') r t ((matchModel s s' a v flag).isSome, r') ∧
      t ≤ 40 * n + 58 ∧
      ∀ flag', matchModel s s' a v flag = some flag' →
        r' rL2 = rest ∧ r' rG3 = [true] ∧ r' rA = List.replicate a true ∧ ScanRegs r' ∧
          r' rF = flagReg flag' := by
  let r₁ := set r rL2 (writeNat v ++ rest)
  have e1 : Exec (.pop rL2) r 2 (true, r₁) := by
    have := Exec.pop (k := 23) rL2 r; rwa [hL2] at this
  obtain ⟨t2, r₂, e2, ht2, h2l, h2b, h2g, fr2⟩ := readUnaryC_spec rL2 rB rG (by decide)
    (by decide) (by decide) r₁ (by simp +decide [r₁, hr.g])
  have e1l : r₁ rL2 = writeNat v ++ rest := by simp [r₁]
  have e1b : r₁ rB = [] := by simp +decide [r₁, hr.b]
  rw [e1l, e1b, unaryModel_writeNat] at e2 h2l h2b
  rw [e1l] at ht2
  simp only [List.append_nil] at h2l h2b
  have f2 : ∀ j : Fin 24, j ≠ rL2 → j ≠ rB → j ≠ rG → r₂ j = r j := by
    intro j h1 h2 h3
    rw [fr2 j h1 h2 h3]
    simp [r₁, StackMachine.set_other _ h1]
  obtain ⟨t3, r₃, e3, ht3, h3⟩ := matchStep_spec s s' a v flag r₂
    (by rw [f2 rA (by decide) (by decide) (by decide)]; exact hA) h2b
    (by rw [f2 rT1 (by decide) (by decide) (by decide)]; exact hr.t1)
    (by rw [f2 rT2 (by decide) (by decide) (by decide)]; exact hr.t2)
    (by rw [f2 rS (by decide) (by decide) (by decide)]; exact hr.s)
    (by rw [f2 rF (by decide) (by decide) (by decide)]; exact hF)
  simp only [List.length_append, SATBounds.writeNat_length] at ht2
  cases hm : matchModel s s' a v flag with
  | none =>
    rw [hm] at e3
    refine ⟨2 + (t2 + t3), r₃, ?_, by omega, ?_⟩
    · exact Exec.seq e1 (Exec.seq e2 (Exec.seqFailure (second :=
        Command.seq (.clear rB) (.push rG3 true)) e3))
    · intro flag' h; simp at h
  | some flag' =>
    rw [hm] at e3
    obtain ⟨h3f, f3⟩ := h3 flag' hm
    let r₄ := set r₃ rB []
    have e4 : Exec (.clear rB) r₃ (v + 2) (true, r₄) := by
      have := Exec.clear (k := 23) rB r₃
      rwa [f3 rB (by decide), h2b, List.length_replicate] at this
    have g3 : r₄ rG3 = [] := by
      simp only [r₄]
      rw [StackMachine.set_other _ (by decide), f3 rG3 (by decide),
        f2 rG3 (by decide) (by decide) (by decide), hG3]
    let r₅ := set r₄ rG3 [true]
    have e5 : Exec (.push rG3 true) r₄ 2 (true, r₅) := by
      have := Exec.push (k := 23) rG3 true r₄; rwa [g3] at this
    have f5 : ∀ j : Fin 24, j ≠ rL2 → j ≠ rB → j ≠ rG → j ≠ rG3 → j ≠ rF → r₅ j = r j := by
      intro j h1 h2 h3 h4 h5
      simp only [r₅, r₄]
      rw [StackMachine.set_other _ h4, StackMachine.set_other _ h2, f3 j h5, f2 j h1 h2 h3]
    refine ⟨2 + (t2 + (t3 + (v + 2 + 2))), r₅, ?_, by omega, ?_⟩
    · exact Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq e4 e5)))
    · intro flag'' h
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨?_, by simp [r₅], ?_, ⟨by simp +decide [r₅, r₄], ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only [r₅, r₄]
        rw [StackMachine.set_other _ (by decide), StackMachine.set_other _ (by decide),
          f3 rL2 (by decide), h2l]
      · rw [f5 rA (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hA
      · rw [f5 rT1 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hr.t1
      · rw [f5 rT2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hr.t2
      · rw [f5 rS (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hr.s
      · simp only [r₅, r₄]
        rw [StackMachine.set_other _ (by decide), StackMachine.set_other _ (by decide),
          f3 rG (by decide), h2g]
      · simp only [r₅, r₄]
        rw [StackMachine.set_other _ (by decide), StackMachine.set_other _ (by decide), h3f]

theorem scanLoop_spec (s : Bool) (a n : Nat) : ∀ (ls : List Literal) (flag : Bool) (r : Regs),
    r rL2 = writeValues encodeLiteral ls → r rG3 = [true] → r rA = List.replicate a true →
    a ≤ n → (r rL2).length ≤ n → ScanRegs r → r rF = flagReg flag →
    ∃ t r', Exec (.repeat rG3 (scanBody s)) r t (scanModel s a flag ls, r') ∧
      t ≤ ls.length * (40 * n + 60) + 5 ∧
      (scanModel s a flag ls = true →
        (r' rF).length ≤ 1 ∧ r' rL2 = [] ∧ r' rG3 = [] ∧ ScanRegs r' ∧
          r' rA = List.replicate a true) := by
  intro ls
  induction ls with
  | nil =>
    intro flag r hL2 hG3 hA _ _ hr hF
    let r₀ := set r rG3 []
    have hb : Exec (scanBody s) r₀ 2 (true, r₀) :=
      Exec.branchEmpty (by simp +decide [r₀, hL2, writeValues]) (Exec.stop _ _)
    have hd : Exec (.repeat rG3 (scanBody s)) r₀ 2 (true, r₀) :=
      Exec.repeatDone (by simp [r₀])
    refine ⟨2 + 2 + 1, r₀, Exec.repeatNext hG3 hb hd, by simp, ?_⟩
    intro _
    refine ⟨?_, by simp +decide [r₀, hL2, writeValues], by simp [r₀],
      ⟨by simp +decide [r₀, hr.b], by simp +decide [r₀, hr.t1], by simp +decide [r₀, hr.t2],
        by simp +decide [r₀, hr.s], by simp +decide [r₀, hr.g]⟩, by simp +decide [r₀, hA]⟩
    simp +decide [r₀, hF, flagReg]
    cases flag <;> simp
  | cons l ls ih =>
    intro flag r hL2 hG3 hA ha hn hr hF
    let r₀ := set r rG3 []
    have hL2' : r₀ rL2 = l.positive :: (writeNat l.var ++ writeValues encodeLiteral ls) := by
      simp +decide [r₀, hL2, writeValues, encodeLiteral]
    have hlen : l.var + 1 + (writeValues encodeLiteral ls).length ≤ n := by
      rw [hL2] at hn
      simp only [writeValues, List.length_append, SATBounds.encodeLiteral_length] at hn
      omega
    obtain ⟨t1, r₁, e1, ht1, h1⟩ := litStep_spec s l.positive a l.var n flag l.positive
      (writeValues encodeLiteral ls) r₀ hL2' (by simp [r₀]) (by simp +decide [r₀, hA]) ha hlen
      ⟨by simp +decide [r₀, hr.b], by simp +decide [r₀, hr.t1], by simp +decide [r₀, hr.t2],
        by simp +decide [r₀, hr.s], by simp +decide [r₀, hr.g]⟩ (by simp +decide [r₀, hF])
    have hbody : ∀ {res : Bool × Regs} {t : Nat}, Exec (litStep s l.positive) r₀ t res →
        Exec (scanBody s) r₀ (t + 1) res := by
      intro res t h
      cases hp : l.positive
      · rw [hp] at hL2' h
        exact Exec.branchZero hL2' h
      · rw [hp] at hL2' h
        exact Exec.branchOne hL2' h
    have hls : ls.length * 2 ≤ n := by
      have := writeValues_length_le_two ls
      omega
    cases hm : matchModel s l.positive a l.var flag with
    | none =>
      rw [hm] at e1
      refine ⟨t1 + 1 + 1, r₁, ?_, ?_, ?_⟩
      · have : scanModel s a flag (l :: ls) = false := by simp [scanModel, hm]
        rw [this]
        exact Exec.repeatFailure hG3 (hbody e1)
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · intro h; simp [scanModel, hm] at h
    | some flag' =>
      rw [hm] at e1
      obtain ⟨g1, g2, g3, g4, g5⟩ := h1 flag' hm
      obtain ⟨t2, r₂, e2, ht2, h2⟩ := ih flag' r₁ g1 g2 g3 ha
        (by rw [g1] <;> omega) g4 g5
      have hsm : scanModel s a flag (l :: ls) = scanModel s a flag' ls := by
        simp [scanModel, hm]
      refine ⟨t1 + 1 + t2 + 1, r₂, ?_, ?_, ?_⟩
      · rw [hsm]
        exact Exec.repeatNext hG3 (hbody e1) e2
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · rw [hsm]; exact h2



/-! ### The outer loop -/

def outerStep (s : Bool) : Command 23 :=
  .seq (.pop rL) (.seq (readUnaryC rL rA rG) (.seq (.copy rL rL2 rS) (.seq (scan s)
    (.seq (.clear rF) (.seq (.clear rA) (.push rG2 true))))))

def outerBody : Command 23 := .branch rL (.stop true) (outerStep false) (outerStep true)

def outerModel : List Literal → Bool
  | [] => true
  | l :: ls => scanModel l.positive l.var false ls && outerModel ls

theorem scan_writes (s : Bool) : ∀ j : Fin 24, j ∉ [rL2, rB, rG, rG3, rF, rT1, rT2] →
    writes (scan s) j = false := by
  cases s <;> decide

/-- The work registers of the outer loop are empty. -/
structure PRegs (r : Regs) : Prop where
  a : r rA = []
  sr : ScanRegs r
  f : r rF = []
  l2 : r rL2 = []
  g3 : r rG3 = []

theorem outerStep_spec (n : Nat) (l : Literal) (ls : List Literal) (r : Regs)
    (hL : r rL = l.positive :: (writeNat l.var ++ writeValues encodeLiteral ls))
    (hn : (r rL).length ≤ n) (hG2 : r rG2 = []) (hp : PRegs r) :
    ∃ t r', Exec (outerStep l.positive) r t (scanModel l.positive l.var false ls, r') ∧
      t ≤ 80 * (n + 1) ^ 2 - 2 ∧
      (scanModel l.positive l.var false ls = true →
        r' rL = writeValues encodeLiteral ls ∧ r' rG2 = [true] ∧ PRegs r') := by
  have hlen : l.var + 1 + (writeValues encodeLiteral ls).length + 1 ≤ n := by
    rw [hL] at hn
    simp only [List.length_cons, List.length_append, SATBounds.writeNat_length] at hn
    omega
  have hls : ls.length * 2 ≤ n := by
    have := writeValues_length_le_two ls
    omega
  let r₁ := set r rL (writeNat l.var ++ (writeValues encodeLiteral ls))
  have e1 : Exec (.pop rL) r 2 (true, r₁) := by
    have := Exec.pop (k := 23) rL r; rwa [hL] at this
  obtain ⟨t2, r₂, e2, ht2, h2l, h2a, h2g, fr2⟩ := readUnaryC_spec rL rA rG (by decide)
    (by decide) (by decide) r₁ (by simp +decide [r₁, hp.sr.g])
  have e1l : r₁ rL = writeNat l.var ++ (writeValues encodeLiteral ls) := by simp [r₁]
  have e1a : r₁ rA = [] := by simp +decide [r₁, hp.a]
  rw [e1l, e1a, unaryModel_writeNat] at e2 h2l h2a
  rw [e1l] at ht2
  simp only [List.append_nil] at h2l h2a
  simp only [List.length_append, SATBounds.writeNat_length] at ht2
  have f2 : ∀ j : Fin 24, j ≠ rL → j ≠ rA → j ≠ rG → r₂ j = r j := by
    intro j h1 h2 h3
    rw [fr2 j h1 h2 h3]
    simp [r₁, StackMachine.set_other _ h1]
  let r₃ := set r₂ rL2 (writeValues encodeLiteral ls)
  have e3 : Exec (.copy rL rL2 rS) r₂ (0 + 5 * (writeValues encodeLiteral ls).length + 6) (true, r₃) := by
    have := Exec.copy (k := 23) (r := r₂) (src := rL) (dst := rL2) (scratch := rS)
      (by decide) (by decide) (by decide)
      (by rw [f2 rS (by decide) (by decide) (by decide)]; exact hp.sr.s)
    rwa [f2 rL2 (by decide) (by decide) (by decide), hp.l2, h2l] at this
  have f3 : ∀ j : Fin 24, j ≠ rL → j ≠ rA → j ≠ rG → j ≠ rL2 → r₃ j = r j := by
    intro j h1 h2 h3 h4
    simp only [r₃]
    rw [StackMachine.set_other _ h4, f2 j h1 h2 h3]
  let r₄ := set r₃ rG3 [true]
  have e4 : Exec (.push rG3 true) r₃ 2 (true, r₄) := by
    have := Exec.push (k := 23) rG3 true r₃
    rwa [f3 rG3 (by decide) (by decide) (by decide) (by decide), hp.g3] at this
  have f4 : ∀ j : Fin 24, j ≠ rL → j ≠ rA → j ≠ rG → j ≠ rL2 → j ≠ rG3 → r₄ j = r j := by
    intro j h1 h2 h3 h4 h5
    simp only [r₄]
    rw [StackMachine.set_other _ h5, f3 j h1 h2 h3 h4]
  obtain ⟨t5, r₅, e5, ht5, h5⟩ := scanLoop_spec l.positive l.var n ls false r₄
    (by simp +decide [r₄, r₃]) (by simp [r₄])
    (by simp only [r₄, r₃]; rw [StackMachine.set_other _ (by decide),
      StackMachine.set_other _ (by decide), h2a])
    (by omega) (by simp +decide [r₄, r₃]; omega)
    ⟨by rw [f4 rB (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hp.sr.b,
      by rw [f4 rT1 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hp.sr.t1,
      by rw [f4 rT2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hp.sr.t2,
      by rw [f4 rS (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hp.sr.s,
      by simp only [r₄, r₃]; rw [StackMachine.set_other _ (by decide),
        StackMachine.set_other _ (by decide), h2g]⟩
    (by rw [f4 rF (by decide) (by decide) (by decide) (by decide) (by decide), hp.f]; rfl)
  have escan : Exec (scan l.positive) r₃ (2 + t5) (scanModel l.positive l.var false ls, r₅) :=
    Exec.seq e4 e5
  have hmul := Nat.mul_le_mul_right (40 * n + 60) (show ls.length ≤ n by omega)
  have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by
    rw [Nat.pow_two]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  have hmul' : n * (40 * n + 60) = 40 * (n * n) + 60 * n := by
    simp only [Nat.mul_add, Nat.mul_left_comm n 40 n, Nat.mul_comm n 60]
  cases hs : scanModel l.positive l.var false ls with
  | false =>
    rw [hs] at escan
    refine ⟨2 + (t2 + ((0 + 5 * (writeValues encodeLiteral ls).length + 6) + (2 + t5))), r₅, ?_, ?_, ?_⟩
    · exact Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seqFailure (second :=
        Command.seq (.clear rF) (.seq (.clear rA) (.push rG2 true))) escan)))
    · rw [hsq] <;> omega
    · intro h; cases h
  | true =>
    rw [hs] at escan
    obtain ⟨g1, g2, g3, g4, g5⟩ := h5 hs
    have fr5 : ∀ j : Fin 24, j ∉ [rL2, rB, rG, rG3, rF, rT1, rT2] → r₅ j = r₃ j :=
      fun j hj => exec_frame' escan j (scan_writes l.positive j hj)
    let r₆ := set r₅ rF []
    have e6 : Exec (.clear rF) r₅ ((r₅ rF).length + 2) (true, r₆) := Exec.clear rF r₅
    let r₇ := set r₆ rA []
    have e7 : Exec (.clear rA) r₆ (l.var + 2) (true, r₇) := by
      have := Exec.clear (k := 23) rA r₆
      rwa [show r₆ rA = List.replicate l.var true by simp +decide [r₆, g5],
        List.length_replicate] at this
    have g7 : r₇ rG2 = [] := by
      simp only [r₇, r₆]
      rw [StackMachine.set_other _ (by decide), StackMachine.set_other _ (by decide),
        fr5 rG2 (by decide), f3 rG2 (by decide) (by decide) (by decide) (by decide), hG2]
    let r₈ := set r₇ rG2 [true]
    have e8 : Exec (.push rG2 true) r₇ 2 (true, r₈) := by
      have := Exec.push (k := 23) rG2 true r₇; rwa [g7] at this
    refine ⟨2 + (t2 + ((0 + 5 * (writeValues encodeLiteral ls).length + 6) + ((2 + t5) +
      ((r₅ rF).length + 2 + (l.var + 2 + 2))))), r₈, ?_, ?_, ?_⟩
    · exact Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq escan (Exec.seq e6
        (Exec.seq e7 e8)))))
    · rw [hsq] <;> omega
    · intro _
      refine ⟨?_, by simp [r₈], ⟨by simp +decide [r₈, r₇], ⟨?_, ?_, ?_, ?_, ?_⟩,
        by simp +decide [r₈, r₇, r₆], ?_, ?_⟩⟩
      · simp only [r₈, r₇, r₆]
        rw [StackMachine.set_other _ (by decide), StackMachine.set_other _ (by decide),
          StackMachine.set_other _ (by decide), fr5 rL (by decide)]
        simp only [r₃]
        rw [StackMachine.set_other _ (by decide), h2l]
      all_goals simp only [r₈, r₇, r₆]
      all_goals rw [StackMachine.set_other _ (by decide), StackMachine.set_other _ (by decide),
          StackMachine.set_other _ (by decide)]
      · exact g4.b
      · exact g4.t1
      · exact g4.t2
      · exact g4.s
      · exact g4.g
      · exact g2
      · exact g3

theorem outerLoop_spec (n : Nat) : ∀ (lits : List Literal) (r : Regs),
    r rL = writeValues encodeLiteral lits → (r rL).length ≤ n → r rG2 = [true] → PRegs r →
    ∃ t r', Exec (.repeat rG2 outerBody) r t (outerModel lits, r') ∧
      t ≤ lits.length * (80 * (n + 1) ^ 2) + 5 := by
  intro lits
  induction lits with
  | nil =>
    intro r hL _ hG2 _
    let r₀ := set r rG2 []
    have hb : Exec outerBody r₀ 2 (true, r₀) :=
      Exec.branchEmpty (by simp +decide [r₀, hL, writeValues]) (Exec.stop _ _)
    exact ⟨2 + 2 + 1, r₀, Exec.repeatNext hG2 hb (Exec.repeatDone (by simp [r₀])), by simp⟩
  | cons l ls ih =>
    intro r hL hn hG2 hp
    let r₀ := set r rG2 []
    have hL0 : r₀ rL = l.positive :: (writeNat l.var ++ writeValues encodeLiteral ls) := by
      simp +decide [r₀, hL, writeValues, encodeLiteral]
    have hn0 : (r₀ rL).length ≤ n := by simp +decide [r₀]; exact hn
    obtain ⟨t1, r₁, e1, ht1, h1⟩ := outerStep_spec n l ls r₀ hL0 hn0 (by simp [r₀])
      ⟨by simp +decide [r₀, hp.a], ⟨by simp +decide [r₀, hp.sr.b], by simp +decide [r₀, hp.sr.t1],
        by simp +decide [r₀, hp.sr.t2], by simp +decide [r₀, hp.sr.s],
        by simp +decide [r₀, hp.sr.g]⟩, by simp +decide [r₀, hp.f],
        by simp +decide [r₀, hp.l2], by simp +decide [r₀, hp.g3]⟩
    have hbody : ∀ {res : Bool × Regs} {t : Nat}, Exec (outerStep l.positive) r₀ t res →
        Exec outerBody r₀ (t + 1) res := by
      intro res t h
      cases hpos : l.positive
      · rw [hpos] at hL0 h
        exact Exec.branchZero hL0 h
      · rw [hpos] at hL0 h
        exact Exec.branchOne hL0 h
    have hpos2 : 2 ≤ 80 * (n + 1) ^ 2 := by
      have : 1 ≤ (n + 1) ^ 2 := Nat.pow_pos (by omega)
      omega
    cases hs : scanModel l.positive l.var false ls with
    | false =>
      rw [hs] at e1
      refine ⟨t1 + 1 + 1, r₁, ?_, ?_⟩
      · have : outerModel (l :: ls) = false := by simp [outerModel, hs]
        rw [this]
        exact Exec.repeatFailure hG2 (hbody e1)
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    | true =>
      rw [hs] at e1
      obtain ⟨g1, g2, g3⟩ := h1 hs
      have hls : (r₁ rL).length ≤ n := by
        rw [g1]
        rw [hL] at hn
        simp only [writeValues, List.length_append] at hn
        omega
      obtain ⟨t2, r₂, e2, ht2⟩ := ih r₁ g1 hls g2 g3
      refine ⟨t1 + 1 + t2 + 1, r₂, ?_, ?_⟩
      · have : outerModel (l :: ls) = outerModel ls := by simp [outerModel, hs]
        rw [this]
        exact Exec.repeatNext hG2 (hbody e1) e2
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

end Complexity.Restricted
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Restricted/LeMembership.lean` (module `CobhamLean.Vendor.Complexity.Restricted.LeMembership`). Core-only source: compatibility preamble. 1 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Restricted/LeMembership.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# (≤1,≤2)-SAT is in NP

`leCheck` extracts the literal occurrences of the input formula, checking that every clause
has two or three literals (`pass1`), and then checks the occurrence bounds (`pass2`). With the
3-SAT verifier this gives an NP verifier for (≤1,≤2)-SAT.
-/

@[expose] public section

namespace Complexity.Restricted

open StackTableauProgram (Command Exec)
open StackMachine (Registers set)
open Complexity.SAT

def pass2 : Command 23 := .seq (.push rG2 true) (.repeat rG2 outerBody)

def leCheck : Command 23 := .seq pass1 pass2

def leModel (x : Word) : Bool :=
  match pass1Model x with
  | none => false
  | some lits => outerModel lits

theorem leCheck_writes : ∀ j : Fin 24, j.val < 7 → writes leCheck j = false := by decide

theorem leCheck_spec (r : Regs) (hr : HighEmpty r) :
    ∃ t r', Exec leCheck r t (leModel (r rIn), r') ∧ t ≤ 160 * ((r rIn).length + 1) ^ 3 := by
  obtain ⟨t1, r₁, e1, ht1, h1⟩ := pass1_spec r hr
  have hcube : 1 ≤ ((r rIn).length + 1) ^ 3 := Nat.pow_pos (by omega)
  cases hp : pass1Model (r rIn) with
  | none =>
    rw [hp] at e1
    refine ⟨t1, r₁, ?_, by omega⟩
    have : leModel (r rIn) = false := by simp [leModel, hp]
    rw [this]
    exact Exec.seqFailure e1
  | some lits =>
    rw [hp] at e1
    obtain ⟨hL, ⟨hA, hG, hS, hT1, _⟩, hlen⟩ := h1 lits hp
    have fr1 : ∀ j : Fin 24, j ∉ [rW, rL, rA, rG, rR, rT1, rKC] → 7 ≤ j.val → r₁ j = [] := by
      intro j hj h7
      rw [exec_frame' e1 j (pass1_writes j hj)]
      exact hr j h7
    let r₂ := set r₁ rG2 [true]
    have e2 : Exec (.push rG2 true) r₁ 2 (true, r₂) := by
      have := Exec.push (k := 23) rG2 true r₁
      rwa [fr1 rG2 (by decide) (by decide)] at this
    obtain ⟨t3, r₃, e3, ht3⟩ := outerLoop_spec (r rIn).length lits r₂
      (by simp +decide [r₂, hL]) (by simp +decide [r₂]; exact hlen) (by simp [r₂])
      ⟨by simp +decide [r₂, hA],
        ⟨by simp +decide [r₂, fr1 rB (by decide) (by decide)],
          by simp +decide [r₂, hT1],
          by simp +decide [r₂, fr1 rT2 (by decide) (by decide)],
          by simp +decide [r₂, hS], by simp +decide [r₂, hG]⟩,
        by simp +decide [r₂, fr1 rF (by decide) (by decide)],
        by simp +decide [r₂, fr1 rL2 (by decide) (by decide)],
        by simp +decide [r₂, fr1 rG3 (by decide) (by decide)]⟩
    refine ⟨t1 + (2 + t3), r₃, ?_, ?_⟩
    · have : leModel (r rIn) = outerModel lits := by simp [leModel, hp]
      rw [this]
      exact Exec.seq e1 (Exec.seq e2 e3)
    · have hl2 := writeValues_length_le_two lits
      rw [← hL] at hl2
      have hm := Nat.mul_le_mul_right (80 * ((r rIn).length + 1) ^ 2)
        (show lits.length ≤ (r rIn).length + 1 by omega)
      have hc : ∀ q : Nat, q * (80 * q ^ 2) = 80 * q ^ 3 := by
        intro q
        rw [Nat.mul_left_comm, Nat.pow_succ q 2, Nat.mul_comm q]
      have := hc ((r rIn).length + 1)
      omega

/-! ### Semantics -/

theorem lit_beq (l : Literal) (a : Nat) (s : Bool) :
    (l == ⟨a, s⟩) = decide (s = l.positive ∧ a = l.var) := by
  rcases l with ⟨v, p⟩
  by_cases h1 : v = a <;> by_cases h2 : p = s
  · subst h1; subst h2; simp
  · have : (⟨v, p⟩ : Literal) ≠ ⟨a, s⟩ := by intro e; cases e; exact h2 rfl
    simp [this, Ne.symm h2]
  · have : (⟨v, p⟩ : Literal) ≠ ⟨a, s⟩ := by intro e; cases e; exact h1 rfl
    simp [this, Ne.symm h1]
  · have : (⟨v, p⟩ : Literal) ≠ ⟨a, s⟩ := by intro e; cases e; exact h1 rfl
    simp [this, Ne.symm h1]

theorem scanModel_true (a : Nat) : ∀ (ls : List Literal) (flag : Bool),
    scanModel true a flag ls = decide (ls.count ⟨a, true⟩ = 0)
  | [], _ => by simp [scanModel]
  | l :: ls, flag => by
    rw [scanModel, List.count_cons, lit_beq]
    by_cases h : true = l.positive ∧ a = l.var
    · rw [matchModel, ite_eq_left h]
      simp [h]
    · rw [matchModel, ite_eq_right h]
      simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact scanModel_true a ls flag

theorem scanModel_false (a : Nat) : ∀ (ls : List Literal) (flag : Bool),
    scanModel false a flag ls = decide (ls.count ⟨a, false⟩ + (if flag then 1 else 0) ≤ 1)
  | [], flag => by cases flag <;> simp [scanModel]
  | l :: ls, flag => by
    rw [scanModel, List.count_cons, lit_beq]
    by_cases h : false = l.positive ∧ a = l.var
    · rw [matchModel, ite_eq_left h]
      cases flag
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [scanModel_false a ls true]
        simp [h]
      · simp [h]
    · rw [matchModel, ite_eq_right h]
      simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact scanModel_false a ls flag

/-- The occurrence cap of a literal: one if positive, two if negative. -/
def cap (l : Literal) : Nat := if l.positive then 1 else 2

theorem scanModel_self (l : Literal) (ls : List Literal) :
    scanModel l.positive l.var false ls = decide (ls.count l + 1 ≤ cap l) := by
  rcases l with ⟨v, p⟩
  cases p
  · rw [scanModel_false]
    simp only [cap, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    apply decide_eq_decide.mpr
    omega
  · rw [scanModel_true]
    simp only [cap, ↓reduceIte]
    apply decide_eq_decide.mpr
    omega

theorem outerModel_iff : ∀ lits : List Literal,
    outerModel lits = true ↔ ∀ x : Literal, lits.count x ≤ cap x
  | [] => by simp [outerModel]
  | l :: ls => by
    simp only [outerModel, Bool.and_eq_true, scanModel_self, decide_eq_true_eq, outerModel_iff ls]
    constructor
    · rintro ⟨h1, h2⟩ x
      rw [List.count_cons]
      by_cases hx : l = x
      · subst hx; simp <;> omega
      · have : (l == x) = false := by simp [hx]
        rw [this]
        simpa using h2 x
    · intro h
      refine ⟨?_, ?_⟩
      · have := h l
        rw [List.count_cons] at this
        simpa using this
      · intro x
        have := h x
        rw [List.count_cons] at this
        omega

theorem leModel_encode (f : CNF) : leModel (encode f) = true ↔ IsLeOneLeTwoCNF f := by
  unfold leModel
  rw [pass1Model_encode]
  by_cases hf : ∀ c ∈ f, c.length = 2 ∨ c.length = 3
  · rw [ite_eq_left hf]
    dsimp only
    rw [outerModel_iff]
    constructor
    · intro h
      refine ⟨fun c hc => by rcases hf c hc with h' | h' <;> omega, fun v => ?_⟩
      rw [filter_pos_count, filter_neg_count]
      have h1 := h ⟨v, true⟩
      have h2 := h ⟨v, false⟩
      simp only [List.count_reverse, cap] at h1 h2
      exact ⟨by simpa using h1, by simpa using h2⟩
    · rintro ⟨_, h⟩ x
      rcases x with ⟨v, p⟩
      have hv := h v
      rw [filter_pos_count, filter_neg_count] at hv
      rw [List.count_reverse]
      cases p
      · simpa [cap] using hv.2
      · simpa [cap] using hv.1
  · rw [ite_eq_right hf]
    simp only [Bool.false_eq_true, false_iff]
    intro h
    apply hf
    intro c hc
    have := h.1 c hc
    omega

/-! ### NP membership -/

theorem leCheck_checkSpec : CheckSpec leCheck leModel 160 where
  writes_low := leCheck_writes
  runs := leCheck_spec

theorem leOneLeTwoSAT_inNP : InNP SAT.LeOneLeTwoSAT := by
  apply inNP_of_check leCheck_checkSpec
  · rintro x hm ⟨f, rfl, _, hs⟩
    exact ⟨f, rfl, (leModel_encode f).mp hm, hs⟩
  · rintro x ⟨f, rfl, hle, hs⟩
    exact ⟨(leModel_encode f).mpr hle, f, rfl, fun c hc => (hle.1 c hc).2, hs⟩

end Complexity.Restricted
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Restricted/LeReduction.lean` (module `CobhamLean.Vendor.Complexity.Restricted.LeReduction`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Restricted/LeReduction.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Every NP language reduces to (≤1,≤2)-SAT

The occurrence transformation `occFull` of a program without empty and unit clauses emits a
(≤1,≤2) formula: clauses have two or three literals, and every variable occurs at most once
positively and at most twice negatively (`Complexity.Restricted.output_counts`).
-/

@[expose] public section

namespace Complexity.Restricted

open Complexity.SAT StackTableauEmitter

theorem occFull_leOneLeTwo (P : ClauseProgram 1) (input : Word)
    (hlen : ∀ c ∈ P.emit input (CookLevinEmitter.inputEnv input), 2 ≤ c.length) :
    IsLeOneLeTwoCNF ((occFull P).emit input (CookLevinEmitter.inputEnv input)) := by
  constructor
  · intro c hc
    rcases (occFull_shape P input hlen c hc).1 with h | h <;> omega
  · intro v
    rw [filter_pos_count, filter_neg_count, occFull_emit]
    exact output_counts (entries_WF P input hlen) (two_le_slotCount P input) v

/-- A (≤1,≤2) program equisatisfiable with `P`. -/
def leProgram (P : ClauseProgram 1) : ClauseProgram 1 := occFull (unitFree P)

theorem leProgram_correct (P : ClauseProgram 1) (input : Word) :
    IsLeOneLeTwoCNF ((leProgram P).emit input (CookLevinEmitter.inputEnv input)) ∧
      (Satisfiable ((leProgram P).emit input (CookLevinEmitter.inputEnv input)) ↔
        Satisfiable (P.emit input (CookLevinEmitter.inputEnv input))) := by
  have hlen := unitFree_length P input (CookLevinEmitter.inputEnv input)
  refine ⟨occFull_leOneLeTwo _ input hlen, ?_⟩
  rw [leProgram, occFull_satisfiable_iff _ _ hlen, unitFree_satisfiable_iff]

theorem polyRed_leOneLeTwoSAT {L : Language} (hL : InNP L) : PolyRed L SAT.LeOneLeTwoSAT := by
  obtain ⟨P, hP⟩ := CookLevinEmitter.inNP_emitter hL
  refine ⟨fun input => SAT.encode ((leProgram P).emit input (CookLevinEmitter.inputEnv input)),
    StackTableauEmitter.polyTime_emitter (leProgram P), ?_⟩
  intro input
  obtain ⟨hle, hsat⟩ := leProgram_correct P input
  rw [hP input, SAT.SAT_encode_iff, ← hsat]
  constructor
  · intro hs
    exact ⟨_, rfl, hle, hs⟩
  · rintro ⟨f, hf, _, hs⟩
    rwa [SAT.encode_injective _ _ hf] at hs

end Complexity.Restricted
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/RestrictedSATComplete.lean` (module `CobhamLean.Vendor.Complexity.RestrictedSATComplete`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/RestrictedSATComplete.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# NP-completeness of exactly-3-SAT and (≤1,≤2)-SAT

Membership: a verifier first checks the syntactic restriction with a stack program working
on a copy of the input (`Complexity.Restricted.exactCheck`, `Complexity.Restricted.leCheck`)
and then runs the 3-SAT verifier (`Complexity.Restricted.inNP_of_check`).

Hardness: Cook–Levin gives, for 3-SAT and for exactly-3-SAT, a first-order clause program
emitting an equisatisfiable CNF formula. A syntactic transformation of that program
(`Complexity.Restricted.occFull`) replaces every literal occurrence by its own copy variable,
splits long clauses by implication chains, and adds, for every variable, a cycle of
two-literal implications through all its copies. The result is a (≤1,≤2) formula; padding its
two-literal clauses gives an exactly-3 formula (`Complexity.Restricted.exactProgram`). The
verified emitter compiler makes both reductions polynomial-time.
-/

@[expose] public section

namespace Complexity

theorem exactThreeSAT_inNP : InNP SAT.ExactThreeSAT :=
  Restricted.exactThreeSAT_inNP

theorem threeSAT_polyRed_exactThreeSAT : PolyRed SAT.ThreeSAT SAT.ExactThreeSAT :=
  Restricted.polyRed_exactThreeSAT threeSAT_inNP

theorem exactThreeSAT_np_complete : NPComplete SAT.ExactThreeSAT :=
  NPComplete.of_reduction threeSAT_np_hard threeSAT_polyRed_exactThreeSAT exactThreeSAT_inNP

theorem leOneLeTwoSAT_inNP : InNP SAT.LeOneLeTwoSAT :=
  Restricted.leOneLeTwoSAT_inNP

theorem exactThreeSAT_polyRed_leOneLeTwoSAT : PolyRed SAT.ExactThreeSAT SAT.LeOneLeTwoSAT :=
  Restricted.polyRed_leOneLeTwoSAT exactThreeSAT_inNP

theorem leOneLeTwoSAT_np_complete : NPComplete SAT.LeOneLeTwoSAT :=
  NPComplete.of_reduction exactThreeSAT_np_complete.npHard exactThreeSAT_polyRed_leOneLeTwoSAT
    leOneLeTwoSAT_inNP

end Complexity
end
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

/-! ## Source file `CobhamLean/Machine/SizeCurve.lean` (module `CobhamLean.Machine.SizeCurve`). -/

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

/-- The index of three bits `(a, b, c)`: `4a + 2b + c` (`a` is the most significant bit). -/
def bitIndex (a b c : Bool) : Fin 8 :=
  ⟨4 * a.toNat + 2 * b.toNat + c.toNat, by cases a <;> cases b <;> cases c <;> decide⟩

/-- **Positive 1-in-3**, the ternary Boolean relation `{001, 010, 100}`, indexed by `bitIndex`.
Read from index `7` down to index `0` its truth table is `00010110` (`oneInThree_table`).

Schaefer's dichotomy theorem (T. J. Schaefer, *The complexity of satisfiability problems*,
STOC 1978, Theorem 2.1) classifies Boolean constraint languages: satisfiability is in P when
every relation is 0-valid, 1-valid, Horn, dual Horn, affine, or bijunctive (expressible by
2-clauses), and NP-complete otherwise. Every binary relation is bijunctive, so arity 2 gives
P; positive 1-in-3 is ternary and in none of the six classes, so 1-in-3-SAT is NP-complete.
Schaefer's theorem is cited here, not formalized. -/
def oneInThree (i : Fin 8) : Bool :=
  i.val == 1 || i.val == 2 || i.val == 4

theorem oneInThree_table :
    List.ofFn (fun i : Fin 8 => oneInThree i.rev) =
      [false, false, false, true, false, true, true, false] := by
  decide

theorem oneInThree_bitIndex (a b c : Bool) :
    oneInThree (bitIndex a b c) = ([a, b, c].count true == 1) := by
  cases a <;> cases b <;> cases c <;> decide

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

/-! ## Source file `CobhamLean/Machine/Atom/Gadget.lean` (module `CobhamLean.Machine.Atom.Gadget`). -/

section
/-!
# Positive 1-in-3-SAT: the language and the clause gadget

* `ExactlyOne a c`: exactly one literal of the clause `c` is true under `a`.
* `IsPositiveThreeCNF f`: every clause of `f` has exactly three literals, on three distinct
  variables, all positive (no negations).
* `OneInThreeSAT`: the words `SAT.encode f` (the vendored formula code) with
  `IsPositiveThreeCNF f` and some assignment making exactly one literal true in every clause.
  On a positive clause `[x, y, z]` the condition is positive 1-in-3-SAT relation
  `PNP.Machine.CobhamFP.oneInThree` of `Machine/SizeCurve.lean` (`exactlyOne_iff_oneInThree`).
* `gadgetVal`: a three-literal clause `l₁ ∨ l₂ ∨ l₃` (signs arbitrary) becomes nine positive
  1-in-3 clauses. Variable `v` has a positive copy `8v` and a complement copy `8v + 1`; the
  constants `8j + 3` (`j < 5`) force `19` to be false; `R(8v, 8v + 1, 19)` forces the complement
  copy to be the negation; and with fresh variables `A₀, …, A₃` (indices `≡ 2 mod 8`, an
  injective code of the clause) the chain `R(¬l₁, A₀, A₁) ∧ R(A₁, l₂, A₂) ∧ R(A₂, A₃, ¬l₃)` is
  satisfiable iff `l₁ ∨ l₂ ∨ l₃` (T. J. Schaefer, STOC 1978; the chain is the standard one).
* `satisfiable_iff_gadget`: for a CNF formula whose clauses all have three literals,
  `F.flatMap gadgetVal` is 1-in-3 satisfiable iff `F` is satisfiable;
  `isPositiveThreeCNF_flatMap_gadget`: the result is a positive exactly-3 formula.
-/

namespace PNP.Machine.Atom

open Complexity Complexity.SAT

/-! ### The language -/

/-- Exactly one literal of `c` is true under `a`. -/
def ExactlyOne (a : Assignment) (c : Clause) : Prop :=
  (c.map (evalLiteral a)).count true = 1

/-- Every clause has exactly three literals, on three distinct variables, all positive. -/
def IsPositiveThreeCNF (f : CNF) : Prop :=
  ∀ c ∈ f, c.length = 3 ∧ (c.map Literal.var).Nodup ∧ ∀ l ∈ c, l.positive = true

/-- Some assignment makes exactly one literal true in every clause. -/
def OneInThreeSatisfiable (f : CNF) : Prop :=
  ∃ a, ∀ c ∈ f, ExactlyOne a c

/-- **Positive 1-in-3-SAT**: the codes `SAT.encode f` of positive exactly-3 formulas `f` with
an assignment making exactly one variable true in every clause. -/
def OneInThreeSAT (input : List Bool) : Prop :=
  ∃ f, encode f = input ∧ IsPositiveThreeCNF f ∧ OneInThreeSatisfiable f

theorem oneInThreeSAT_encode_iff (f : CNF) :
    OneInThreeSAT (encode f) ↔ IsPositiveThreeCNF f ∧ OneInThreeSatisfiable f := by
  constructor
  · rintro ⟨g, hg, h1, h2⟩
    rw [encode_injective g f hg] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨f, rfl, h1, h2⟩

/-- A positive literal. -/
abbrev P (v : ℕ) : Literal := ⟨v, true⟩

theorem exactlyOne_pos (a : Assignment) (x y z : ℕ) :
    ExactlyOne a [P x, P y, P z] ↔ [a x, a y, a z].count true = 1 := Iff.rfl

/-- **Positive 1-in-3-SAT.** On a positive clause, `ExactlyOne` is the relation `oneInThree`
(`{001, 010, 100}`) of `Machine/SizeCurve.lean`. -/
theorem exactlyOne_iff_oneInThree (a : Assignment) (x y z : ℕ) :
    ExactlyOne a [P x, P y, P z] ↔
      CobhamFP.oneInThree (CobhamFP.bitIndex (a x) (a y) (a z)) = true := by
  rw [exactlyOne_pos, CobhamFP.oneInThree_bitIndex]
  simp

/-! ### Variable layout -/

/-- An injective pairing written with `+` and `*` only. -/
def pi (x y : ℕ) : ℕ := (x + y) * (x + y) + y

/-- The inverse of `pi`. -/
def unpi (p : ℕ) : ℕ × ℕ := (Nat.sqrt p - (p - Nat.sqrt p * Nat.sqrt p), p - Nat.sqrt p * Nat.sqrt p)

theorem unpi_pi (x y : ℕ) : unpi (pi x y) = (x, y) := by
  have hs : Nat.sqrt (pi x y) = x + y := Nat.sqrt_add_eq (x + y) (by omega)
  rw [unpi, hs]
  have e : pi x y - (x + y) * (x + y) = y := by unfold pi; omega
  rw [e]
  ext <;> simp

/-- The variable whose value is the value of the literal `l` (positive or complement copy). -/
def litVar (l : Literal) : ℕ := if l.positive then 8 * l.var else 8 * l.var + 1

/-- The variable whose value is the negation of the literal `l`. -/
def litCVar (l : Literal) : ℕ := if l.positive then 8 * l.var + 1 else 8 * l.var

/-- The sign pattern of three literals, as a number below `8`. -/
def signCode (s₁ s₂ s₃ : Bool) : ℕ := 4 * s₁.toNat + 2 * s₂.toNat + s₃.toNat

/-- The code of a three-literal clause. -/
def clauseCode (a b c : Literal) : ℕ :=
  8 * pi a.var (pi b.var c.var) + signCode a.positive b.positive c.positive

/-- The fresh variable `j` of a clause with code `q`. -/
def auxVar (q j : ℕ) : ℕ := 8 * (4 * q + j) + 2

/-- The constants: `kVar j = 8j + 3`. -/
def kVar (j : ℕ) : ℕ := 8 * j + 3

/-- The nine positive 1-in-3 clauses of a three-literal clause; other clauses are kept. -/
def gadgetVal : Clause → CNF
  | [a, b, c] =>
    [[P (kVar 0), P (kVar 1), P (kVar 2)], [P (kVar 0), P (kVar 1), P (kVar 3)],
      [P (kVar 2), P (kVar 3), P (kVar 4)],
      [P (8 * a.var), P (8 * a.var + 1), P (kVar 2)],
      [P (8 * b.var), P (8 * b.var + 1), P (kVar 2)],
      [P (8 * c.var), P (8 * c.var + 1), P (kVar 2)],
      [P (litCVar a), P (auxVar (clauseCode a b c) 0), P (auxVar (clauseCode a b c) 1)],
      [P (auxVar (clauseCode a b c) 1), P (litVar b), P (auxVar (clauseCode a b c) 2)],
      [P (auxVar (clauseCode a b c) 2), P (auxVar (clauseCode a b c) 3), P (litCVar c)]]
  | c => [c]

/-! ### Shape -/

theorem litVar_mod (l : Literal) : litVar l % 8 < 2 := by unfold litVar; split <;> omega

theorem litCVar_mod (l : Literal) : litCVar l % 8 < 2 := by unfold litCVar; split <;> omega

theorem nodup3 {x y z : ℕ} (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) :
    ([P x, P y, P z].map Literal.var).Nodup := by
  simp [h₁, h₂, h₃]

theorem isPositiveThreeCNF_gadget (a b c : Literal) : IsPositiveThreeCNF (gadgetVal [a, b, c]) := by
  intro d hd
  have ha := litCVar_mod a
  have hb := litVar_mod b
  have hc := litCVar_mod c
  simp only [gadgetVal, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨rfl, nodup3 ?_ ?_ ?_, by simp⟩ <;> (try simp only [kVar, auxVar]) <;> omega

theorem isPositiveThreeCNF_flatMap_gadget {F : CNF} (h : ∀ c ∈ F, c.length = 3) :
    IsPositiveThreeCNF (F.flatMap gadgetVal) := by
  intro d hd
  obtain ⟨c, hc, hd⟩ := List.mem_flatMap.1 hd
  match c, h c hc with
  | [a, b, c], _ => exact isPositiveThreeCNF_gadget a b c d hd

/-! ### Boolean facts -/

theorem kVar_two_false (k₀ k₁ k₂ k₃ k₄ : Bool) (h₁ : [k₀, k₁, k₂].count true = 1)
    (h₂ : [k₀, k₁, k₃].count true = 1) (h₃ : [k₂, k₃, k₄].count true = 1) : k₂ = false := by
  revert h₁ h₂ h₃; revert k₀ k₁ k₂ k₃ k₄; decide

theorem complement_of_one (x x' : Bool) (h : [x, x', false].count true = 1) : x' = !x := by
  revert h; revert x x'; decide

theorem or_of_chain (A B C a₀ a₁ a₂ a₃ : Bool) (h₁ : [!A, a₀, a₁].count true = 1)
    (h₂ : [a₁, B, a₂].count true = 1) (h₃ : [a₂, a₃, !C].count true = 1) :
    (A || B || C) = true := by
  revert h₁ h₂ h₃; revert A B C a₀ a₁ a₂ a₃; decide

/-- The values of the fresh variables of a clause with literal values `A`, `B`, `C`. -/
def wit (A B C : Bool) (j : ℕ) : Bool :=
  match j with
  | 0 => B && A
  | 1 => !B && A
  | 2 => !B && !A
  | _ => C && (B || A)

theorem chain_of_or (A B C : Bool) (h : (A || B || C) = true) :
    [!A, wit A B C 0, wit A B C 1].count true = 1 ∧ [wit A B C 1, B, wit A B C 2].count true = 1 ∧
      [wit A B C 2, wit A B C 3, !C].count true = 1 := by
  revert h; revert A B C; decide

/-! ### Soundness: a 1-in-3 assignment of the gadget satisfies the clause -/

theorem evalLiteral_litVar (β : Assignment) (hc : ∀ v, β (8 * v + 1) = !β (8 * v)) (l : Literal) :
    β (litVar l) = evalLiteral (fun v => β (8 * v)) l := by
  unfold litVar evalLiteral; split <;> simp [hc]

theorem evalLiteral_litCVar (β : Assignment) (hc : ∀ v, β (8 * v + 1) = !β (8 * v))
    (l : Literal) : β (litCVar l) = !evalLiteral (fun v => β (8 * v)) l := by
  unfold litCVar evalLiteral; split <;> simp [hc]

theorem gadget_sound (β : Assignment) (a b c : Literal)
    (h : ∀ d ∈ gadgetVal [a, b, c], ExactlyOne β d) :
    evalClause (fun v => β (8 * v)) [a, b, c] = true := by
  have hm : ∀ d, d ∈ gadgetVal [a, b, c] → ExactlyOne β d := h
  simp only [gadgetVal, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hm
  obtain ⟨h1, h2, h3, ha, hb, hcc, g1, g2, g3⟩ := hm
  rw [exactlyOne_pos] at h1 h2 h3 ha hb hcc g1 g2 g3
  have hk := kVar_two_false _ _ _ _ _ h1 h2 h3
  rw [hk] at ha hb hcc
  have hca := complement_of_one _ _ ha
  have hcb := complement_of_one _ _ hb
  have hcc' := complement_of_one _ _ hcc
  -- complements on the three variables of the clause
  have eA : β (litCVar a) = !evalLiteral (fun v => β (8 * v)) a := by
    unfold litCVar evalLiteral; split <;> simp [hca]
  have eB : β (litVar b) = evalLiteral (fun v => β (8 * v)) b := by
    unfold litVar evalLiteral; split <;> simp [hcb]
  have eC : β (litCVar c) = !evalLiteral (fun v => β (8 * v)) c := by
    unfold litCVar evalLiteral; split <;> simp [hcc']
  rw [eA] at g1
  rw [eB] at g2
  rw [eC] at g3
  have := or_of_chain _ _ _ _ _ _ _ g1 g2 g3
  simpa [evalClause, Bool.or_assoc] using this

/-! ### Completeness: an assignment of the formula extends to the gadgets -/

/-- The bit `k` of a sign code. -/
def signBit (sp k : ℕ) : Bool := sp / 2 ^ k % 2 == 1

theorem signBit_signCode (s₁ s₂ s₃ : Bool) :
    signBit (signCode s₁ s₂ s₃) 2 = s₁ ∧ signBit (signCode s₁ s₂ s₃) 1 = s₂ ∧
      signBit (signCode s₁ s₂ s₃) 0 = s₃ := by
  cases s₁ <;> cases s₂ <;> cases s₃ <;> decide

theorem signCode_lt (s₁ s₂ s₃ : Bool) : signCode s₁ s₂ s₃ < 8 := by
  cases s₁ <;> cases s₂ <;> cases s₃ <;> decide

/-- The extension of `α` to all variables of the gadgets. -/
def extend (α : Assignment) (n : ℕ) : Bool :=
  if n % 8 = 0 then α (n / 8)
  else if n % 8 = 1 then !α (n / 8)
  else if n % 8 = 3 then (n / 8 == 0 || n / 8 == 4)
  else if n % 8 = 2 then
    let m := n / 8
    let q := m / 4
    let sp := q % 8
    let p := unpi (q / 8)
    let r := unpi p.2
    wit (evalLiteral α ⟨p.1, signBit sp 2⟩) (evalLiteral α ⟨r.1, signBit sp 1⟩)
      (evalLiteral α ⟨r.2, signBit sp 0⟩) (m % 4)
  else false

theorem extend_pos (α : Assignment) (v : ℕ) : extend α (8 * v) = α v := by
  have h1 : 8 * v % 8 = 0 := by omega
  have h2 : 8 * v / 8 = v := by omega
  simp [extend, h1, h2]

theorem extend_neg (α : Assignment) (v : ℕ) : extend α (8 * v + 1) = !α v := by
  have h1 : (8 * v + 1) % 8 = 1 := by omega
  have h2 : (8 * v + 1) / 8 = v := by omega
  simp [extend, h1, h2]

theorem extend_aux (α : Assignment) (a b c : Literal) (j : ℕ) (hj : j < 4) :
    extend α (auxVar (clauseCode a b c) j) =
      wit (evalLiteral α a) (evalLiteral α b) (evalLiteral α c) j := by
  have hs := signCode_lt a.positive b.positive c.positive
  obtain ⟨e1, e2, e3⟩ := signBit_signCode a.positive b.positive c.positive
  set sp := signCode a.positive b.positive c.positive with hsp
  have m1 : auxVar (clauseCode a b c) j % 8 = 2 := by simp only [auxVar]; omega
  have m2 : auxVar (clauseCode a b c) j / 8 = 4 * clauseCode a b c + j := by
    simp only [auxVar]; omega
  have m3 : (4 * clauseCode a b c + j) % 4 = j := by omega
  have m4 : (4 * clauseCode a b c + j) / 4 = clauseCode a b c := by omega
  have m5 : clauseCode a b c % 8 = sp := by simp only [clauseCode, ← hsp]; omega
  have m6 : clauseCode a b c / 8 = pi a.var (pi b.var c.var) := by
    simp only [clauseCode, ← hsp]; omega
  simp only [extend, m1, m2, m3, m4, m5, m6, unpi_pi, e1, e2, e3]
  simp

theorem extend_kVar (α : Assignment) :
    extend α (kVar 0) = true ∧ extend α (kVar 1) = false ∧ extend α (kVar 2) = false ∧
      extend α (kVar 3) = false ∧ extend α (kVar 4) = true := by
  simp [extend, kVar]

theorem gadget_complete (α : Assignment) (a b c : Literal)
    (h : evalClause α [a, b, c] = true) : ∀ d ∈ gadgetVal [a, b, c], ExactlyOne (extend α) d := by
  have hc : ∀ v, extend α (8 * v + 1) = !extend α (8 * v) := fun v => by
    rw [extend_neg, extend_pos]
  have ev : (fun v => extend α (8 * v)) = α := funext (extend_pos α)
  have eA := evalLiteral_litCVar (extend α) hc a
  have eB := evalLiteral_litVar (extend α) hc b
  have eC := evalLiteral_litCVar (extend α) hc c
  rw [ev] at eA eB eC
  have hor : (evalLiteral α a || evalLiteral α b || evalLiteral α c) = true := by
    simpa [evalClause, Bool.or_assoc] using h
  obtain ⟨g1, g2, g3⟩ := chain_of_or _ _ _ hor
  obtain ⟨k0, k1, k2, k3, k4⟩ := extend_kVar α
  intro d hd
  simp only [gadgetVal, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [exactlyOne_pos] <;>
    simp only [k0, k1, k2, k3, k4, extend_pos, extend_neg, eA, eB, eC,
      extend_aux α a b c 0 (by decide), extend_aux α a b c 1 (by decide),
      extend_aux α a b c 2 (by decide), extend_aux α a b c 3 (by decide)] <;>
    first
    | exact g1 | exact g2 | exact g3 | decide
    | (cases α a.var <;> decide) | (cases α b.var <;> decide) | (cases α c.var <;> decide)

/-! ### The formula-level statement -/

theorem satisfiable_iff_gadget {F : CNF} (h : ∀ c ∈ F, c.length = 3) :
    OneInThreeSatisfiable (F.flatMap gadgetVal) ↔ Satisfiable F := by
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨fun v => β (8 * v), ?_⟩
    simp only [evalCNF, List.all_eq_true]
    intro c hc
    match c, h c hc with
    | [a, b, c'], _ =>
      exact gadget_sound β a b c' fun d hd => hβ d (List.mem_flatMap.2 ⟨_, hc, hd⟩)
  · rintro ⟨α, hα⟩
    refine ⟨extend α, fun d hd => ?_⟩
    obtain ⟨c, hc, hd⟩ := List.mem_flatMap.1 hd
    have hcα : evalClause α c = true := by
      simp only [evalCNF, List.all_eq_true] at hα
      exact hα c hc
    match c, h c hc with
    | [a, b, c'], _ => exact gadget_complete α a b c' hcα d hd

end PNP.Machine.Atom
end

/-! ## Source file `CobhamLean/Machine/Atom/Membership.lean` (module `CobhamLean.Machine.Atom.Membership`). -/

section
/-!
# Positive 1-in-3-SAT is in NP

* `inNP_and_comp`: if `A ∈ P`, `h` is polynomial-time and `B ∈ NP`, then
  `{x | A x ∧ B (h x)} ∈ NP` (the verifier checks `A`, the witness length, and runs the verifier
  of `B` on `h x`).
* `tVal`: a clause `[x, y, z]` with three positive literals on distinct variables becomes the
  four clauses `x ∨ y ∨ z`, `¬x ∨ ¬y`, `¬x ∨ ¬z`, `¬y ∨ ¬z` (exactly one of three); any other
  clause becomes four empty clauses (unsatisfiable). `tWord` computes the code of
  `φ.flatMap tVal` from the code of `φ` with a clause loop (`polyTime_tWord`), reading clauses
  with the parser of `Machine/SSRedParse.lean`.
* `oneInThreeSAT_iff`: `w ∈ OneInThreeSAT ↔ SAT.encode (parse w) = w ∧ tWord w ∈ SAT`, hence
  `oneInThreeSAT_inNP`.
-/

namespace PNP.Machine.Atom

open Complexity Complexity.SAT PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith
  PNP.Machine.Loops PNP.Machine.XorF

/-! ### NP is closed under `x ↦ A x ∧ B (h x)` -/

theorem inP_not {L : Language} (hL : InP L) : InP (fun x => ¬ L x) := by
  apply inP_of_polyTime_indicator
  refine polyTime_congr (fun x => ?_) (polyTime_cite hL (polyTime_const [false])
    (polyTime_const [true]))
  unfold cite
  by_cases h : L x <;> simp [h]

theorem inP_ne {A B : List Bool → List Bool} (hA : PolyTime A) (hB : PolyTime B) :
    InP (fun x => A x ≠ B x) := inP_not (inP_eq hA hB)

/-- The polynomial `c (X + 1) ^ k`. -/
noncomputable def powerPoly (c k : ℕ) : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ k

theorem eval_powerPoly (c k n : ℕ) : (powerPoly c k).eval n = powerBound c k n := by
  simp [powerPoly, powerBound_eq]

theorem inNP_and_comp {A B : Language} {h : List Bool → List Bool} (hA : InP A) (hh : PolyTime h)
    (hB : InNP B) : InNP (fun x => A x ∧ B (h x)) := by
  obtain ⟨M, c, k, hM, hBM⟩ := hB
  obtain ⟨ch, eh, hlen⟩ := CobhamFP.PolyTime.length_le hh
  have hU : PolyTime (fun t => List.replicate (powerBound c k (h (pairFst t)).length) true) := by
    have := polyTime_comp (PreLang.polyTime_unaryPoly (powerPoly c k)) (polyTime_comp hh polyTime_pairFst)
    exact polyTime_congr (fun t => by simp [eval_powerPoly]) this
  have hV : InP (fun t => A (pairFst t) ∧ ((pairSnd t).length ≤
      (List.replicate (powerBound c k (h (pairFst t)).length) true).length ∧
      Accepts M (pairWords (h (pairFst t)) (pairSnd t)))) :=
    inP_and (inP_of_polyRed hA ⟨pairFst, polyTime_pairFst, fun _ => Iff.rfl⟩)
      (inP_and (inP_length_le polyTime_pairSnd hU)
        (inP_of_polyRed ⟨M, hM, fun _ => Iff.rfl⟩
          ⟨_, polyTime_pair (polyTime_comp hh polyTime_pairFst) polyTime_pairSnd,
            fun _ => Iff.rfl⟩))
  obtain ⟨M', hM', hV'⟩ := hV
  have hpb : PolynomialBound (fun n => powerBound c k (n + 2 * powerBound ch eh n)) :=
    (PolynomialBound.power c k).comp
      (PolynomialBound.identity.add ((PolynomialBound.constant 2).mul (PolynomialBound.power ch eh)))
  obtain ⟨c', k', hck⟩ := hpb
  refine ⟨M', c', k', hM', fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨hAx, hBx⟩
    obtain ⟨w, hw, hacc⟩ := (hBM (h x)).1 hBx
    refine ⟨w, hw.trans ((powerBound_mono c k (hlen x)).trans (hck _)), (hV' _).1 ?_⟩
    simp only [pairFst_pairWords, pairSnd_pairWords, List.length_replicate]
    exact ⟨hAx, hw, hacc⟩
  · rintro ⟨w, -, hacc⟩
    have := (hV' _).2 hacc
    simp only [pairFst_pairWords, pairSnd_pairWords, List.length_replicate] at this
    exact ⟨this.1, (hBM (h x)).2 ⟨w, this.2.1, this.2.2⟩⟩

/-! ### The clause translation -/

/-- A negative literal. -/
abbrev N (v : ℕ) : Literal := ⟨v, false⟩

/-- Exactly one of three positive literals on distinct variables, as four clauses; any other
clause becomes four empty clauses. -/
def tVal : Clause → CNF
  | [a, b, d] =>
    if a.positive = true ∧ b.positive = true ∧ d.positive = true ∧ a.var ≠ b.var ∧
        a.var ≠ d.var ∧ b.var ≠ d.var then
      [[a, b, d], [N a.var, N b.var], [N a.var, N d.var], [N b.var, N d.var]]
    else [[], [], [], []]
  | _ => [[], [], [], []]

theorem tVal_three (a b d : Literal) : tVal [a, b, d] =
    if a.positive = true ∧ b.positive = true ∧ d.positive = true ∧ a.var ≠ b.var ∧
        a.var ≠ d.var ∧ b.var ≠ d.var then
      [[a, b, d], [N a.var, N b.var], [N a.var, N d.var], [N b.var, N d.var]]
    else [[], [], [], []] := rfl

theorem length_tVal (c : Clause) : (tVal c).length = 4 := by
  unfold tVal; split
  · split <;> rfl
  · rfl

theorem length_flatMap_tVal : ∀ φ : CNF, (φ.flatMap tVal).length = 4 * φ.length
  | [] => rfl
  | c :: φ => by
    simp only [List.flatMap_cons, List.length_append, length_tVal, length_flatMap_tVal φ,
      List.length_cons]
    ring

theorem evalCNF_tVal (α : Assignment) (c : Clause) :
    evalCNF α (tVal c) = true ↔
      (c.length = 3 ∧ (c.map Literal.var).Nodup ∧ ∀ l ∈ c, l.positive = true) ∧
        ExactlyOne α c := by
  match c with
  | [] => simp [tVal]
  | [a] => simp [tVal]
  | [a, b] => simp [tVal]
  | a :: b :: d :: e :: rest => simp [tVal]
  | [⟨x, sa⟩, ⟨y, sb⟩, ⟨z, sd⟩] =>
    simp only [tVal]
    by_cases hg : sa = true ∧ sb = true ∧ sd = true ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z
    · obtain ⟨rfl, rfl, rfl, hxy, hxz, hyz⟩ := hg
      simp only [ne_eq, hxy, not_false_eq_true, hxz, hyz, and_self, ↓reduceIte]
      have hl : ([⟨x, true⟩, ⟨y, true⟩, ⟨z, true⟩] : Clause).length = 3 ∧
          (([⟨x, true⟩, ⟨y, true⟩, ⟨z, true⟩] : Clause).map Literal.var).Nodup ∧
          ∀ l ∈ ([⟨x, true⟩, ⟨y, true⟩, ⟨z, true⟩] : Clause), l.positive = true := by
        simp [hxy, hxz, hyz]
      rw [and_iff_right hl]
      simp only [evalCNF, evalClause, evalLiteral, List.all_cons, List.any_cons, List.any_nil,
        List.all_nil, List.map_cons, List.map_nil, N, ExactlyOne, Bool.or_false, Bool.and_true]
      try dsimp only
      try simp only [if_true, Bool.false_eq_true, if_false]
      generalize α x = p
      generalize α y = q
      generalize α z = r
      revert p q r
      decide
    · rw [if_neg hg]
      constructor
      · intro h
        simp [evalCNF] at h
      · rintro ⟨⟨-, hnd, hpos⟩, -⟩
        exfalso
        apply hg
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          or_false, not_or, List.nodup_nil, and_true] at hnd
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpos
        exact ⟨hpos.1, hpos.2.1, hpos.2.2, hnd.1.1, hnd.1.2, hnd.2.1⟩

theorem satisfiable_flatMap_tVal_iff (φ : CNF) :
    Satisfiable (φ.flatMap tVal) ↔ IsPositiveThreeCNF φ ∧ OneInThreeSatisfiable φ := by
  have key : ∀ α, evalCNF α (φ.flatMap tVal) = true ↔
      ∀ c ∈ φ, (c.length = 3 ∧ (c.map Literal.var).Nodup ∧ ∀ l ∈ c, l.positive = true) ∧
        ExactlyOne α c := by
    intro α
    simp only [evalCNF, List.all_flatMap, List.all_eq_true]
    refine forall_congr' fun c => imp_congr_right fun _ => ?_
    rw [← evalCNF_tVal]
    simp [evalCNF, List.all_eq_true]
  constructor
  · rintro ⟨α, hα⟩
    have := (key α).1 hα
    exact ⟨fun c hc => (this c hc).1, α, fun c hc => (this c hc).2⟩
  · rintro ⟨hp, α, hα⟩
    exact ⟨α, (key α).2 fun c hc => ⟨hp c hc, hα c hc⟩⟩

/-! ### The clause translation on words -/

/-- The code of a positive literal with unary index `u`. -/
def encP (u : List Bool) : List Bool := true :: (u ++ [false])

/-- The code of a negative literal with unary index `u`. -/
def encN (u : List Bool) : List Bool := false :: (u ++ [false])

theorem polyTime_encP {f : List Bool → List Bool} (hf : PolyTime f) : PolyTime (fun r => encP (f r)) :=
  polyTime_congr (fun _ => rfl) (polyTime_comp (g := fun x => true :: x)
    (f := fun r => f r ++ [false]) (polyTime_cons true) (PolyTime.append hf (polyTime_const [false])))

theorem polyTime_encN {f : List Bool → List Bool} (hf : PolyTime f) : PolyTime (fun r => encN (f r)) :=
  polyTime_congr (fun _ => rfl) (polyTime_comp (g := fun x => false :: x)
    (f := fun r => f r ++ [false]) (polyTime_cons false) (PolyTime.append hf (polyTime_const [false])))

/-- The word after the clause header. -/
def rest0 (r : List Bool) : List Bool := (SSR.rdN r).2
/-- The word after the first literal. -/
def rest1 (r : List Bool) : List Bool := (SSR.rdLit (rest0 r)).2
/-- The word after the second literal. -/
def rest2 (r : List Bool) : List Bool := (SSR.rdLit (rest1 r)).2

theorem polyTime_rest0 : PolyTime rest0 := SSR.polyTime_nRest
theorem polyTime_rest1 : PolyTime rest1 :=
  polyTime_comp (g := fun r => (SSR.rdLit r).2) (f := rest0) SSR.polyTime_litRest polyTime_rest0
theorem polyTime_rest2 : PolyTime rest2 :=
  polyTime_comp (g := fun r => (SSR.rdLit r).2) (f := rest1) SSR.polyTime_litRest polyTime_rest1

/-- The shape test of the clause at the front of `r`. -/
def Good (r : List Bool) : Prop :=
  SSR.nOnes r = SSR.ones 3 ∧ SSR.litSign (rest0 r) = [true] ∧ SSR.litSign (rest1 r) = [true] ∧
    SSR.litSign (rest2 r) = [true] ∧ SSR.litVar (rest0 r) ≠ SSR.litVar (rest1 r) ∧
    SSR.litVar (rest0 r) ≠ SSR.litVar (rest2 r) ∧ SSR.litVar (rest1 r) ≠ SSR.litVar (rest2 r)

theorem inP_good : InP Good := by
  have s0 := polyTime_comp SSR.polyTime_litSign polyTime_rest0
  have s1 := polyTime_comp SSR.polyTime_litSign polyTime_rest1
  have s2 := polyTime_comp SSR.polyTime_litSign polyTime_rest2
  have v0 := polyTime_comp SSR.polyTime_litVar polyTime_rest0
  have v1 := polyTime_comp SSR.polyTime_litVar polyTime_rest1
  have v2 := polyTime_comp SSR.polyTime_litVar polyTime_rest2
  have t := polyTime_const [true]
  exact inP_and (inP_eq SSR.polyTime_nOnes (polyTime_const _)) (inP_and (inP_eq s0 t)
    (inP_and (inP_eq s1 t) (inP_and (inP_eq s2 t) (inP_and (inP_ne v0 v1)
      (inP_and (inP_ne v0 v2) (inP_ne v1 v2))))))

/-- The code of the four clauses of a good clause with unary indices `X`, `Y`, `Z`. -/
def goodCode (X Y Z : List Bool) : List Bool :=
  [true, true, true, false] ++ encP X ++ encP Y ++ encP Z ++
    [true, true, false] ++ encN X ++ encN Y ++
    [true, true, false] ++ encN X ++ encN Z ++
    [true, true, false] ++ encN Y ++ encN Z

/-- The translated code of the clause at the front of `r`. -/
noncomputable def tCode (r : List Bool) : List Bool :=
  cite (Good r) (goodCode (SSR.litVar (rest0 r)) (SSR.litVar (rest1 r)) (SSR.litVar (rest2 r)))
    [false, false, false, false]

theorem polyTime_goodCode {f g k : List Bool → List Bool} (hf : PolyTime f) (hg : PolyTime g)
    (hk : PolyTime k) : PolyTime (fun r => goodCode (f r) (g r) (k r)) := by
  unfold goodCode
  repeat' (first
    | exact polyTime_const _
    | exact polyTime_encP hf | exact polyTime_encP hg | exact polyTime_encP hk
    | exact polyTime_encN hf | exact polyTime_encN hg | exact polyTime_encN hk
    | refine PolyTime.append ?_ ?_)

theorem polyTime_tCode : PolyTime tCode :=
  polyTime_cite inP_good (polyTime_goodCode (polyTime_comp SSR.polyTime_litVar polyTime_rest0)
    (polyTime_comp SSR.polyTime_litVar polyTime_rest1)
    (polyTime_comp SSR.polyTime_litVar polyTime_rest2)) (polyTime_const _)

theorem length_litVar_le (r : List Bool) : (SSR.litVar r).length ≤ r.length := by
  simpa [SSR.litVar, SSR.ones] using SSR.rdLit_var_le r

theorem length_rest0_le (r : List Bool) : (rest0 r).length ≤ r.length := SSR.rdN_snd_le r
theorem length_rest1_le (r : List Bool) : (rest1 r).length ≤ r.length :=
  (SSR.rdLit_snd_le _).trans (length_rest0_le r)
theorem length_rest2_le (r : List Bool) : (rest2 r).length ≤ r.length :=
  (SSR.rdLit_snd_le _).trans (length_rest1_le r)

theorem length_tCode_le (r : List Bool) : (tCode r).length ≤ 9 * r.length + 40 := by
  have h0 := (length_litVar_le (rest0 r)).trans (length_rest0_le r)
  have h1 := (length_litVar_le (rest1 r)).trans (length_rest1_le r)
  have h2 := (length_litVar_le (rest2 r)).trans (length_rest2_le r)
  unfold tCode cite
  split
  · simp only [goodCode, encP, encN, List.length_append, List.length_cons, List.length_nil]
    omega
  · simp

/-! #### The code of a clause -/

theorem nOnes_writeNat (n : ℕ) (rest : List Bool) : SSR.nOnes (writeNat n ++ rest) = SSR.ones n := by
  simp [SSR.nOnes, SSR.rdN_writeNat]

theorem rest0_writeNat (n : ℕ) (rest : List Bool) : rest0 (writeNat n ++ rest) = rest := by
  simp [rest0, SSR.rdN_writeNat]

theorem litSign_enc (l : Literal) (rest : List Bool) :
    SSR.litSign (encodeLiteral l ++ rest) = [l.positive] := by
  simp [SSR.litSign, encodeLiteral]

theorem litVar_enc (l : Literal) (rest : List Bool) :
    SSR.litVar (encodeLiteral l ++ rest) = SSR.ones l.var := by
  simp [SSR.litVar, SSR.rdLit_encode]

theorem rdLit_enc_snd (l : Literal) (rest : List Bool) : (SSR.rdLit (encodeLiteral l ++ rest)).2 = rest := by
  rw [SSR.rdLit_encode]

theorem ones_three_ne {n : ℕ} (h : n ≠ 3) : SSR.ones n ≠ SSR.ones 3 := fun he =>
  h (SSR.ones_inj.1 he)

theorem tCode_encode (c : Clause) (hc : c.length ≤ 3) (rest : List Bool) :
    tCode (encodeClause c ++ rest) = writeValues encodeClause (tVal c) := by
  match c, hc with
  | [], _ =>
    have hg : ¬ Good (encodeClause [] ++ rest) := fun hg => by
      have := hg.1
      simp only [encodeClause, writeList, List.append_assoc] at this
      rw [nOnes_writeNat] at this
      exact ones_three_ne (by simp) this
    rw [tCode, cite_neg hg]
    simp [tVal, writeValues, encodeClause, writeList, writeNat]
  | [a], _ =>
    have hg : ¬ Good (encodeClause [a] ++ rest) := fun hg => by
      have := hg.1
      simp only [encodeClause, writeList, List.append_assoc] at this
      rw [nOnes_writeNat] at this
      exact ones_three_ne (by simp) this
    rw [tCode, cite_neg hg]
    simp [tVal, writeValues, encodeClause, writeList, writeNat]
  | [a, b], _ =>
    have hg : ¬ Good (encodeClause [a, b] ++ rest) := fun hg => by
      have := hg.1
      simp only [encodeClause, writeList, List.append_assoc] at this
      rw [nOnes_writeNat] at this
      exact ones_three_ne (by simp) this
    rw [tCode, cite_neg hg]
    simp [tVal, writeValues, encodeClause, writeList, writeNat]
  | [a, b, d], _ =>
    have e : encodeClause [a, b, d] ++ rest =
        writeNat 3 ++ (encodeLiteral a ++ (encodeLiteral b ++ (encodeLiteral d ++ rest))) := by
      simp [encodeClause, writeList, writeValues]
    have r0 : rest0 (encodeClause [a, b, d] ++ rest) =
        encodeLiteral a ++ (encodeLiteral b ++ (encodeLiteral d ++ rest)) := by
      rw [e, rest0_writeNat]
    have r1 : rest1 (encodeClause [a, b, d] ++ rest) = encodeLiteral b ++ (encodeLiteral d ++ rest) := by
      rw [rest1, r0, rdLit_enc_snd]
    have r2 : rest2 (encodeClause [a, b, d] ++ rest) = encodeLiteral d ++ rest := by
      rw [rest2, r1, rdLit_enc_snd]
    have hgood : Good (encodeClause [a, b, d] ++ rest) ↔
        (a.positive = true ∧ b.positive = true ∧ d.positive = true ∧ a.var ≠ b.var ∧
          a.var ≠ d.var ∧ b.var ≠ d.var) := by
      unfold Good
      rw [r0, r1, r2, e, nOnes_writeNat]
      simp only [litSign_enc, litVar_enc, ne_eq, SSR.ones_inj, List.cons.injEq, and_true,
        true_and]
    unfold tCode
    rw [tVal_three]
    by_cases hg : a.positive = true ∧ b.positive = true ∧ d.positive = true ∧ a.var ≠ b.var ∧
        a.var ≠ d.var ∧ b.var ≠ d.var
    · rw [cite_pos (hgood.2 hg), if_pos hg, r0, r1, r2, litVar_enc, litVar_enc, litVar_enc]
      obtain ⟨ha, hb, hd, -⟩ := hg
      rcases a with ⟨x, sa⟩
      rcases b with ⟨y, sb⟩
      rcases d with ⟨z, sd⟩
      simp only at ha hb hd
      subst ha hb hd
      simp [goodCode, encP, encN, writeValues, encodeClause, writeList, encodeLiteral,
        SSR.writeNat_eq, SSR.ones, writeNat]
    · rw [cite_neg (fun h => hg (hgood.1 h)), if_neg hg]
      simp [writeValues, encodeClause, writeList, writeNat]

/-! #### The clause loop -/

theorem writeValues_append' {α : Type} (enc : α → List Bool) :
    ∀ xs ys : List α, writeValues enc (xs ++ ys) = writeValues enc xs ++ writeValues enc ys
  | [], ys => rfl
  | x :: xs, ys => by simp [writeValues, writeValues_append' enc xs ys]

/-- One round: translate the clause at the front of the unread word. -/
noncomputable def tStep : List Bool → List Bool :=
  accStep (fun r => pairSnd (SSR.clauseE r)) (fun s => pairSnd s ++ tCode (pairFst s))

theorem iterate_tStep : ∀ (φ : CNF), IsThreeCNF φ → ∀ (rest acc : List Bool),
    iterate tStep φ.length (pairWords (writeValues encodeClause φ ++ rest) acc) =
      pairWords rest (acc ++ writeValues encodeClause (φ.flatMap tVal))
  | [], _, rest, acc => by simp [iterate, writeValues]
  | c :: φ, h3, rest, acc => by
    have hc : c.length ≤ 3 := h3 c List.mem_cons_self
    have hφ : IsThreeCNF φ := fun d hd => h3 d (List.mem_cons_of_mem _ hd)
    simp only [List.length_cons, iterate]
    have e : writeValues encodeClause (c :: φ) ++ rest =
        encodeClause c ++ (writeValues encodeClause φ ++ rest) := by
      simp [writeValues]
    rw [e, show tStep (pairWords (encodeClause c ++ (writeValues encodeClause φ ++ rest)) acc) =
        pairWords (writeValues encodeClause φ ++ rest) (acc ++ writeValues encodeClause (tVal c)) by
      simp [tStep, accStep, SSR.clauseE_eq, SSR.rdClause_encode hc, tCode_encode c hc],
      iterate_tStep φ hφ]
    simp [List.flatMap_cons, writeValues_append']

theorem polyTime_tLoop : PolyTime (iterW tStep) :=
  polyTime_accLoop (q := fun n => 9 * n + 40)
    (polyTime_comp polyTime_pairSnd SSR.polyTime_clauseE)
    (PolyTime.append polyTime_pairSnd (polyTime_comp polyTime_tCode polyTime_pairFst))
    (fun a => by rw [SSR.clauseE_eq]; simpa using SSR.rdClause_snd_le a)
    ((PolynomialBound.constant 9).mul PolynomialBound.identity |>.add
      (PolynomialBound.constant 40))
    (fun m n h => by simp only; omega)
    (fun s => by simpa using length_tCode_le (pairFst s))

/-- **The translation**: from the code of `φ`, the code of `φ.flatMap tVal`. -/
noncomputable def tWord (w : List Bool) : List Bool :=
  SSR.nOnes w ++ SSR.nOnes w ++ SSR.nOnes w ++ SSR.nOnes w ++ [false] ++
    pairSnd (iterW tStep (pairWords (pairWords (rest0 w) []) (SSR.nOnes w)))

theorem polyTime_tWord : PolyTime tWord :=
  PolyTime.append (PolyTime.append (PolyTime.append (PolyTime.append (PolyTime.append
    SSR.polyTime_nOnes SSR.polyTime_nOnes) SSR.polyTime_nOnes) SSR.polyTime_nOnes)
    (polyTime_const [false]))
    (polyTime_comp polyTime_pairSnd (polyTime_comp polyTime_tLoop
      (polyTime_pair (polyTime_pair polyTime_rest0 (polyTime_const [])) SSR.polyTime_nOnes)))

theorem tWord_encode (φ : CNF) (h3 : IsThreeCNF φ) : tWord (encode φ) = encode (φ.flatMap tVal) := by
  have e : encode φ = writeNat φ.length ++ writeValues encodeClause φ := rfl
  have hit := iterate_tStep φ h3 [] []
  rw [List.append_nil] at hit
  simp only [tWord, e, nOnes_writeNat, rest0_writeNat, iterW, pairFst_pairWords,
    pairSnd_pairWords, SSR.ones, List.length_replicate, hit, List.nil_append]
  rw [show encode (φ.flatMap tVal) = writeNat (φ.flatMap tVal).length ++
    writeValues encodeClause (φ.flatMap tVal) from rfl, length_flatMap_tVal, SSR.writeNat_eq,
    SSR.ones, show 4 * φ.length = φ.length + φ.length + φ.length + φ.length by omega]
  simp only [List.replicate_add, List.append_assoc]

/-! ### Membership -/

theorem oneInThreeSAT_iff (w : List Bool) :
    OneInThreeSAT w ↔ encode (SSR.parse w) = w ∧ SAT.SAT (tWord w) := by
  constructor
  · rintro ⟨f, rfl, hp, hs⟩
    have h3 : IsThreeCNF f := fun c hc => (hp c hc).1.le
    rw [SSR.parse_encode h3, tWord_encode f h3, SAT_encode_iff, satisfiable_flatMap_tVal_iff]
    exact ⟨rfl, hp, hs⟩
  · rintro ⟨hv, hs⟩
    have h3 := SSR.three_parse w
    rw [← hv] at hs ⊢
    rw [tWord_encode _ h3, SAT_encode_iff, satisfiable_flatMap_tVal_iff] at hs
    exact (oneInThreeSAT_encode_iff _).2 hs

/-- **Positive 1-in-3-SAT is in NP.** -/
theorem oneInThreeSAT_inNP : InNP OneInThreeSAT :=
  inNP_congr (fun w => (oneInThreeSAT_iff w).symm)
    (inNP_and_comp SSR.inP_valid polyTime_tWord sat_inNP)

end PNP.Machine.Atom
end

/-! ## Source file `CobhamLean/Machine/Atom/Hardness.lean` (module `CobhamLean.Machine.Atom.Hardness`). -/

section
/-!
# Every NP language reduces to positive 1-in-3-SAT

The vendored proof that exactly-3-SAT is NP-hard (`Complexity.Restricted.polyRed_exactThreeSAT`)
turns the Cook–Levin clause program `P` of an NP language into the program `exactProgram P`,
which emits an exactly-3 CNF formula equisatisfiable with that of `P`. Here every `clause` node
of `exactProgram P` is replaced (`Complexity.Restricted.mapClauses`) by the nine-clause gadget
`gadgetG`, whose variable indices are arithmetic expressions (`+`, `*`) in the indices of the
clause. The emitted formula is `F.flatMap gadgetVal`, where `F` is the formula emitted by
`exactProgram P` (`oneProgram_emit`), and the verified emitter compiler
(`Complexity.StackTableauEmitter.polyTime_emitter`) makes the reduction polynomial-time in the
vendored machine model.

* `polyRed_oneInThreeSAT`: `InNP L → PolyRed L OneInThreeSAT`;
* `exactThreeSAT_polyRed_oneInThreeSAT`, `threeSAT_polyRed_oneInThreeSAT`: the instances for
  exactly-3-SAT and 3-SAT.
-/

namespace PNP.Machine.Atom

open Complexity Complexity.SAT Complexity.StackTableauEmitter Complexity.Restricted

/-! ### The gadget as a clause program -/

/-- `8 x`. -/
def eightE {n : ℕ} (x : NumExpr n) : NumExpr n := .mul (.const 8) x

/-- The expression of `litVar`. -/
def litVarE {n : ℕ} (l : LiteralExpr n) : NumExpr n :=
  if l.positive then eightE l.index else .add (eightE l.index) (.const 1)

/-- The expression of `litCVar`. -/
def litCVarE {n : ℕ} (l : LiteralExpr n) : NumExpr n :=
  if l.positive then .add (eightE l.index) (.const 1) else eightE l.index

/-- The expression of `pi`. -/
def piE {n : ℕ} (x y : NumExpr n) : NumExpr n := .add (.mul (.add x y) (.add x y)) y

/-- The expression of `clauseCode`. -/
def codeE {n : ℕ} (a b c : LiteralExpr n) : NumExpr n :=
  .add (eightE (piE a.index (piE b.index c.index)))
    (.const (signCode a.positive b.positive c.positive))

/-- The expression of `auxVar`. -/
def auxE {n : ℕ} (q : NumExpr n) (j : ℕ) : NumExpr n :=
  .add (eightE (.add (.mul (.const 4) q) (.const j))) (.const 2)

/-- A positive literal expression. -/
def posE {n : ℕ} (e : NumExpr n) : LiteralExpr n := ⟨e, true⟩

/-- The constant `kVar j`. -/
def kE {n : ℕ} (j : ℕ) : LiteralExpr n := posE (.const (kVar j))

/-- **The gadget program** of a clause node. -/
def gadgetG (n : ℕ) : List (LiteralExpr n) → ClauseProgram n
  | [a, b, c] => clausesProg
    [[kE 0, kE 1, kE 2], [kE 0, kE 1, kE 3], [kE 2, kE 3, kE 4],
      [posE (eightE a.index), posE (.add (eightE a.index) (.const 1)), kE 2],
      [posE (eightE b.index), posE (.add (eightE b.index) (.const 1)), kE 2],
      [posE (eightE c.index), posE (.add (eightE c.index) (.const 1)), kE 2],
      [posE (litCVarE a), posE (auxE (codeE a b c) 0), posE (auxE (codeE a b c) 1)],
      [posE (auxE (codeE a b c) 1), posE (litVarE b), posE (auxE (codeE a b c) 2)],
      [posE (auxE (codeE a b c) 2), posE (auxE (codeE a b c) 3), posE (litCVarE c)]]
  | [] => .clause []
  | [a] => .clause [a]
  | [a, b] => .clause [a, b]
  | a :: b :: c :: d :: rest => .clause (a :: b :: c :: d :: rest)

theorem eval_litVarE {n : ℕ} (l : LiteralExpr n) (env : Env n) :
    (litVarE l).eval env = litVar (l.eval env) := by
  unfold litVarE litVar
  cases h : l.positive <;> simp [eightE, NumExpr.eval, LiteralExpr.eval, h]

theorem eval_litCVarE {n : ℕ} (l : LiteralExpr n) (env : Env n) :
    (litCVarE l).eval env = litCVar (l.eval env) := by
  unfold litCVarE litCVar
  cases h : l.positive <;> simp [eightE, NumExpr.eval, LiteralExpr.eval, h]

theorem eval_auxE_codeE {n : ℕ} (a b c : LiteralExpr n) (j : ℕ) (env : Env n) :
    (auxE (codeE a b c) j).eval env =
      auxVar (clauseCode (a.eval env) (b.eval env) (c.eval env)) j := by
  simp [auxE, codeE, piE, eightE, NumExpr.eval, auxVar, clauseCode, pi, LiteralExpr.eval]

theorem gadgetG_emit (n : ℕ) (lits : List (LiteralExpr n)) (input : List Bool) (env : Env n) :
    (gadgetG n lits).emit input env = gadgetVal (lits.map (fun l => l.eval env)) := by
  match lits with
  | [a, b, c] =>
    simp only [gadgetG, emit_clausesProg, List.map_cons, List.map_nil, gadgetVal]
    simp only [posE, kE, LiteralExpr.eval, eval_litVarE, eval_litCVarE, eval_auxE_codeE]
    simp [NumExpr.eval, eightE, LiteralExpr.eval]
  | [] => rfl
  | [a] => rfl
  | [a, b] => rfl
  | a :: b :: c :: d :: rest => rfl

/-- **The reduction program**: the gadget at every clause node of `exactProgram P`. -/
def oneProgram (P : ClauseProgram 1) : ClauseProgram 1 := mapClauses gadgetG (exactProgram P)

theorem oneProgram_emit (P : ClauseProgram 1) (input : List Bool) (env : Env 1) :
    (oneProgram P).emit input env = ((exactProgram P).emit input env).flatMap gadgetVal :=
  emit_mapClauses gadgetG gadgetVal gadgetG_emit input (exactProgram P) env

/-! ### The reduction -/

/-- **Every NP language reduces to positive 1-in-3-SAT** in polynomial time. -/
theorem polyRed_oneInThreeSAT {L : Language} (hL : InNP L) : PolyRed L OneInThreeSAT := by
  obtain ⟨P, hP⟩ := CookLevinEmitter.inNP_emitter hL
  refine ⟨fun input => SAT.encode ((oneProgram P).emit input (CookLevinEmitter.inputEnv input)),
    StackTableauEmitter.polyTime_emitter (oneProgram P), ?_⟩
  intro input
  obtain ⟨h3, hsat⟩ := exactProgram_correct P input
  have hlen : ∀ c ∈ (exactProgram P).emit input (CookLevinEmitter.inputEnv input),
      c.length = 3 := fun c hc => (h3 c hc).1
  rw [hP input, SAT.SAT_encode_iff, ← hsat]
  dsimp only
  rw [oneProgram_emit, oneInThreeSAT_encode_iff,
    satisfiable_iff_gadget hlen]
  exact ⟨fun hs => ⟨isPositiveThreeCNF_flatMap_gadget hlen, hs⟩, fun h => h.2⟩

theorem exactThreeSAT_polyRed_oneInThreeSAT : PolyRed SAT.ExactThreeSAT OneInThreeSAT :=
  polyRed_oneInThreeSAT Complexity.exactThreeSAT_inNP

theorem threeSAT_polyRed_oneInThreeSAT : PolyRed SAT.ThreeSAT OneInThreeSAT :=
  polyRed_oneInThreeSAT Complexity.threeSAT_inNP

/-- Positive 1-in-3-SAT is NP-hard. -/
theorem oneInThreeSAT_npHard : NPHard OneInThreeSAT := fun _ hA => polyRed_oneInThreeSAT hA

end PNP.Machine.Atom
end

/-! ## Source file `CobhamLean/Machine/AtomOneInThree.lean` (module `CobhamLean.Machine.AtomOneInThree`). -/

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

/-- **Positive 1-in-3-SAT is NP-complete** (vendored machine model). -/
theorem oneInThreeSAT_np_complete : NPComplete OneInThreeSAT :=
  ⟨oneInThreeSAT_inNP, oneInThreeSAT_npHard⟩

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

/-- Non-vacuity: the one-clause formula `R(x₀, x₁, x₂)` is in the language. -/
example : OneInThreeSAT (SAT.encode [[P 0, P 1, P 2]]) := by
  refine (oneInThreeSAT_encode_iff _).2 ⟨fun c hc => ?_, fun v => v == 0, fun c hc => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    rw [exactlyOne_pos]
    decide

/-- The language is not trivial: `R(x₀,x₁,x₂) ∧ R(x₀,x₁,x₃) ∧ R(x₂,x₃,x₄) ∧ R(x₀,x₁,x₄)` has no
1-in-3 assignment (the first two give `x₂ = x₃`, the third then `x₂ = 0`, `x₄ = 1`, and the
first and last disagree on `x₀ + x₁`). -/
example : ¬ OneInThreeSatisfiable [[P 0, P 1, P 2], [P 0, P 1, P 3], [P 2, P 3, P 4],
    [P 0, P 1, P 4]] := by
  rintro ⟨a, ha⟩
  have h1 := (exactlyOne_pos a 0 1 2).1 (ha _ (by simp))
  have h2 := (exactlyOne_pos a 0 1 3).1 (ha _ (by simp))
  have h3 := (exactlyOne_pos a 2 3 4).1 (ha _ (by simp))
  have h4 := (exactlyOne_pos a 0 1 4).1 (ha _ (by simp))
  revert h1 h2 h3 h4
  cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> cases a 4 <;> decide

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

end
