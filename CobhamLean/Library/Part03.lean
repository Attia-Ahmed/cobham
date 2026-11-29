/-
Copyright (c) 2026 Attia Ahmed.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import CobhamLean.Library.Part02

/-!
# Generated library, part 3 of 6

Source files CobhamLean/Vendor/Complexity/StackThreeSATReduction.lean to CobhamLean/Machine/SubsetSumXor.lean of the generated library (see `CobhamLean.Library` for the bundle notes, licences and the full list), in dependency order; this part imports the previous one, so every source file sees all earlier ones.
-/

@[expose] public section

/-! ## Source file `CobhamLean/Vendor/Complexity/StackThreeSATReduction.lean` (module `CobhamLean.Vendor.Complexity.StackThreeSATReduction`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackThreeSATReduction.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-! A total polynomial-time Karp reduction from SAT to 3-SAT, implemented by
an explicit finite one-tape transducer through the checked stack compiler. -/

@[expose] public section
namespace Complexity

/-- Polynomial runtime of the complete finite reduction program, on every word. -/
theorem stackThreeSAT_polyTime : PolyTime StackThreeSAT.reduceWord := by
  apply StackCompile.polyTime_of_stack StackThreeSAT.machine (powerBound 4096 4)
    (PolynomialBound.power 4096 4)
  intro input
  obtain ⟨out, hr, ho⟩ := StackThreeSAT.machine_runs input
  exact ⟨4096 * (input.length + 1) ^ 4, out, Nat.le_refl _, hr, ho⟩

/-- The independent implication-chain function is computed in polynomial time. -/
theorem chainThreeSAT_polyTime : PolyTime ChainThreeSAT.reduceWord :=
  polyTime_congr StackThreeSATSemantics.reduceWord_eq stackThreeSAT_polyTime

/-- A total Karp reduction, including all malformed encodings. -/
theorem sat_polyRed_threeSAT : PolyRed SAT.SAT SAT.ThreeSAT :=
  ⟨ChainThreeSAT.reduceWord, chainThreeSAT_polyTime, ChainThreeSAT.reduceWord_correct⟩

end Complexity
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/SATVerifier.lean` (module `CobhamLean.Vendor.Complexity.SATVerifier`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/SATVerifier.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Finite certificates for SAT and 3-SAT

The executable verifiers below decode an input word and evaluate the resulting
formula using a finite Boolean certificate. Missing certificate positions have
value `false`. Every satisfying assignment has a finite certificate agreeing on
all occurring variables. This file proves semantic correctness and certificate
length bounds only; no machine running-time claim is made.
-/

@[expose] public section

namespace Complexity.SATVerifier

open Complexity.SAT

/-- Interpret a finite certificate as an assignment, defaulting to false. -/
def assignment (certificate : Word) : Assignment :=
  fun i => certificate[i]?.getD false

/-- Restrict an assignment to its first `n` values. -/
def certificateOf (a : Assignment) (n : Nat) : Word :=
  List.ofFn (fun i : Fin n => a i.val)

@[simp] theorem certificateOf_length (a : Assignment) (n : Nat) :
    (certificateOf a n).length = n := by
  simp [certificateOf]

theorem assignment_certificateOf (a : Assignment) {n i : Nat} (h : i < n) :
    assignment (certificateOf a n) i = a i := by
  simp [assignment, certificateOf, h]

theorem evalCNF_certificateOf (a : Assignment) (f : CNF) :
    evalCNF (assignment (certificateOf a (variableBound f))) f = evalCNF a f := by
  apply Complexity.ThreeSAT.evalCNF_agrees (Complexity.ThreeSAT.input_below_bound f)
  intro i hi
  exact assignment_certificateOf a hi

/-- Decode a word and check its clauses under the finite certificate. -/
def verify (input certificate : Word) : Bool :=
  match decode input with
  | none => false
  | some f => evalCNF (assignment certificate) f

@[simp] theorem verify_encode (f : CNF) (certificate : Word) :
    verify (encode f) certificate = evalCNF (assignment certificate) f := by
  simp [verify]

theorem verify_rejects_malformed {input : Word} (h : decode input = none)
    (certificate : Word) : verify input certificate = false := by
  simp [verify, h]

theorem verify_sound {input certificate : Word}
    (h : verify input certificate = true) : SAT input := by
  cases hd : decode input with
  | none => simp [verify, hd] at h
  | some f =>
    exact (SAT_iff_decode input).mpr
      ⟨f, hd, assignment certificate, by simpa [verify, hd] using h⟩

theorem verify_complete_encoded {f : CNF} (h : Satisfiable f) :
    ∃ certificate : Word,
      certificate.length = variableBound f ∧ verify (encode f) certificate = true := by
  obtain ⟨a, ha⟩ := h
  refine ⟨certificateOf a (variableBound f), certificateOf_length .., ?_⟩
  simpa [evalCNF_certificateOf] using ha

/-- Every SAT instance has a certificate no longer than its binary encoding. -/
theorem verify_complete {input : Word} (h : SAT input) :
    ∃ certificate : Word,
      certificate.length ≤ input.length ∧ verify input certificate = true := by
  obtain ⟨f, hf, hs⟩ := (SAT_iff_decode input).mp h
  have hinput := (Complexity.SAT.decode_eq_some_iff input f).mp hf
  obtain ⟨certificate, hlen, hc⟩ := verify_complete_encoded hs
  refine ⟨certificate, ?_, ?_⟩
  · rw [hlen, hinput]
    exact Complexity.SATBounds.variableBound_le_encode_length f
  · simpa [hinput] using hc

/-- Semantic certificate characterization; machine runtime remains separate. -/
theorem SAT_iff_exists_certificate (input : Word) :
    SAT input ↔ ∃ certificate : Word,
      certificate.length ≤ input.length ∧ verify input certificate = true := by
  constructor
  · exact verify_complete
  · rintro ⟨certificate, _, hc⟩
    exact verify_sound hc

/-- Check the clause-width condition and satisfiability certificate together. -/
def verifyThree (input certificate : Word) : Bool :=
  match decode input with
  | none => false
  | some f => f.all (fun c => decide (c.length ≤ 3)) && evalCNF (assignment certificate) f

theorem verifyThree_rejects_malformed {input : Word} (h : decode input = none)
    (certificate : Word) : verifyThree input certificate = false := by
  simp [verifyThree, h]

theorem verifyThree_sound {input certificate : Word}
    (h : verifyThree input certificate = true) : ThreeSAT input := by
  cases hd : decode input with
  | none => simp [verifyThree, hd] at h
  | some f =>
    have hh : f.all (fun c => decide (c.length ≤ 3)) = true ∧
        evalCNF (assignment certificate) f = true := by
      simpa [verifyThree, hd] using h
    refine (ThreeSAT_iff_decode input).mpr ⟨f, hd, ?_, assignment certificate, hh.2⟩
    simpa [IsThreeCNF] using hh.1

theorem verifyThree_complete_encoded {f : CNF}
    (h₃ : IsThreeCNF f) (hs : Satisfiable f) :
    ∃ certificate : Word, certificate.length = variableBound f ∧
      verifyThree (encode f) certificate = true := by
  obtain ⟨a, ha⟩ := hs
  refine ⟨certificateOf a (variableBound f), certificateOf_length .., ?_⟩
  have hall : f.all (fun c => decide (c.length ≤ 3)) = true := by
    simpa [IsThreeCNF] using h₃
  simp [verifyThree, hall, evalCNF_certificateOf, ha]

/-- Every 3-SAT instance has a certificate no longer than its binary encoding. -/
theorem verifyThree_complete {input : Word} (h : ThreeSAT input) :
    ∃ certificate : Word,
      certificate.length ≤ input.length ∧ verifyThree input certificate = true := by
  obtain ⟨f, hf, h₃, hs⟩ := (ThreeSAT_iff_decode input).mp h
  have hinput := (Complexity.SAT.decode_eq_some_iff input f).mp hf
  obtain ⟨certificate, hlen, hc⟩ := verifyThree_complete_encoded h₃ hs
  refine ⟨certificate, ?_, ?_⟩
  · rw [hlen, hinput]
    exact Complexity.SATBounds.variableBound_le_encode_length f
  · simpa [hinput] using hc

/-- Semantic certificate characterization; machine runtime remains separate. -/
theorem ThreeSAT_iff_exists_certificate (input : Word) :
    ThreeSAT input ↔ ∃ certificate : Word,
      certificate.length ≤ input.length ∧ verifyThree input certificate = true := by
  constructor
  · exact verifyThree_complete
  · rintro ⟨certificate, _, hc⟩
    exact verifyThree_sound hc

end Complexity.SATVerifier
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackLiteral.lean` (module `CobhamLean.Vendor.Complexity.StackLiteral`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackLiteral.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-! A literal parser/evaluator using only individual stack operations. -/

@[expose] public section

namespace Complexity.StackLiteral

open Complexity.StackProgram
open Complexity.StackMachine (Registers branch)
open Complexity.StackWords (set_overwrite set_unchanged)
open Complexity.SAT (Literal writeNat encodeLiteral)

inductive Label where
  | start | scan (positive : Bool) | drop (positive : Bool) | test (positive : Bool)
  | yes | success | failure
  deriving DecidableEq, Repr

def encoding : Encoding Label where
  states := 9
  encode := fun q => match q with
    | .start => 0 | .scan false => 1 | .scan true => 2
    | .drop false => 3 | .drop true => 4 | .test false => 5 | .test true => 6
    | .yes => 7 | .success => 8 | .failure => 9
  decode := fun q => if q = 0 then .start else if q = 1 then .scan false
    else if q = 2 then .scan true else if q = 3 then .drop false
    else if q = 4 then .drop true else if q = 5 then .test false
    else if q = 6 then .test true else if q = 7 then .yes
    else if q = 8 then .success else .failure
  decode_encode := by intro q; cases q with
    | start | yes | success | failure => rfl
    | scan b | drop b | test b => cases b <;> rfl

def value (positive : Bool) (word : List Bool) (index : Nat) : Bool :=
  Complexity.SAT.evalLiteral (Complexity.SATVerifier.assignment word) ⟨index, positive⟩

theorem value_tail (positive : Bool) (word : List Bool) (index : Nat) :
    value positive word.tail index = value positive word (index + 1) := by
  cases word <;> simp [value, Complexity.SAT.evalLiteral, Complexity.SATVerifier.assignment]

/-- The work register initially contains the finite assignment certificate. -/
def core {k : Nat} (input work flag : Fin (k + 1)) : Program k Label where
  start := .start
  code := fun q => match q with
    | .start => .pop input .failure (.scan false) (.scan true)
    | .scan positive => .pop input .failure (.test positive) (.drop positive)
    | .drop positive => .pop work (.scan positive) (.scan positive) (.scan positive)
    | .test positive => if positive then .peek work .success .success .yes
      else .peek work .yes .yes .success
    | .yes => .push flag true .success
    | .success => .halt true
    | .failure => .halt false

theorem exec_test {k : Nat} (input work flag : Fin (k + 1))
    (positive : Bool) (r : Registers k) :
    Exec (core input work flag) (.test positive) r
      (2 + if value positive (r work) 0 then 1 else 0)
      (true, StackMachine.set r flag
        (if value positive (r work) 0 then true :: r flag else r flag)) := by
  cases positive <;> cases hw : r work with
  | nil =>
    simp [value, Complexity.SAT.evalLiteral, Complexity.SATVerifier.assignment]
    first
    | exact .next (q' := .success) (r' := r)
        (by simp [StackProgram.step, core, hw, branch]) (.halt rfl)
    | exact .next (q' := .yes) (r' := r)
        (by simp [StackProgram.step, core, hw, branch])
        (.next (q' := .success) (r' := StackMachine.set r flag (true :: r flag)) rfl (.halt rfl))
  | cons b tail =>
    cases b <;>
      simp [value, Complexity.SAT.evalLiteral, Complexity.SATVerifier.assignment]
    all_goals first
    | exact .next (q' := .success) (r' := r)
        (by simp [StackProgram.step, core, hw, branch]) (.halt rfl)
    | exact .next (q' := .yes) (r' := r)
        (by simp [StackProgram.step, core, hw, branch])
        (.next (q' := .success) (r' := StackMachine.set r flag (true :: r flag)) rfl (.halt rfl))

def finish {k : Nat} (input work flag : Fin (k + 1)) (positive : Bool)
    (r : Registers k) (index : Nat) (rest : List Bool) : Registers k :=
  StackMachine.set (StackMachine.set (StackMachine.set r input rest) work ((r work).drop index)) flag
    (if value positive (r work) index then true :: r flag else r flag)

theorem finish_scan_step {k : Nat} (input work flag : Fin (k + 1))
    (_hiw : input ≠ work) (hif : input ≠ flag) (hwf : work ≠ flag)
    (positive : Bool) (r : Registers k) (index : Nat) (rest : List Bool) :
    finish input work flag positive
      (StackMachine.set (StackMachine.set r input (writeNat index ++ rest)) work (r work).tail)
      index rest = finish input work flag positive r (index + 1) rest := by
  funext a
  by_cases hf : a = flag
  · subst a
    simp [finish, Ne.symm hif, Ne.symm hwf, value_tail]
  · by_cases hw : a = work
    · subst a
      simp [finish, hf, List.drop_tail]
    · by_cases hi : a = input
      · subst a
        simp [finish, hf, hw]
      · simp [finish, StackMachine.set, hf, hw, hi]

theorem exec_scan_encoded {k : Nat} (input work flag : Fin (k + 1))
    (hiw : input ≠ work) (hif : input ≠ flag) (hwf : work ≠ flag)
    (positive : Bool) (index : Nat) (rest : List Bool) (r : Registers k)
    (hr : r input = writeNat index ++ rest) :
    Exec (core input work flag) (.scan positive) r
      (2 * index + 3 + if value positive (r work) index then 1 else 0)
      (true, finish input work flag positive r index rest) := by
  induction index generalizing r with
  | zero =>
    have hpop : StackProgram.step (core input work flag) (.scan positive) r =
        .inr (.test positive, StackMachine.set r input rest) := by
      simp [StackProgram.step, core, hr, writeNat, branch]
    have ht := exec_test input work flag positive (StackMachine.set r input rest)
    have hh := Exec.next hpop ht
    have hf : finish input work flag positive r 0 rest =
        StackMachine.set (StackMachine.set r input rest) flag
          (if value positive (r work) 0 then true :: r flag else r flag) := by
      have hsame : (StackMachine.set r input rest) work = r work := by simp [Ne.symm hiw]
      simp only [finish, List.drop_zero]
      rw [← hsame, set_unchanged]
    simp [Ne.symm hiw, Ne.symm hif] at hh
    rw [hf]
    have hcost : (2 + if value positive (r work) 0 then 1 else 0) + 1 =
        2 * 0 + 3 + (if value positive (r work) 0 then 1 else 0) := by omega
    rw [hcost] at hh
    exact hh
  | succ index ih =>
    let r' := StackMachine.set (StackMachine.set r input (writeNat index ++ rest)) work (r work).tail
    have hr' : r' input = writeNat index ++ rest := by simp [r', hiw]
    have ht := ih r' hr'
    have hpop : StackProgram.step (core input work flag) (.scan positive) r =
        .inr (.drop positive, StackMachine.set r input (writeNat index ++ rest)) := by
      simp [StackProgram.step, core, hr, writeNat, branch]
    have hdrop : StackProgram.step (core input work flag) (.drop positive)
        (StackMachine.set r input (writeNat index ++ rest)) = .inr (.scan positive, r') := by
      simp [StackProgram.step, core, r', Ne.symm hiw, branch]
      cases r work with
      | nil => rfl
      | cons b tail => cases b <;> rfl
    have hh := Exec.next hpop (Exec.next hdrop ht)
    have hfinish := finish_scan_step input work flag hiw hif hwf positive r index rest
    change finish input work flag positive r' index rest = _ at hfinish
    rw [hfinish] at hh
    have hvalue : value positive (r' work) index = value positive (r work) (index + 1) := by
      simp [r', value_tail]
    rw [hvalue] at hh
    have hcost : 2 * index + 3 + (if value positive (r work) (index + 1) then 1 else 0) + 1 + 1 =
        2 * (index + 1) + 3 + (if value positive (r work) (index + 1) then 1 else 0) := by omega
    rw [hcost] at hh
    exact hh

theorem exec_core_encoded {k : Nat} (input work flag : Fin (k + 1))
    (hiw : input ≠ work) (hif : input ≠ flag) (hwf : work ≠ flag)
    (literal : Literal) (rest : List Bool) (r : Registers k)
    (hr : r input = encodeLiteral literal ++ rest) :
    Exec (core input work flag) .start r
      (2 * literal.var + 4 + if value literal.positive (r work) literal.var then 1 else 0)
      (true, finish input work flag literal.positive r literal.var rest) := by
  let r' := StackMachine.set r input (writeNat literal.var ++ rest)
  have hs : StackProgram.step (core input work flag) .start r = .inr (.scan literal.positive, r') := by
    cases hp : literal.positive <;> simp [StackProgram.step, core, hr, encodeLiteral, hp, branch, r']
  have ht := exec_scan_encoded input work flag hiw hif hwf literal.positive literal.var rest r' (by simp [r'])
  have hh := Exec.next hs ht
  have hf : finish input work flag literal.positive r' literal.var rest =
      finish input work flag literal.positive r literal.var rest := by
    funext a
    by_cases ha : a = flag
    · subst a; simp [finish, r', Ne.symm hiw, Ne.symm hif]
    · by_cases hb : a = work
      · subst a; simp [finish, r', ha, Ne.symm hiw]
      · by_cases hc : a = input
        · subst a; simp [finish, r', ha, hb]
        · simp [finish, r', StackMachine.set, ha, hb, hc]
  rw [hf] at hh
  have hvalue : value literal.positive (r' work) literal.var = value literal.positive (r work) literal.var := by
    simp [r', Ne.symm hiw]
  rw [hvalue] at hh
  have hcost : 2 * literal.var + 3 + (if value literal.positive (r work) literal.var then 1 else 0) + 1 =
      2 * literal.var + 4 + (if value literal.positive (r work) literal.var then 1 else 0) := by omega
  rw [hcost] at hh
  exact hh

def failureFinish {k : Nat} (input work : Fin (k + 1)) (r : Registers k) (n : Nat) : Registers k :=
  StackMachine.set (StackMachine.set r input []) work ((r work).drop n)

theorem exec_scan_malformed {k : Nat} (input work flag : Fin (k + 1)) (hiw : input ≠ work)
    (positive : Bool) (n : Nat) (r : Registers k) (hr : r input = List.replicate n true) :
    Exec (core input work flag) (.scan positive) r (2 * n + 2)
      (false, failureFinish input work r n) := by
  induction n generalizing r with
  | zero =>
    have hf : failureFinish input work r 0 = StackMachine.set r input [] := by
      have hh : (StackMachine.set r input []) work = r work := by simp [Ne.symm hiw]
      simp only [failureFinish, List.drop_zero]
      rw [← hh, set_unchanged]
    rw [hf]
    apply Exec.next (q' := .failure) (r' := StackMachine.set r input [])
    · simp [StackProgram.step, core, hr, branch]
    · exact .halt rfl
  | succ n ih =>
    let r' := StackMachine.set (StackMachine.set r input (List.replicate n true)) work (r work).tail
    have ht := ih r' (by simp [r', hiw])
    have hpop : StackProgram.step (core input work flag) (.scan positive) r =
        .inr (.drop positive, StackMachine.set r input (List.replicate n true)) := by
      simp [StackProgram.step, core, hr, List.replicate_succ, branch]
    have hdrop : StackProgram.step (core input work flag) (.drop positive)
        (StackMachine.set r input (List.replicate n true)) = .inr (.scan positive, r') := by
      simp [StackProgram.step, core, r', Ne.symm hiw, branch]
      cases r work with
      | nil => rfl
      | cons b tail => cases b <;> rfl
    have hh := Exec.next hpop (Exec.next hdrop ht)
    have hf : failureFinish input work r' n = failureFinish input work r (n + 1) := by
      funext a
      by_cases hw : a = work
      · subst a; simp [failureFinish, r', List.drop_tail]
      · by_cases ha : a = input
        · subst a; simp [failureFinish, r', hw]
        · simp [failureFinish, r', StackMachine.set, hw, ha]
    rw [hf] at hh
    simpa [Nat.mul_add, Nat.add_assoc] using hh

theorem exec_core_empty {k : Nat} (input work flag : Fin (k + 1))
    (r : Registers k) (hr : r input = []) : Exec (core input work flag) .start r 2 (false, r) := by
  have hset : StackMachine.set r input [] = r := by rw [← hr, set_unchanged]
  apply Exec.next (q' := .failure) (r' := r)
  · simp [StackProgram.step, core, hr, branch, hset]
  · exact .halt rfl

theorem exec_core_malformed {k : Nat} (input work flag : Fin (k + 1)) (hiw : input ≠ work)
    (positive : Bool) (n : Nat) (r : Registers k)
    (hr : r input = positive :: List.replicate n true) :
    Exec (core input work flag) .start r (2 * n + 3) (false, failureFinish input work r n) := by
  let r' := StackMachine.set r input (List.replicate n true)
  have hs : StackProgram.step (core input work flag) .start r = .inr (.scan positive, r') := by
    cases positive <;> simp [StackProgram.step, core, hr, branch, r']
  have ht := exec_scan_malformed input work flag hiw positive n r' (by simp [r'])
  have hh := Exec.next hs ht
  have hf : failureFinish input work r' n = failureFinish input work r n := by
    funext a
    by_cases hw : a = work
    · subst a; simp [failureFinish, r', Ne.symm hiw]
    · by_cases ha : a = input
      · subst a; simp [failureFinish, r', hw]
      · simp [failureFinish, r', StackMachine.set, hw, ha]
  rw [hf] at hh
  simpa [Nat.add_assoc] using hh

theorem core_failure {k : Nat} (input work flag : Fin (k + 1)) (hiw : input ≠ work)
    (r : Registers k) (h : Complexity.SAT.readLiteral (r input) = none) :
    ∃ t out, t ≤ 2 * (r input).length + 5 ∧ Exec (core input work flag) .start r t (false, out) := by
  cases hr : r input with
  | nil => exact ⟨2, r, by simp, exec_core_empty input work flag r hr⟩
  | cons positive tail =>
    cases hn : Complexity.SAT.readNat tail with
    | none =>
      have hall := Complexity.StackParse.readNat_none_eq hn
      have hh := exec_core_malformed input work flag hiw positive tail.length r
        (by rw [hr]; exact congrArg (List.cons positive) hall)
      refine ⟨2 * tail.length + 3, _, ?_, hh⟩
      simp only [List.length_cons]
      omega
    | some result => simp [Complexity.SAT.readLiteral, hr, hn] at h

/-- Pairwise distinct register roles for one literal evaluation. -/
structure Valid {k : Nat} (input certificate work scratch flag : Fin (k + 1)) : Prop where
  input_certificate : input ≠ certificate
  input_work : input ≠ work
  input_scratch : input ≠ scratch
  input_flag : input ≠ flag
  certificate_work : certificate ≠ work
  certificate_scratch : certificate ≠ scratch
  certificate_flag : certificate ≠ flag
  work_scratch : work ≠ scratch
  work_flag : work ≠ flag
  scratch_flag : scratch ≠ flag

def literalBody {k : Nat} (input certificate work scratch flag : Fin (k + 1)) :=
  seq (Complexity.StackWords.copy certificate work scratch) (core input work flag)

def literalEncoding := Complexity.StackWords.copyMapEncoding.sum encoding

def bodyFinish {k : Nat} (input certificate work flag : Fin (k + 1)) (r : Registers k)
    (l : Literal) (rest : List Bool) : Registers k :=
  StackMachine.set (StackMachine.set (StackMachine.set r input rest) work ((r certificate).drop l.var)) flag
    (if Complexity.SAT.evalLiteral (Complexity.SATVerifier.assignment (r certificate)) l
      then true :: r flag else r flag)

theorem finish_copy {k : Nat} (input certificate work scratch flag : Fin (k + 1))
    (h : Valid input certificate work scratch flag) (r : Registers k) (l : Literal) (rest : List Bool) :
    finish input work flag l.positive (StackMachine.set r work (r certificate)) l.var rest =
      bodyFinish input certificate work flag r l rest := by
  cases l with
  | mk n positive =>
    funext a
    by_cases hf : a = flag
    · subst a
      simp [finish, bodyFinish, value, Ne.symm h.work_flag]
    · by_cases hw : a = work
      · subst a; simp [finish, bodyFinish, hf]
      · by_cases hi : a = input
        · subst a; simp [finish, bodyFinish, hf, hw]
        · simp [finish, bodyFinish, StackMachine.set, hf, hw, hi]

theorem literalBody_success {k : Nat} (input certificate work scratch flag : Fin (k + 1))
    (h : Valid input certificate work scratch flag) (r : Registers k) (hempty : r scratch = [])
    (l : Literal) (rest : List Bool) (hr : Complexity.SAT.readLiteral (r input) = some (l, rest)) :
    Exec (literalBody input certificate work scratch flag)
      (literalBody input certificate work scratch flag).start r
      ((r work).length + 5 * (r certificate).length + 6 +
        (2 * l.var + 4 + if Complexity.SAT.evalLiteral (Complexity.SATVerifier.assignment (r certificate)) l then 1 else 0))
      (true, bodyFinish input certificate work flag r l rest) := by
  let r' := StackMachine.set r work (r certificate)
  have hc := Complexity.StackWords.exec_copy certificate work scratch h.certificate_work
    h.certificate_scratch h.work_scratch r hempty
  have hi : r' input = encodeLiteral l ++ rest := by
    simp only [r', StackMachine.set_other r h.input_work]
    exact Complexity.SAT.readLiteral_eq_some hr
  have he := exec_core_encoded input work flag h.input_work h.input_flag h.work_flag l rest r' hi
  have hh := exec_seq (Complexity.StackWords.copy certificate work scratch) (core input work flag) hc he
  have hf := finish_copy input certificate work scratch flag h r l rest
  rw [hf] at hh
  have hv : value l.positive (r' work) l.var =
      Complexity.SAT.evalLiteral (Complexity.SATVerifier.assignment (r certificate)) l := by
    cases l
    simp [r', value]
  rw [hv] at hh
  exact hh

theorem literalBody_failure {k : Nat} (input certificate work scratch flag : Fin (k + 1))
    (h : Valid input certificate work scratch flag) (r : Registers k) (hempty : r scratch = [])
    (bound : Nat) (hi : (r input).length ≤ bound) (hc : (r certificate).length ≤ bound)
    (hw : (r work).length ≤ bound) (hr : Complexity.SAT.readLiteral (r input) = none) :
    ∃ t out, t ≤ 8 * bound + 12 ∧ Exec (literalBody input certificate work scratch flag)
      (literalBody input certificate work scratch flag).start r t (false, out) := by
  let r' := StackMachine.set r work (r certificate)
  have hcopy := Complexity.StackWords.exec_copy certificate work scratch h.certificate_work
    h.certificate_scratch h.work_scratch r hempty
  have hr' : Complexity.SAT.readLiteral (r' input) = none := by simpa [r', h.input_work] using hr
  obtain ⟨t, out, ht, he⟩ := core_failure input work flag h.input_work r' hr'
  have hh := exec_seq (Complexity.StackWords.copy certificate work scratch) (core input work flag) hcopy he
  refine ⟨(r work).length + 5 * (r certificate).length + 6 + t, out, ?_, hh⟩
  simp only [r', StackMachine.set_other r h.input_work] at ht
  omega

theorem literalBody_success_bound {k : Nat} (input certificate work scratch flag : Fin (k + 1))
    (h : Valid input certificate work scratch flag) (r : Registers k) (hempty : r scratch = [])
    (bound : Nat) (hi : (r input).length ≤ bound) (hc : (r certificate).length ≤ bound)
    (hw : (r work).length ≤ bound) (l : Literal) (rest : List Bool)
    (hr : Complexity.SAT.readLiteral (r input) = some (l, rest)) :
    ∃ t, t ≤ 8 * bound + 12 ∧ Exec (literalBody input certificate work scratch flag)
      (literalBody input certificate work scratch flag).start r t
      (true, bodyFinish input certificate work flag r l rest) := by
  have he := literalBody_success input certificate work scratch flag h r hempty l rest hr
  refine ⟨_, ?_, he⟩
  have hinput := Complexity.SAT.readLiteral_eq_some hr
  have hlen := congrArg List.length hinput
  simp only [List.length_append, Complexity.SATBounds.encodeLiteral_length] at hlen
  split <;> omega

theorem bodyFinish_input {k : Nat} (input certificate work scratch flag : Fin (k + 1))
    (h : Valid input certificate work scratch flag) (r : Registers k) (l : Literal) (rest : List Bool) :
    bodyFinish input certificate work flag r l rest input = rest := by
  simp [bodyFinish, h.input_flag, h.input_work]

theorem bodyFinish_work {k : Nat} (input certificate work scratch flag : Fin (k + 1))
    (h : Valid input certificate work scratch flag) (r : Registers k) (l : Literal) (rest : List Bool) :
    bodyFinish input certificate work flag r l rest work = (r certificate).drop l.var := by
  simp [bodyFinish, h.work_flag]

theorem bodyFinish_flag {k : Nat} (input certificate work flag : Fin (k + 1))
    (r : Registers k) (l : Literal) (rest : List Bool) :
    bodyFinish input certificate work flag r l rest flag =
      (if Complexity.SAT.evalLiteral (Complexity.SATVerifier.assignment (r certificate)) l
        then true :: r flag else r flag) := by simp [bodyFinish]

theorem bodyFinish_frame {k : Nat} (input certificate work flag a : Fin (k + 1))
    (hi : a ≠ input) (hw : a ≠ work) (hf : a ≠ flag)
    (r : Registers k) (l : Literal) (rest : List Bool) :
    bodyFinish input certificate work flag r l rest a = r a := by
  simp [bodyFinish, hi, hw, hf]

theorem bodyFinish_certificate {k : Nat} (input certificate work scratch flag : Fin (k + 1))
    (h : Valid input certificate work scratch flag) (r : Registers k) (l : Literal) (rest : List Bool) :
    bodyFinish input certificate work flag r l rest certificate = r certificate :=
  bodyFinish_frame input certificate work flag certificate (Ne.symm h.input_certificate)
    h.certificate_work h.certificate_flag r l rest

theorem bodyFinish_scratch {k : Nat} (input certificate work scratch flag : Fin (k + 1))
    (h : Valid input certificate work scratch flag) (r : Registers k) (l : Literal) (rest : List Bool) :
    bodyFinish input certificate work flag r l rest scratch = r scratch :=
  bodyFinish_frame input certificate work flag scratch (Ne.symm h.input_scratch)
    (Ne.symm h.work_scratch) h.scratch_flag r l rest

/-- A successful literal consumes at least two input bits and adds at most one flag bit. -/
theorem bodyFinish_measure {k : Nat} (input certificate work scratch flag : Fin (k + 1))
    (h : Valid input certificate work scratch flag) (r : Registers k) (l : Literal) (rest : List Bool)
    (hr : Complexity.SAT.readLiteral (r input) = some (l, rest)) :
    (bodyFinish input certificate work flag r l rest input).length +
      (bodyFinish input certificate work flag r l rest flag).length + 1 ≤
      (r input).length + (r flag).length := by
  rw [bodyFinish_input input certificate work scratch flag h, bodyFinish_flag]
  have hlen := congrArg List.length (Complexity.SAT.readLiteral_eq_some hr)
  simp only [List.length_append, Complexity.SATBounds.encodeLiteral_length] at hlen
  split
  · simp only [List.length_cons]
    omega
  · omega

theorem literalBody_runs {k : Nat} (input certificate work scratch flag : Fin (k + 1))
    (h : Valid input certificate work scratch flag) (r : Registers k) (hempty : r scratch = [])
    (bound : Nat) (hi : (r input).length ≤ bound) (hc : (r certificate).length ≤ bound)
    (hw : (r work).length ≤ bound) :
    ∃ t out, t ≤ 8 * bound + 12 ∧ Exec (literalBody input certificate work scratch flag)
      (literalBody input certificate work scratch flag).start r t
      ((Complexity.SAT.readLiteral (r input)).isSome, out) ∧
      ∀ l rest, Complexity.SAT.readLiteral (r input) = some (l, rest) →
        out = bodyFinish input certificate work flag r l rest := by
  cases hr : Complexity.SAT.readLiteral (r input) with
  | none =>
    obtain ⟨t, out, ht, he⟩ := literalBody_failure input certificate work scratch flag h r hempty bound hi hc hw hr
    exact ⟨t, out, ht, by simpa [hr] using he, by intro l rest hp; simp at hp⟩
  | some result =>
    obtain ⟨l, rest⟩ := result
    obtain ⟨t, ht, he⟩ := literalBody_success_bound input certificate work scratch flag h r hempty bound hi hc hw l rest hr
    refine ⟨t, _, ht, by simpa [hr] using he, ?_⟩
    intro l' rest' hp
    have heq : l = l' ∧ rest = rest' := by simpa [hr] using hp
    rcases heq with ⟨rfl, rfl⟩
    rfl

/-- A uniform linear bound in the actual compiled Boolean stack machine. -/
theorem compiled_literalBody_runs {k : Nat} (input certificate work scratch flag : Fin (k + 1))
    (h : Valid input certificate work scratch flag) (r : Registers k) (hempty : r scratch = [])
    (bound : Nat) (hi : (r input).length ≤ bound) (hc : (r certificate).length ≤ bound)
    (hw : (r work).length ≤ bound) :
    ∃ out, StackMachine.run (compile (literalBody input certificate work scratch flag) literalEncoding)
      (8 * bound + 12)
      ⟨(compile (literalBody input certificate work scratch flag) literalEncoding).start, r⟩ =
        some ((Complexity.SAT.readLiteral (r input)).isSome, out) ∧
      ∀ l rest, Complexity.SAT.readLiteral (r input) = some (l, rest) →
        out = bodyFinish input certificate work flag r l rest := by
  obtain ⟨t, out, ht, he, hout⟩ := literalBody_runs input certificate work scratch flag h r hempty bound hi hc hw
  refine ⟨out, ?_, hout⟩
  exact StackMachine.run_mono _ ht _ _ (compile_exec literalEncoding he)

end Complexity.StackLiteral
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackCNFVerifier.lean` (module `CobhamLean.Vendor.Complexity.StackCNFVerifier`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackCNFVerifier.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-! Finite-control CNF verification and counted parser-loop composition. -/

@[expose] public section

namespace Complexity.StackCNFVerifier

open Complexity.StackProgram Complexity.StackWords Complexity.StackParse
open Complexity.StackMachine (Registers branch)
open Complexity.SAT

abbrev Reg := Fin 7
def input : Reg := 0
def certificate : Reg := 1
def outer : Reg := 2
def inner : Reg := 3
def work : Reg := 4
def scratch : Reg := 5
def flag : Reg := 6

structure Bounded (bound : Nat) (cert : Word) (r : Registers 6) : Prop where
  certificate_eq : r certificate = cert
  stack_le : ∀ a, (r a).length ≤ bound
  source_flag : (r input).length + (r flag).length ≤ bound
  scratch_eq : r scratch = []

theorem Bounded.set_counter {bound : Nat} {cert : Word} {r : Registers 6}
    (h : Bounded bound cert r) (j : Reg) (hi : j ≠ input) (hc : j ≠ certificate)
    (hf : j ≠ flag) (hs : j ≠ scratch) (xs : Word) (hlen : xs.length ≤ bound) :
    Bounded bound cert (StackMachine.set r j xs) := by
  constructor
  · simpa [Ne.symm hc] using h.certificate_eq
  · intro a
    by_cases ha : a = j
    · subst a; simpa using hlen
    · simpa [ha] using h.stack_le a
  · simpa [Ne.symm hi, Ne.symm hf] using h.source_flag
  · simpa [Ne.symm hs] using h.scratch_eq

theorem Bounded.clear_flag {bound : Nat} {cert : Word} {r : Registers 6}
    (h : Bounded bound cert r) : Bounded bound cert (StackMachine.set r flag []) := by
  constructor
  · simpa [certificate, flag] using h.certificate_eq
  · intro a
    by_cases ha : a = flag
    · subst a; simp
    · simpa [ha] using h.stack_le a
  · simpa [input, flag] using h.stack_le input
  · simpa [scratch, flag] using h.scratch_eq

theorem Bounded.unary {bound : Nat} {cert : Word} {r : Registers 6}
    (h : Bounded bound cert r) (j : Reg) (hi : j ≠ input) (hc : j ≠ certificate)
    (hf : j ≠ flag) (hs : j ≠ scratch) (n : Nat) (rest : Word)
    (hp : readNat (r input) = some (n, rest)) :
    Bounded bound cert (StackMachine.set (StackMachine.set r input rest) j (List.replicate n true)) := by
  have hlen := congrArg List.length (Complexity.SAT.readNat_eq_some hp)
  simp only [List.length_append, SATBounds.writeNat_length] at hlen
  have hsource := h.source_flag
  have hin := h.stack_le input
  have hb : Bounded bound cert (StackMachine.set r input rest) := by
    constructor
    · simpa [certificate, input] using h.certificate_eq
    · intro a
      by_cases ha : a = input
      · subst a; simp only [StackMachine.set_same]; omega
      · simpa [ha] using h.stack_le a
    · simp only [StackMachine.set_same, StackMachine.set_other _ (by decide : flag ≠ input)]
      omega
    · simpa [scratch, input] using h.scratch_eq
  apply hb.set_counter j hi hc hf hs
  simp only [List.length_replicate]
  omega

def literalProgram := StackLiteral.literalBody input certificate work scratch flag
def literalProgramEncoding := StackLiteral.literalEncoding

theorem literal_valid : StackLiteral.Valid input certificate work scratch flag := by
  constructor <;> decide

theorem Bounded.literal {bound : Nat} {cert : Word} {r : Registers 6}
    (h : Bounded bound cert r) (l : Literal) (rest : Word)
    (hp : readLiteral (r input) = some (l, rest)) :
    Bounded bound cert (StackLiteral.bodyFinish input certificate work flag r l rest) := by
  have hlen := congrArg List.length (Complexity.SAT.readLiteral_eq_some hp)
  simp only [List.length_append, SATBounds.encodeLiteral_length] at hlen
  have hsource := h.source_flag
  have hc := h.stack_le certificate
  constructor
  · simpa [StackLiteral.bodyFinish, certificate, input, work, flag] using h.certificate_eq
  · intro a
    by_cases hf : a = flag
    · subst a
      simp only [StackLiteral.bodyFinish, StackMachine.set_same]
      split <;> (try simp only [List.length_cons]) <;> omega
    · by_cases hw : a = work
      · subst a
        simp only [StackLiteral.bodyFinish, StackMachine.set_other _ hf, StackMachine.set_same,
          List.length_drop]
        omega
      · by_cases hi : a = input
        · subst a
          simp only [StackLiteral.bodyFinish, StackMachine.set_other _ hf,
            StackMachine.set_other _ hw, StackMachine.set_same]
          omega
        · simpa [StackLiteral.bodyFinish, hf, hw, hi] using h.stack_le a
  · simp only [StackLiteral.bodyFinish, StackMachine.set_same,
      StackMachine.set_other _ (by decide : input ≠ flag),
      StackMachine.set_other _ (by decide : input ≠ work)]
    split <;> (try simp only [List.length_cons]) <;> omega
  · simpa [StackLiteral.bodyFinish, scratch, input, work, flag] using h.scratch_eq

/-- A predicate on the current top-level input and a terminating run's result. -/
def ParserResult {S : Type} (view : Registers 6 → S) (parse : S → Option S) (r : Registers 6)
    (b : Bool) (out : Registers 6) : Prop :=
  match parse (view r) with
  | none => b = false
  | some rest => b = true ∧ view out = rest

def repeatParser {S : Type} (parse : S → Option S) : Nat → S → Option S
  | 0, w => some w
  | n + 1, w => do
      let rest ← parse w
      repeatParser parse n rest

/-- Counted loops implement parser iteration, including early failure.

`I` is an explicitly supplied loop invariant.  The body must preserve its
counter on successful parsing; all decrement instructions belong to the loop.
-/
theorem whileCounter_parser {L S : Type} (body : Program 6 L)
    (j : Reg) (view : Registers 6 → S) (parse : S → Option S)
    (hview : ∀ r tail, view (StackMachine.set r j tail) = view r)
    (I : Registers 6 → Prop) (cost : Nat)
    (hpop : ∀ r tail, I r → r j = true :: tail → I (StackMachine.set r j tail))
    (hbody : ∀ r, I r → ∃ t b out,
      t ≤ cost ∧ Exec body body.start r t (b, out) ∧
      ParserResult view parse r b out ∧ (b = true → I out ∧ out j = r j))
    (n : Nat) (r : Registers 6) (hr : r j = List.replicate n true) (hI : I r) :
    ∃ t b out, t ≤ n * (cost + 1) + 2 ∧
      Exec (whileCounter j body) (.inl false) r t (b, out) ∧
      ParserResult view (repeatParser parse n) r b out ∧
      (b = true → I out ∧ out j = []) := by
  induction n generalizing r with
  | zero =>
    refine ⟨2, true, r, by simp, exec_whileCounter_done j body r (by simpa using hr), ?_, ?_⟩
    · simp [ParserResult, repeatParser]
    · intro _; exact ⟨hI, by simpa using hr⟩
  | succ n ih =>
    let r' := StackMachine.set r j (List.replicate n true)
    have hrcons : r j = true :: List.replicate n true := by simpa [List.replicate_succ] using hr
    have hI' : I r' := hpop r _ hI hrcons
    have hin : view r' = view r := hview r _
    obtain ⟨t, b, middle, ht, he, hspec, hmid⟩ := hbody r' hI'
    cases hp : parse (view r) with
    | none =>
      have hb : b = false := by simpa [ParserResult, hin, hp] using hspec
      subst b
      refine ⟨t + 1, false, middle, ?_, ?_, ?_, by simp⟩
      · have hn : cost + 1 ≤ (n + 1) * (cost + 1) := by
          simp [Nat.succ_mul]
        omega
      · exact exec_whileCounter_failure j body hrcons he
      · simp [ParserResult, repeatParser, hp]
    | some rest =>
      have hspec' : b = true ∧ view middle = rest := by
        simpa [ParserResult, hin, hp] using hspec
      obtain ⟨rfl, hmIn⟩ := hspec'
      obtain ⟨hmI, hmJ⟩ := hmid rfl
      have hmCounter : middle j = List.replicate n true := by simpa [r'] using hmJ
      obtain ⟨s, b, out, hs, herest, hsSpec, hsI⟩ := ih middle hmCounter hmI
      refine ⟨t + s + 1, b, out, ?_, ?_, ?_, hsI⟩
      · simp only [Nat.succ_mul]
        omega
      · exact exec_whileCounter_next j body hrcons he herest
      · simpa [ParserResult, repeatParser, hp, hmIn] using hsSpec

/-- A two-instruction test for an empty register. -/
def testEmpty (j : Reg) (emptyResult nonemptyResult : Bool) : Program 6 (Fin 3) where
  start := 0
  code := fun q => if q = 0 then .peek j 1 2 2
    else if q = 1 then .halt emptyResult else .halt nonemptyResult

theorem exec_testEmpty (j : Reg) (emptyResult nonemptyResult : Bool) (r : Registers 6) :
    Exec (testEmpty j emptyResult nonemptyResult) 0 r 2
      ((if (r j).isEmpty then emptyResult else nonemptyResult), r) := by
  cases hr : r j with
  | nil =>
    apply Exec.next (q' := 1) (r' := r)
    · simp [StackProgram.step, testEmpty, hr, branch]
    · exact .halt (by simp [StackProgram.step, testEmpty])
  | cons b tail =>
    apply Exec.next (q' := 2) (r' := r)
    · cases b <;> simp [StackProgram.step, testEmpty, hr, branch]
    · exact .halt (by simp [StackProgram.step, testEmpty])

abbrev ClauseLabel (L : Type) := Sum Bool (Sum (Sum Bool (Fin 4)) (Sum (Sum Bool L) (Fin 3)))

/-- Read a clause length, scan its literals, and require a nonempty satisfaction flag. -/
def clause {L : Type} (literal : Program 6 L) : Program 6 (ClauseLabel L) :=
  seq (clear flag) (seq (readUnary input inner)
    (seq (whileCounter inner literal) (testEmpty flag false true)))

abbrev VerifierLabel (L : Type) := Sum (Sum Bool (Fin 4)) (Sum (Sum Bool (ClauseLabel L)) (Fin 3))

/-- Read the number of clauses, check every clause, and reject trailing input. -/
def verifier {L : Type} (literal : Program 6 L) : Program 6 (VerifierLabel L) :=
  seq (readUnary input outer)
    (seq (whileCounter outer (clause literal)) (testEmpty input true false))

def clauseEncoding {L : Type} (e : Encoding L) : Encoding (ClauseLabel L) :=
  Encoding.bool.sum (readUnaryEncoding.sum ((Encoding.bool.sum e).sum (Encoding.fin 2)))

def verifierEncoding {L : Type} (e : Encoding L) : Encoding (VerifierLabel L) :=
  readUnaryEncoding.sum ((Encoding.bool.sum (clauseEncoding e)).sum (Encoding.fin 2))

def literalView (r : Registers 6) : Word × Bool := (r input, !(r flag).isEmpty)

def literalParser (cert : Word) (state : Word × Bool) : Option (Word × Bool) := do
  let (lit, rest) ← readLiteral state.1
  pure (rest, state.2 || evalLiteral (SATVerifier.assignment cert) lit)

theorem literal_runs (bound : Nat) (cert : Word) (r : Registers 6) (h : Bounded bound cert r) :
    ∃ t b out, t ≤ 8 * bound + 12 ∧ Exec literalProgram literalProgram.start r t (b, out) ∧
      ParserResult literalView (literalParser cert) r b out ∧
      (b = true → Bounded bound cert out ∧ out outer = r outer ∧ out inner = r inner) := by
  cases hp : readLiteral (r input) with
  | none =>
    obtain ⟨t, out, ht, he⟩ := StackLiteral.literalBody_failure input certificate work scratch flag
      literal_valid r h.scratch_eq bound (h.stack_le input) (h.stack_le certificate) (h.stack_le work) hp
    refine ⟨t, false, out, ht, he, ?_, by simp⟩
    simp [ParserResult, literalParser, literalView, hp]
  | some result =>
    obtain ⟨l, rest⟩ := result
    obtain ⟨t, ht, he⟩ := StackLiteral.literalBody_success_bound input certificate work scratch flag
      literal_valid r h.scratch_eq bound (h.stack_le input) (h.stack_le certificate) (h.stack_le work) l rest hp
    refine ⟨t, true, StackLiteral.bodyFinish input certificate work flag r l rest, ht, he, ?_, ?_⟩
    · have hp0 : readLiteral (r 0) = some (l, rest) := hp
      cases hv : evalLiteral (SATVerifier.assignment cert) l <;>
        simp [ParserResult, literalParser, literalView, hp0, StackLiteral.bodyFinish,
          h.certificate_eq, hv, input, flag, work]
    · intro _
      exact ⟨h.literal l rest hp,
        by simp [StackLiteral.bodyFinish, outer, input, work, flag],
        by simp [StackLiteral.bodyFinish, inner, input, work, flag]⟩

theorem literals_runs (bound : Nat) (cert : Word) (n : Nat) (r : Registers 6)
    (hcounter : r inner = List.replicate n true) (h : Bounded bound cert r) :
    ∃ t b out, t ≤ n * (8 * bound + 13) + 2 ∧
      Exec (whileCounter inner literalProgram) (.inl false) r t (b, out) ∧
      ParserResult literalView (repeatParser (literalParser cert) n) r b out ∧
      (b = true → Bounded bound cert out ∧ out outer = r outer ∧ out inner = []) := by
  let I := fun q : Registers 6 => Bounded bound cert q ∧ q outer = r outer
  have hpop : ∀ q tail, I q → q inner = true :: tail → I (StackMachine.set q inner tail) := by
    intro q tail hq htail
    constructor
    · apply hq.1.set_counter inner (by decide) (by decide) (by decide) (by decide)
      have hh := hq.1.stack_le inner
      rw [htail] at hh
      simp only [List.length_cons] at hh
      omega
    · simpa [outer, inner] using hq.2
  have hb : ∀ q, I q → ∃ t b out,
      t ≤ 8 * bound + 12 ∧ Exec literalProgram literalProgram.start q t (b, out) ∧
      ParserResult literalView (literalParser cert) q b out ∧
      (b = true → I out ∧ out inner = q inner) := by
    intro q hq
    obtain ⟨t, b, out, ht, he, hs, hi⟩ := literal_runs bound cert q hq.1
    refine ⟨t, b, out, ht, he, hs, ?_⟩
    intro htrue
    obtain ⟨hout, ho, hi⟩ := hi htrue
    exact ⟨⟨hout, ho.trans hq.2⟩, hi⟩
  obtain ⟨t, b, out, ht, he, hs, hi⟩ := whileCounter_parser literalProgram inner literalView
    (literalParser cert) (by intro q tail; simp [literalView, input, inner, flag]) I
    (8 * bound + 12) hpop hb n r hcounter ⟨h, rfl⟩
  refine ⟨t, b, out, by simpa [Nat.add_assoc] using ht, he, hs, ?_⟩
  intro htrue
  obtain ⟨⟨hout, ho⟩, hi⟩ := hi htrue
  exact ⟨hout, ho, hi⟩

theorem repeat_literalParser (cert : Word) (n : Nat) (w : Word) (sat : Bool) :
    repeatParser (literalParser cert) n (w, sat) =
      (do let (lits, rest) ← readMany readLiteral n w
          pure (rest, sat || evalClause (SATVerifier.assignment cert) lits)) := by
  induction n generalizing w sat with
  | zero => simp [repeatParser, readMany]
  | succ n ih =>
    cases hp : readLiteral w with
    | none => simp [repeatParser, literalParser, readMany, hp]
    | some result =>
      obtain ⟨lit, tail⟩ := result
      simp only [repeatParser, literalParser, hp, ih, readMany]
      cases htail : readMany readLiteral n tail with
      | none => simp [htail]
      | some result =>
        obtain ⟨lits, rest⟩ := result
        simp [htail, Bool.or_assoc]

def clauseParser (cert : Word) (w : Word) : Option Word := do
  let (c, rest) ← readClause w
  if evalClause (SATVerifier.assignment cert) c then some rest else none

theorem repeat_clauseParser (cert : Word) (n : Nat) (w : Word) :
    repeatParser (clauseParser cert) n w =
      (do let (clauses, rest) ← readMany readClause n w
          if evalCNF (SATVerifier.assignment cert) clauses then some rest else none) := by
  induction n generalizing w with
  | zero => simp [repeatParser, readMany]
  | succ n ih =>
    cases hp : readClause w with
    | none => simp [repeatParser, clauseParser, readMany, hp]
    | some result =>
      obtain ⟨c, tail⟩ := result
      cases hc : evalClause (SATVerifier.assignment cert) c with
      | false =>
        cases htail : readMany readClause n tail with
        | none => simp [repeatParser, clauseParser, readMany, hp, hc, htail]
        | some result =>
          obtain ⟨clauses, rest⟩ := result
          simp [repeatParser, clauseParser, readMany, hp, hc, htail]
      | true =>
        simp only [repeatParser, clauseParser, hp, ih, readMany]
        cases htail : readMany readClause n tail with
        | none => simp [htail]
        | some result =>
          obtain ⟨clauses, rest⟩ := result
          simp [hc, htail]

def formulaParser (cert : Word) (w : Word) : Option Word := do
  let (n, rest) ← readNat w
  repeatParser (clauseParser cert) n rest

theorem formulaParser_eq (cert : Word) (w : Word) :
    formulaParser cert w =
      (do let (f, rest) ← readCNF w
          if evalCNF (SATVerifier.assignment cert) f then some rest else none) := by
  unfold formulaParser readCNF readList
  cases hp : readNat w with
  | none => simp
  | some result =>
    obtain ⟨n, rest⟩ := result
    simp only [repeat_clauseParser]
    cases hr : readMany readClause n rest with
    | none => simp [hr]
    | some result => obtain ⟨f, tail⟩ := result; simp [hr]

theorem formulaParser_verify (cert : Word) (w : Word) :
    (match formulaParser cert w with | some rest => rest.isEmpty | none => false) =
      SATVerifier.verify w cert := by
  rw [formulaParser_eq]
  unfold SATVerifier.verify decode
  cases hp : readCNF w with
  | none => simp
  | some result =>
    obtain ⟨f, rest⟩ := result
    cases hc : evalCNF (SATVerifier.assignment cert) f <;> cases rest <;> simp [hc]

def clauseCost (bound : Nat) : Nat := bound * (8 * bound + 13) + 4 * bound + 10

theorem clause_runs (bound : Nat) (cert : Word) (r : Registers 6) (h : Bounded bound cert r) :
    ∃ t b out, t ≤ clauseCost bound ∧
      Exec (clause literalProgram) (clause literalProgram).start r t (b, out) ∧
      ParserResult (fun q => q input) (clauseParser cert) r b out ∧
      (b = true → Bounded bound cert out ∧ out outer = r outer) := by
  let r₀ := StackMachine.set r flag []
  have h₀ : Bounded bound cert r₀ := h.clear_flag
  have hclear : Exec (clear flag) (clear flag).start r ((r flag).length + 2) (true, r₀) := exec_clear flag r
  have h₀in : r₀ input = r input := by simp [r₀, input, flag]
  have h₀inner : r₀ inner = r inner := by simp [r₀, inner, flag]
  have hflagBound := h.stack_le flag
  have hinputBound := h.stack_le input
  have hinnerBound := h.stack_le inner
  cases hp : readNat (r input) with
  | none =>
    let out := (readUnaryResult input inner r₀).2
    have heparse : Exec (readUnary input inner) (readUnary input inner).start r₀
        (readUnaryTime input inner r₀) (false, out) := by
      have hh := exec_readUnary input inner (by decide) r₀
      simpa [readUnaryResult, h₀in, hp, out] using hh
    have he := exec_seq (clear flag)
      (seq (readUnary input inner) (seq (whileCounter inner literalProgram) (testEmpty flag false true))) hclear
      (exec_seq_failure (readUnary input inner) _ heparse)
    refine ⟨(r flag).length + 2 + readUnaryTime input inner r₀, false, out, ?_, he, ?_, by simp⟩
    · have ht := readUnaryTime_le input inner r₀
      rw [h₀in, h₀inner] at ht
      unfold clauseCost
      omega
    · simp [ParserResult, clauseParser, readClause, readList, hp]
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    let r₁ := StackMachine.set (StackMachine.set r₀ input rest) inner (List.replicate n true)
    have hp₀ : readNat (r₀ input) = some (n, rest) := by simpa [h₀in] using hp
    have h₁ : Bounded bound cert r₁ := h₀.unary inner (by decide) (by decide) (by decide) (by decide) n rest hp₀
    have hparse : Exec (readUnary input inner) (readUnary input inner).start r₀
        ((r₀ inner).length + 2 * n + 4) (true, r₁) :=
      exec_readUnary_encoded input inner (by decide) n rest r₀ (Complexity.SAT.readNat_eq_some hp₀)
    have hn : n ≤ bound := by
      have hl := congrArg List.length (Complexity.SAT.readNat_eq_some hp)
      simp only [List.length_append, SATBounds.writeNat_length] at hl
      omega
    have hprod : n * (8 * bound + 13) ≤ bound * (8 * bound + 13) :=
      Nat.mul_le_mul_right (8 * bound + 13) hn
    have hv : literalView r₁ = (rest, false) := by simp [literalView, r₁, r₀, input, inner, flag]
    have h₁outer : r₁ outer = r outer := by simp [r₁, r₀, outer, inner, input, flag]
    obtain ⟨t, b, out, ht, heloop, hspec, hout⟩ := literals_runs bound cert n r₁ (by simp [r₁]) h₁
    cases hpMany : readMany readLiteral n rest with
    | none =>
      have hb : b = false := by
        simpa [ParserResult, hv, repeat_literalParser, hpMany] using hspec
      subst b
      have he := exec_seq (clear flag) _ hclear
        (exec_seq (readUnary input inner) _ hparse
          (exec_seq_failure (whileCounter inner literalProgram) (testEmpty flag false true) heloop))
      refine ⟨(r flag).length + 2 + ((r₀ inner).length + 2 * n + 4 + t), false, out, ?_, he, ?_, by simp⟩
      · rw [h₀inner]
        unfold clauseCost
        omega
      · simp [ParserResult, clauseParser, readClause, readList, hp, hpMany]
    | some result =>
      obtain ⟨lits, tail⟩ := result
      have hh : b = true ∧ literalView out = (tail, evalClause (SATVerifier.assignment cert) lits) := by
        simpa [ParserResult, hv, repeat_literalParser, hpMany] using hspec
      obtain ⟨rfl, hvout⟩ := hh
      have houtInput : out input = tail := congrArg Prod.fst hvout
      have houtFlag : (!(out flag).isEmpty) = evalClause (SATVerifier.assignment cert) lits :=
        congrArg Prod.snd hvout
      have htest : Exec (testEmpty flag false true) (testEmpty flag false true).start out 2
          (evalClause (SATVerifier.assignment cert) lits, out) := by
        have heq : (if (out flag).isEmpty then false else true) = evalClause (SATVerifier.assignment cert) lits := by
          cases he : (out flag).isEmpty <;> simpa [he] using houtFlag
        change Exec (testEmpty flag false true) 0 out 2 _
        simpa only [heq] using exec_testEmpty flag false true out
      have he := exec_seq (clear flag) _ hclear
        (exec_seq (readUnary input inner) _ hparse
          (exec_seq (whileCounter inner literalProgram) (testEmpty flag false true) heloop htest))
      refine ⟨(r flag).length + 2 + ((r₀ inner).length + 2 * n + 4 + (t + 2)),
        evalClause (SATVerifier.assignment cert) lits, out, ?_, he, ?_, ?_⟩
      · rw [h₀inner]
        unfold clauseCost
        omega
      · cases hc : evalClause (SATVerifier.assignment cert) lits <;>
          simp [ParserResult, clauseParser, readClause, readList, hp, hpMany, hc, houtInput]
      · intro _
        obtain ⟨hgood, houter, _⟩ := hout rfl
        exact ⟨hgood, houter.trans h₁outer⟩

theorem clauses_runs (bound : Nat) (cert : Word) (n : Nat) (r : Registers 6)
    (hcounter : r outer = List.replicate n true) (h : Bounded bound cert r) :
    ∃ t b out, t ≤ n * (clauseCost bound + 1) + 2 ∧
      Exec (whileCounter outer (clause literalProgram)) (.inl false) r t (b, out) ∧
      ParserResult (fun q => q input) (repeatParser (clauseParser cert) n) r b out ∧
      (b = true → Bounded bound cert out ∧ out outer = []) := by
  apply whileCounter_parser (clause literalProgram) outer (fun q => q input)
    (clauseParser cert) (by intro q tail; simp [input, outer]) (Bounded bound cert) (clauseCost bound)
    ?_ (clause_runs bound cert) n r hcounter h
  intro q tail hq htail
  apply hq.set_counter outer (by decide) (by decide) (by decide) (by decide)
  have hh := hq.stack_le outer
  rw [htail] at hh
  simp only [List.length_cons] at hh
  omega

/-- A cubic bound counts every instruction in the finite verification graph. -/
def verifierCost (bound : Nat) : Nat := bound * (clauseCost bound + 1) + 3 * bound + 8

theorem verifierCost_le_cubic (bound : Nat) : verifierCost bound ≤ 47 * (bound + 1) ^ 3 := by
  have hsquare : bound + 1 ≤ (bound + 1) ^ 2 := Nat.le_pow (by decide)
  have hcube : bound + 1 ≤ (bound + 1) ^ 3 := Nat.le_pow (by decide)
  have hlinear : 8 * bound + 13 ≤ 21 * (bound + 1) := by omega
  have hfirst := Nat.mul_le_mul (Nat.le_succ bound) hlinear
  have hfirst' : bound * (8 * bound + 13) ≤ 21 * (bound + 1) ^ 2 := by
    simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hfirst
  have hclause : clauseCost bound + 1 ≤ 36 * (bound + 1) ^ 2 := by
    unfold clauseCost
    omega
  have hsecond := Nat.mul_le_mul (Nat.le_succ bound) hclause
  have hsecond' : bound * (clauseCost bound + 1) ≤ 36 * (bound + 1) ^ 3 := by
    simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hsecond
  unfold verifierCost
  omega

theorem verifier_runs (bound : Nat) (cert : Word) (r : Registers 6) (h : Bounded bound cert r) :
    ∃ t out, t ≤ verifierCost bound ∧
      Exec (verifier literalProgram) (verifier literalProgram).start r t
        (SATVerifier.verify (r input) cert, out) := by
  have hi := h.stack_le input
  have ho := h.stack_le outer
  cases hp : readNat (r input) with
  | none =>
    let out := (readUnaryResult input outer r).2
    have heparse : Exec (readUnary input outer) (readUnary input outer).start r
        (readUnaryTime input outer r) (false, out) := by
      have hh := exec_readUnary input outer (by decide) r
      simpa [readUnaryResult, hp, out] using hh
    have hdecision : SATVerifier.verify (r input) cert = false := by
      have hv := formulaParser_verify cert (r input)
      simpa [formulaParser, hp] using hv.symm
    refine ⟨readUnaryTime input outer r, out, ?_, ?_⟩
    · have ht := readUnaryTime_le input outer r
      unfold verifierCost
      omega
    · rw [hdecision]
      exact exec_seq_failure (readUnary input outer) _ heparse
  | some result =>
    obtain ⟨n, rest⟩ := result
    let r₁ := StackMachine.set (StackMachine.set r input rest) outer (List.replicate n true)
    have h₁ : Bounded bound cert r₁ :=
      h.unary outer (by decide) (by decide) (by decide) (by decide) n rest hp
    have hparse : Exec (readUnary input outer) (readUnary input outer).start r
        ((r outer).length + 2 * n + 4) (true, r₁) :=
      exec_readUnary_encoded input outer (by decide) n rest r (Complexity.SAT.readNat_eq_some hp)
    have hn : n ≤ bound := by
      have hl := congrArg List.length (Complexity.SAT.readNat_eq_some hp)
      simp only [List.length_append, SATBounds.writeNat_length] at hl
      omega
    have hprod : n * (clauseCost bound + 1) ≤ bound * (clauseCost bound + 1) :=
      Nat.mul_le_mul_right (clauseCost bound + 1) hn
    have h₁in : r₁ input = rest := by simp [r₁, input, outer]
    obtain ⟨t, b, out, ht, heloop, hspec, _⟩ := clauses_runs bound cert n r₁ (by simp [r₁]) h₁
    cases hr : repeatParser (clauseParser cert) n rest with
    | none =>
      have hb : b = false := by simpa [ParserResult, h₁in, hr] using hspec
      subst b
      have hdecision : SATVerifier.verify (r input) cert = false := by
        have hv := formulaParser_verify cert (r input)
        simpa [formulaParser, hp, hr] using hv.symm
      refine ⟨(r outer).length + 2 * n + 4 + t, out, ?_, ?_⟩
      · unfold verifierCost
        omega
      · rw [hdecision]
        exact exec_seq (readUnary input outer) _ hparse
          (exec_seq_failure (whileCounter outer (clause literalProgram)) (testEmpty input true false) heloop)
    | some tail =>
      have hh : b = true ∧ out input = tail := by
        simpa [ParserResult, h₁in, hr] using hspec
      obtain ⟨rfl, hout⟩ := hh
      have hdecision : SATVerifier.verify (r input) cert = tail.isEmpty := by
        have hv := formulaParser_verify cert (r input)
        simpa [formulaParser, hp, hr] using hv.symm
      have htest : Exec (testEmpty input true false) (testEmpty input true false).start out 2
          (tail.isEmpty, out) := by
        change Exec (testEmpty input true false) 0 out 2 _
        have he := exec_testEmpty input true false out
        cases ht : tail.isEmpty <;> simpa [hout, ht] using he
      refine ⟨(r outer).length + 2 * n + 4 + (t + 2), out, ?_, ?_⟩
      · unfold verifierCost
        omega
      · rw [hdecision]
        exact exec_seq (readUnary input outer) _ hparse
          (exec_seq (whileCounter outer (clause literalProgram)) (testEmpty input true false) heloop htest)

def verifierMachine : StackMachine.Machine :=
  compile (verifier literalProgram) (verifierEncoding literalProgramEncoding)

theorem compiled_verifier_runs (bound : Nat) (cert : Word) (r : Registers 6)
    (h : Bounded bound cert r) :
    ∃ out, StackMachine.run verifierMachine (verifierCost bound) ⟨verifierMachine.start, r⟩ =
      some (SATVerifier.verify (r input) cert, out) := by
  obtain ⟨t, out, ht, he⟩ := verifier_runs bound cert r h
  refine ⟨out, ?_⟩
  apply StackMachine.run_mono _ ht
  exact compile_exec (verifierEncoding literalProgramEncoding) he

def initialRegisters (w cert : Word) : Registers 6 :=
  fun a => if a = input then w else if a = certificate then cert else []

theorem initialRegisters_bounded (w cert : Word) :
    Bounded (w.length + cert.length) cert (initialRegisters w cert) := by
  constructor
  · simp [initialRegisters, input, certificate]
  · intro a
    unfold initialRegisters
    split
    · omega
    · split
      · omega
      · simp
  · simp [initialRegisters, input, flag, certificate]
  · simp [initialRegisters, input, scratch, certificate]

/-- On every input/certificate pair the concrete finite stack machine returns
the previously proved SAT verifier's answer within a cubic instruction bound. -/
theorem compiled_verifier_correct (w cert : Word) :
    ∃ out, StackMachine.run verifierMachine (verifierCost (w.length + cert.length))
      ⟨verifierMachine.start, initialRegisters w cert⟩ = some (SATVerifier.verify w cert, out) := by
  have hh := compiled_verifier_runs (w.length + cert.length) cert (initialRegisters w cert)
    (initialRegisters_bounded w cert)
  simpa [initialRegisters] using hh

end Complexity.StackCNFVerifier
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackSATMachine.lean` (module `CobhamLean.Vendor.Complexity.StackSATMachine`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackSATMachine.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# A total finite stack-machine verifier for SAT

The input uses the existing `pairWords` encoding.  The concrete machine first
unpacks the pair and then executes the checked literal/clause/formula loops.
The machine halts on every word within a uniform cubic number of primitive
stack instructions.  Transfer to the original tape-machine complexity class
uses the separate verified stack-machine simulation.
-/

@[expose] public section

namespace Complexity.StackSATMachine

open Complexity.StackProgram

def program := seq StackPair.unpack (StackCNFVerifier.verifier StackCNFVerifier.literalProgram)
def encoding := StackPair.unpackEncoding.sum
  (StackCNFVerifier.verifierEncoding StackCNFVerifier.literalProgramEncoding)
def machine : StackMachine.Machine := compile program encoding

def decision (word : Word) : Bool :=
  match StackPair.decodePair word with
  | none => false
  | some (input, certificate) => SATVerifier.verify input certificate

@[simp] theorem decision_pairWords (input certificate : Word) :
    decision (pairWords input certificate) = SATVerifier.verify input certificate := by simp [decision]

theorem program_runs (word : Word) :
    ∃ t out, t ≤ 55 * (word.length + 1) ^ 3 ∧
      Exec program program.start (StackPair.initial word) t (decision word, out) := by
  cases hp : StackPair.decodePair word with
  | none =>
    obtain ⟨t, out, ht, he⟩ := StackPair.unpack_failure word hp
    have hh := exec_seq_failure StackPair.unpack (StackCNFVerifier.verifier StackCNFVerifier.literalProgram) he
    refine ⟨t, out, ?_, ?_⟩
    · have hpow : word.length + 1 ≤ (word.length + 1) ^ 3 := Nat.le_pow (by decide)
      omega
    · simpa [program, seq, decision, hp] using hh
  | some result =>
    obtain ⟨input, certificate⟩ := result
    have hword := (StackPair.decodePair_eq_some_iff word input certificate).mp hp
    have hbounded := StackCNFVerifier.initialRegisters_bounded input certificate
    obtain ⟨t, out, ht, he⟩ := StackCNFVerifier.verifier_runs
      (input.length + certificate.length) certificate
      (StackCNFVerifier.initialRegisters input certificate) hbounded
    have hregs : StackPair.unpacked input certificate =
        StackCNFVerifier.initialRegisters input certificate := rfl
    have hu := StackPair.exec_unpack_pair input certificate
    rw [hregs] at hu
    have hh := exec_seq StackPair.unpack (StackCNFVerifier.verifier StackCNFVerifier.literalProgram) hu he
    have hin : StackCNFVerifier.initialRegisters input certificate StackCNFVerifier.input = input := by
      simp [StackCNFVerifier.initialRegisters]
    rw [hin] at hh
    refine ⟨8 * input.length + 4 * certificate.length + 12 + t, out, ?_, ?_⟩
    · have hlength : word.length = 2 * input.length + certificate.length + 1 := by
        simp [hword, pairWords]
        omega
      have hb : input.length + certificate.length + 1 ≤ word.length + 1 := by omega
      have hpower := Nat.pow_le_pow_left hb 3
      have htime := StackCNFVerifier.verifierCost_le_cubic (input.length + certificate.length)
      have hmul := Nat.mul_le_mul_left 47 hpower
      have hlinear : word.length + 1 ≤ (word.length + 1) ^ 3 := Nat.le_pow (by decide)
      omega
    · simpa [program, seq, hword] using hh

/-- A fixed cubic fuel budget suffices on every input, including malformed pairs. -/
theorem machine_runs (word : Word) :
    ∃ out, StackMachine.runInput machine (55 * (word.length + 1) ^ 3) word =
      some (decision word, out) := by
  obtain ⟨t, out, ht, he⟩ := program_runs word
  refine ⟨out, ?_⟩
  exact StackMachine.run_mono _ ht _ _ (compile_exec encoding he)

theorem paired_accepts_iff (input certificate : Word) :
    (∃ t out, StackMachine.runInput machine t (pairWords input certificate) = some (true, out)) ↔
      SATVerifier.verify input certificate = true := by
  obtain ⟨out₀, hcorrect⟩ := machine_runs (pairWords input certificate)
  rw [decision_pairWords] at hcorrect
  constructor
  · rintro ⟨t, out, h⟩
    have heq := StackMachine.run_deterministic machine (StackMachine.initial machine (pairWords input certificate)) h hcorrect
    exact (congrArg Prod.fst heq).symm
  · intro h
    rw [h] at hcorrect
    exact ⟨_, out₀, hcorrect⟩

/-- SAT's linear certificate bound is realized by this concrete, total machine. -/
theorem SAT_iff_certificates (input : Word) :
    SAT.SAT input ↔ ∃ certificate : Word, certificate.length ≤ input.length ∧
      ∃ t out, StackMachine.runInput machine t (pairWords input certificate) = some (true, out) := by
  rw [SATVerifier.SAT_iff_exists_certificate]
  constructor
  · rintro ⟨certificate, hlen, h⟩
    exact ⟨certificate, hlen, (paired_accepts_iff input certificate).mpr h⟩
  · rintro ⟨certificate, hlen, h⟩
    exact ⟨certificate, hlen, (paired_accepts_iff input certificate).mp h⟩

end Complexity.StackSATMachine
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackThreeCNFVerifier.lean` (module `CobhamLean.Vendor.Complexity.StackThreeCNFVerifier`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackThreeCNFVerifier.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-! A concrete polynomial-time stack verifier for the 3-CNF restriction. -/

@[expose] public section

namespace Complexity.StackThreeCNFVerifier

open Complexity.StackProgram Complexity.StackWords Complexity.StackParse
open Complexity.StackMachine (Registers branch)
open Complexity.StackCNFVerifier
open Complexity.SAT

def headerPrefix : Nat → Word → Option Word
  | _, [] => none
  | _, false :: rest => some rest
  | 0, true :: _ => none
  | n + 1, true :: rest => headerPrefix n rest

theorem headerPrefix_eq (cap : Nat) (w : Word) :
    headerPrefix cap w = (do
      let (n, rest) ← readNat w
      if n ≤ cap then some rest else none) := by
  induction w generalizing cap with
  | nil => simp [headerPrefix, readNat]
  | cons b w ih =>
    cases b with
    | false => simp [headerPrefix, readNat]
    | true =>
      cases cap with
      | zero =>
        cases hp : readNat w with
        | none => simp [headerPrefix, readNat, hp]
        | some result => obtain ⟨n, rest⟩ := result; simp [headerPrefix, readNat, hp]
      | succ cap =>
        rw [headerPrefix, ih]
        cases hp : readNat w with
        | none => simp [readNat, hp]
        | some result => obtain ⟨n, rest⟩ := result; simp [readNat, hp]

/-- Four pop states and two halts test a unary header of at most three. -/
def headerCheck : Program 6 (Fin 6) where
  start := 0
  code := fun q => if q.val < 4 then .pop work 5 4
      (if h : q.val < 3 then ⟨q.val + 1, by omega⟩ else 5)
    else if q = 4 then .halt true else .halt false

theorem headerCheck_at (cap : Nat) (hcap : cap ≤ 3) (r : Registers 6) :
    ∃ t b rest, t ≤ cap + 2 ∧ rest.length ≤ (r work).length ∧
      Exec headerCheck ⟨3 - cap, by omega⟩ r t (b, StackMachine.set r work rest) ∧
      (match headerPrefix cap (r work) with
        | none => b = false
        | some tail => b = true ∧ rest = tail) := by
  induction cap generalizing r with
  | zero =>
    cases hw : r work with
    | nil =>
      refine ⟨2, false, [], by omega, by simp, ?_, by simp [headerPrefix]⟩
      exact .next (q' := 5) (r' := StackMachine.set r work []) (by
          change Sum.inr (branch (r work) (5 : Fin 6) 4 5, StackMachine.set r work (r work).tail) = _
          simp [hw, branch])
        (.halt rfl)
    | cons b rest =>
      cases b with
      | false =>
        refine ⟨2, true, rest, by omega, by simp, ?_, by simp [headerPrefix]⟩
        exact .next (q' := 4) (r' := StackMachine.set r work rest) (by
          change Sum.inr (branch (r work) (5 : Fin 6) 4 5, StackMachine.set r work (r work).tail) = _
          simp [hw, branch])
          (.halt rfl)
      | true =>
        refine ⟨2, false, rest, by omega, by simp, ?_, by simp [headerPrefix]⟩
        exact .next (q' := 5) (r' := StackMachine.set r work rest) (by
          change Sum.inr (branch (r work) (5 : Fin 6) 4 5, StackMachine.set r work (r work).tail) = _
          simp [hw, branch])
          (.halt rfl)
  | succ cap ih =>
    have hcap' : cap ≤ 3 := by omega
    have hlt : 2 - cap < 3 := by omega
    have hlt4 : 2 - cap < 4 := by omega
    cases hw : r work with
    | nil =>
      refine ⟨2, false, [], by omega, by simp, ?_, by simp [headerPrefix]⟩
      exact .next (q' := 5) (r' := StackMachine.set r work []) (by simp [StackProgram.step, headerCheck, hw, branch, hlt4])
        (.halt rfl)
    | cons b rest =>
      cases b with
      | false =>
        refine ⟨2, true, rest, by omega, by simp, ?_, by simp [headerPrefix]⟩
        exact .next (q' := 4) (r' := StackMachine.set r work rest) (by simp [StackProgram.step, headerCheck, hw, branch, hlt4])
          (.halt rfl)
      | true =>
        let r' := StackMachine.set r work rest
        obtain ⟨t, b, tail, ht, hlen, he, hs⟩ := ih hcap' r'
        refine ⟨t + 1, b, tail, by omega, ?_, ?_, ?_⟩
        · simp only [r', StackMachine.set_same] at hlen
          simp only [List.length_cons]
          omega
        · have hstep : StackProgram.step headerCheck ⟨3 - (cap + 1), by omega⟩ r =
              .inr (⟨3 - cap, by omega⟩, r') := by
            simp [StackProgram.step, headerCheck, hw, branch, hlt4, hlt, r']
            omega
          have hh := Exec.next hstep he
          simpa [r'] using hh
        · simpa [hw, headerPrefix, r'] using hs

def precheck := seq (copy input work scratch) headerCheck
def precheckEncoding := copyMapEncoding.sum (Encoding.fin 5)

def precheckParser (w : Word) : Option Word := do
  let _ ← headerPrefix 3 w
  pure w

theorem precheck_runs (bound : Nat) (cert : Word) (r : Registers 6) (h : Bounded bound cert r) :
    ∃ t b out, t ≤ 6 * bound + 11 ∧ Exec precheck precheck.start r t (b, out) ∧
      ParserResult (fun q => q input) precheckParser r b out ∧
      (b = true → Bounded bound cert out ∧ out outer = r outer) := by
  let r₀ := StackMachine.set r work (r input)
  have hcopy : Exec (copy input work scratch) (copy input work scratch).start r
      ((r work).length + 5 * (r input).length + 6) (true, r₀) :=
    exec_copy input work scratch (by decide) (by decide) (by decide) r h.scratch_eq
  obtain ⟨t, b, tail, ht, htail, he, hs⟩ := headerCheck_at 3 (by decide) r₀
  have h₀work : r₀ work = r input := by simp [r₀]
  have hout : StackMachine.set r₀ work tail = StackMachine.set r work tail := by simp [r₀]
  have hseq := exec_seq (copy input work scratch) headerCheck hcopy he
  rw [hout] at hseq
  refine ⟨(r work).length + 5 * (r input).length + 6 + t, b, StackMachine.set r work tail,
    ?_, hseq, ?_, ?_⟩
  · have hi := h.stack_le input
    have hw := h.stack_le work
    omega
  · rw [h₀work] at hs
    cases hp : headerPrefix 3 (r input) with
    | none => simpa [ParserResult, precheckParser, hp] using hs
    | some rest =>
      have hb : b = true := (by simpa [hp] using hs : b = true ∧ tail = rest).1
      have hp0 : headerPrefix 3 (r 0) = some rest := hp
      simp [ParserResult, precheckParser, hp0, hb, input, work]
  · intro _
    constructor
    · apply h.set_counter work (by decide) (by decide) (by decide) (by decide)
      rw [h₀work] at htail
      exact Nat.le_trans htail (h.stack_le input)
    · simp [outer, work]

def threeClause := seq precheck (clause literalProgram)
def threeClauseEncoding := precheckEncoding.sum (clauseEncoding literalProgramEncoding)

def threeClauseParser (cert : Word) (w : Word) : Option Word := do
  let rest ← precheckParser w
  clauseParser cert rest

def threeClauseCost (bound : Nat) : Nat := 6 * bound + 11 + clauseCost bound

theorem threeClause_runs (bound : Nat) (cert : Word) (r : Registers 6) (h : Bounded bound cert r) :
    ∃ t b out, t ≤ threeClauseCost bound ∧ Exec threeClause threeClause.start r t (b, out) ∧
      ParserResult (fun q => q input) (threeClauseParser cert) r b out ∧
      (b = true → Bounded bound cert out ∧ out outer = r outer) := by
  obtain ⟨t, b, middle, ht, he, hs, hmid⟩ := precheck_runs bound cert r h
  cases hp : precheckParser (r input) with
  | none =>
    have hb : b = false := by simpa [ParserResult, hp] using hs
    subst b
    refine ⟨t, false, middle, by unfold threeClauseCost; omega,
      exec_seq_failure precheck (clause literalProgram) he, ?_, by simp⟩
    simp [ParserResult, threeClauseParser, hp]
  | some rest =>
    have hh : b = true ∧ middle input = rest := by simpa [ParserResult, hp] using hs
    obtain ⟨rfl, hinput⟩ := hh
    obtain ⟨hmBound, hmOuter⟩ := hmid rfl
    obtain ⟨s, b, out, hst, hse, hss, hso⟩ := clause_runs bound cert middle hmBound
    refine ⟨t + s, b, out, by unfold threeClauseCost; omega,
      exec_seq precheck (clause literalProgram) he hse, ?_, ?_⟩
    · simpa [ParserResult, threeClauseParser, hp, hinput] using hss
    · intro hb
      obtain ⟨hbnd, hout⟩ := hso hb
      exact ⟨hbnd, hout.trans hmOuter⟩

def clausePredicate (cert : Word) (c : Clause) : Bool :=
  decide (c.length ≤ 3) && evalClause (SATVerifier.assignment cert) c

theorem threeClauseParser_eq (cert : Word) (w : Word) :
    threeClauseParser cert w = (do
      let (c, rest) ← readClause w
      if clausePredicate cert c then some rest else none) := by
  cases hp : readNat w with
  | none => simp [threeClauseParser, precheckParser, headerPrefix_eq, clauseParser, readClause, readList, hp]
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    cases hm : readMany readLiteral n rest with
    | none =>
      by_cases hn : n ≤ 3 <;>
        simp [threeClauseParser, precheckParser, headerPrefix_eq, clauseParser, readClause, readList, hp, hm, hn]
    | some result =>
      obtain ⟨c, tail⟩ := result
      have hlen : c.length = n :=
        (Complexity.SAT.readMany_eq_some readLiteral encodeLiteral Complexity.SAT.readLiteral_eq_some hm).1
      by_cases hn : n ≤ 3 <;>
        simp [threeClauseParser, precheckParser, headerPrefix_eq, clauseParser,
          readClause, readList, hp, hm, clausePredicate, hlen, hn]

theorem repeat_threeClauseParser (cert : Word) (n : Nat) (w : Word) :
    repeatParser (threeClauseParser cert) n w = (do
      let (clauses, rest) ← readMany readClause n w
      if clauses.all (clausePredicate cert) then some rest else none) := by
  induction n generalizing w with
  | zero => simp [repeatParser, readMany]
  | succ n ih =>
    cases hp : readClause w with
    | none => simp [repeatParser, threeClauseParser_eq, readMany, hp]
    | some result =>
      obtain ⟨c, tail⟩ := result
      cases hc : clausePredicate cert c with
      | false =>
        cases htail : readMany readClause n tail with
        | none => simp [repeatParser, threeClauseParser_eq, readMany, hp, hc, htail]
        | some result =>
          obtain ⟨clauses, rest⟩ := result
          simp [repeatParser, threeClauseParser_eq, readMany, hp, hc, htail]
      | true =>
        simp only [repeatParser, threeClauseParser_eq, hp, ih, readMany]
        cases htail : readMany readClause n tail with
        | none => simp [htail]
        | some result => obtain ⟨clauses, rest⟩ := result; simp [hc, htail]

theorem all_clausePredicate (cert : Word) (f : CNF) :
    f.all (clausePredicate cert) =
      (f.all (fun c => decide (c.length ≤ 3)) && evalCNF (SATVerifier.assignment cert) f) := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    simp [List.all_cons, clausePredicate, ih, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

def threeFormulaParser (cert : Word) (w : Word) : Option Word := do
  let (n, rest) ← readNat w
  repeatParser (threeClauseParser cert) n rest

theorem threeFormulaParser_eq (cert : Word) (w : Word) :
    threeFormulaParser cert w = (do
      let (f, rest) ← readCNF w
      if f.all (clausePredicate cert) then some rest else none) := by
  unfold threeFormulaParser readCNF readList
  cases hp : readNat w with
  | none => simp
  | some result =>
    obtain ⟨n, rest⟩ := result
    simp only [repeat_threeClauseParser]
    cases hr : readMany readClause n rest with
    | none => simp [hr]
    | some result => obtain ⟨f, tail⟩ := result; simp [hr]

theorem threeFormulaParser_verify (cert : Word) (w : Word) :
    (match threeFormulaParser cert w with | some rest => rest.isEmpty | none => false) =
      SATVerifier.verifyThree w cert := by
  rw [threeFormulaParser_eq]
  unfold SATVerifier.verifyThree decode
  cases hp : readCNF w with
  | none => simp
  | some result =>
    obtain ⟨f, rest⟩ := result
    cases hc : f.all (clausePredicate cert) <;> cases rest <;>
      simp only [Option.bind_eq_bind, Option.bind_some, ← all_clausePredicate, hc] <;> rfl


def threeVerifier := seq (readUnary input outer)
  (seq (whileCounter outer threeClause) (testEmpty input true false))

def threeVerifierEncoding :=
  readUnaryEncoding.sum ((Encoding.bool.sum threeClauseEncoding).sum (Encoding.fin 2))

theorem threeClauses_runs (bound : Nat) (cert : Word) (n : Nat) (r : Registers 6)
    (hcounter : r outer = List.replicate n true) (h : Bounded bound cert r) :
    ∃ t b out, t ≤ n * (threeClauseCost bound + 1) + 2 ∧
      Exec (whileCounter outer threeClause) (.inl false) r t (b, out) ∧
      ParserResult (fun q => q input) (repeatParser (threeClauseParser cert) n) r b out ∧
      (b = true → Bounded bound cert out ∧ out outer = []) := by
  apply whileCounter_parser threeClause outer (fun q => q input)
    (threeClauseParser cert) (by intro q tail; simp [input, outer]) (Bounded bound cert) (threeClauseCost bound)
    ?_ (threeClause_runs bound cert) n r hcounter h
  intro q tail hq htail
  apply hq.set_counter outer (by decide) (by decide) (by decide) (by decide)
  have hh := hq.stack_le outer
  rw [htail] at hh
  simp only [List.length_cons] at hh
  omega


def threeVerifierCost (bound : Nat) : Nat := bound * (threeClauseCost bound + 1) + 3 * bound + 8

theorem threeVerifierCost_le_cubic (bound : Nat) : threeVerifierCost bound ≤ 64 * (bound + 1) ^ 3 := by
  have hsat := verifierCost_le_cubic bound
  have hlinear : 6 * bound + 11 ≤ 17 * (bound + 1) := by omega
  have hmul := Nat.mul_le_mul (Nat.le_succ bound) hlinear
  have hmul' : bound * (6 * bound + 11) ≤ 17 * (bound + 1) ^ 2 := by
    simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hmul
  have hpow : (bound + 1) ^ 2 ≤ (bound + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hmore := Nat.mul_le_mul_left 17 hpow
  have heq : threeVerifierCost bound = verifierCost bound + bound * (6 * bound + 11) := by
    simp [threeVerifierCost, verifierCost, threeClauseCost, Nat.mul_add]
    omega
  rw [heq]
  omega

theorem threeVerifier_runs (bound : Nat) (cert : Word) (r : Registers 6) (h : Bounded bound cert r) :
    ∃ t out, t ≤ threeVerifierCost bound ∧
      Exec threeVerifier threeVerifier.start r t
        (SATVerifier.verifyThree (r input) cert, out) := by
  have hi := h.stack_le input
  have ho := h.stack_le outer
  cases hp : readNat (r input) with
  | none =>
    let out := (readUnaryResult input outer r).2
    have heparse : Exec (readUnary input outer) (readUnary input outer).start r
        (readUnaryTime input outer r) (false, out) := by
      have hh := exec_readUnary input outer (by decide) r
      simpa [readUnaryResult, hp, out] using hh
    have hdecision : SATVerifier.verifyThree (r input) cert = false := by
      have hv := threeFormulaParser_verify cert (r input)
      simpa [threeFormulaParser, hp] using hv.symm
    refine ⟨readUnaryTime input outer r, out, ?_, ?_⟩
    · have ht := readUnaryTime_le input outer r
      unfold threeVerifierCost
      omega
    · rw [hdecision]
      exact exec_seq_failure (readUnary input outer) _ heparse
  | some result =>
    obtain ⟨n, rest⟩ := result
    let r₁ := StackMachine.set (StackMachine.set r input rest) outer (List.replicate n true)
    have h₁ : Bounded bound cert r₁ :=
      h.unary outer (by decide) (by decide) (by decide) (by decide) n rest hp
    have hparse : Exec (readUnary input outer) (readUnary input outer).start r
        ((r outer).length + 2 * n + 4) (true, r₁) :=
      exec_readUnary_encoded input outer (by decide) n rest r (Complexity.SAT.readNat_eq_some hp)
    have hn : n ≤ bound := by
      have hl := congrArg List.length (Complexity.SAT.readNat_eq_some hp)
      simp only [List.length_append, SATBounds.writeNat_length] at hl
      omega
    have hprod : n * (threeClauseCost bound + 1) ≤ bound * (threeClauseCost bound + 1) :=
      Nat.mul_le_mul_right (threeClauseCost bound + 1) hn
    have h₁in : r₁ input = rest := by simp [r₁, input, outer]
    obtain ⟨t, b, out, ht, heloop, hspec, _⟩ := threeClauses_runs bound cert n r₁ (by simp [r₁]) h₁
    cases hr : repeatParser (threeClauseParser cert) n rest with
    | none =>
      have hb : b = false := by simpa [ParserResult, h₁in, hr] using hspec
      subst b
      have hdecision : SATVerifier.verifyThree (r input) cert = false := by
        have hv := threeFormulaParser_verify cert (r input)
        simpa [threeFormulaParser, hp, hr] using hv.symm
      refine ⟨(r outer).length + 2 * n + 4 + t, out, ?_, ?_⟩
      · unfold threeVerifierCost
        omega
      · rw [hdecision]
        exact exec_seq (readUnary input outer) _ hparse
          (exec_seq_failure (whileCounter outer threeClause) (testEmpty input true false) heloop)
    | some tail =>
      have hh : b = true ∧ out input = tail := by
        simpa [ParserResult, h₁in, hr] using hspec
      obtain ⟨rfl, hout⟩ := hh
      have hdecision : SATVerifier.verifyThree (r input) cert = tail.isEmpty := by
        have hv := threeFormulaParser_verify cert (r input)
        simpa [threeFormulaParser, hp, hr] using hv.symm
      have htest : Exec (testEmpty input true false) (testEmpty input true false).start out 2
          (tail.isEmpty, out) := by
        change Exec (testEmpty input true false) 0 out 2 _
        have he := exec_testEmpty input true false out
        cases ht : tail.isEmpty <;> simpa [hout, ht] using he
      refine ⟨(r outer).length + 2 * n + 4 + (t + 2), out, ?_, ?_⟩
      · unfold threeVerifierCost
        omega
      · rw [hdecision]
        exact exec_seq (readUnary input outer) _ hparse
          (exec_seq (whileCounter outer threeClause) (testEmpty input true false) heloop htest)


def threeVerifierMachine : StackMachine.Machine := compile threeVerifier threeVerifierEncoding

theorem compiled_threeVerifier_runs (bound : Nat) (cert : Word) (r : Registers 6)
    (h : Bounded bound cert r) :
    ∃ out, StackMachine.run threeVerifierMachine (threeVerifierCost bound) ⟨threeVerifierMachine.start, r⟩ =
      some (SATVerifier.verifyThree (r input) cert, out) := by
  obtain ⟨t, out, ht, he⟩ := threeVerifier_runs bound cert r h
  refine ⟨out, ?_⟩
  apply StackMachine.run_mono _ ht
  exact compile_exec threeVerifierEncoding he

/-- The concrete seven-stack verifier returns the 3-SAT certificate checker's
answer on all words, including malformed encodings and clauses wider than three. -/
theorem compiled_threeVerifier_correct (w cert : Word) :
    ∃ out, StackMachine.run threeVerifierMachine (threeVerifierCost (w.length + cert.length))
      ⟨threeVerifierMachine.start, initialRegisters w cert⟩ = some (SATVerifier.verifyThree w cert, out) := by
  have hh := compiled_threeVerifier_runs (w.length + cert.length) cert (initialRegisters w cert)
    (initialRegisters_bounded w cert)
  simpa [initialRegisters] using hh

end Complexity.StackThreeCNFVerifier
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackThreeSATMachine.lean` (module `CobhamLean.Vendor.Complexity.StackThreeSATMachine`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackThreeSATMachine.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# A total finite stack-machine verifier for 3-SAT

The input uses the existing `pairWords` encoding.  The concrete machine first
unpacks the pair and then executes the checked literal/clause/formula loops.
The machine halts on every word within a uniform cubic number of primitive
stack instructions.  Transfer to the original tape-machine complexity class
uses the separate verified stack-machine simulation.
-/

@[expose] public section

namespace Complexity.StackThreeSATMachine

open Complexity.StackProgram

def program := seq StackPair.unpack (StackThreeCNFVerifier.threeVerifier)
def encoding := StackPair.unpackEncoding.sum
  (StackThreeCNFVerifier.threeVerifierEncoding)
def machine : StackMachine.Machine := compile program encoding

def decision (word : Word) : Bool :=
  match StackPair.decodePair word with
  | none => false
  | some (input, certificate) => SATVerifier.verifyThree input certificate

@[simp] theorem decision_pairWords (input certificate : Word) :
    decision (pairWords input certificate) = SATVerifier.verifyThree input certificate := by simp [decision]

theorem program_runs (word : Word) :
    ∃ t out, t ≤ 72 * (word.length + 1) ^ 3 ∧
      Exec program program.start (StackPair.initial word) t (decision word, out) := by
  cases hp : StackPair.decodePair word with
  | none =>
    obtain ⟨t, out, ht, he⟩ := StackPair.unpack_failure word hp
    have hh := exec_seq_failure StackPair.unpack (StackThreeCNFVerifier.threeVerifier) he
    refine ⟨t, out, ?_, ?_⟩
    · have hpow : word.length + 1 ≤ (word.length + 1) ^ 3 := Nat.le_pow (by decide)
      omega
    · simpa [program, seq, decision, hp] using hh
  | some result =>
    obtain ⟨input, certificate⟩ := result
    have hword := (StackPair.decodePair_eq_some_iff word input certificate).mp hp
    have hbounded := StackCNFVerifier.initialRegisters_bounded input certificate
    obtain ⟨t, out, ht, he⟩ := StackThreeCNFVerifier.threeVerifier_runs
      (input.length + certificate.length) certificate
      (StackCNFVerifier.initialRegisters input certificate) hbounded
    have hregs : StackPair.unpacked input certificate =
        StackCNFVerifier.initialRegisters input certificate := rfl
    have hu := StackPair.exec_unpack_pair input certificate
    rw [hregs] at hu
    have hh := exec_seq StackPair.unpack (StackThreeCNFVerifier.threeVerifier) hu he
    have hin : StackCNFVerifier.initialRegisters input certificate StackCNFVerifier.input = input := by
      simp [StackCNFVerifier.initialRegisters]
    rw [hin] at hh
    refine ⟨8 * input.length + 4 * certificate.length + 12 + t, out, ?_, ?_⟩
    · have hlength : word.length = 2 * input.length + certificate.length + 1 := by
        simp [hword, pairWords]
        omega
      have hb : input.length + certificate.length + 1 ≤ word.length + 1 := by omega
      have hpower := Nat.pow_le_pow_left hb 3
      have htime := StackThreeCNFVerifier.threeVerifierCost_le_cubic (input.length + certificate.length)
      have hmul := Nat.mul_le_mul_left 64 hpower
      have hlinear : word.length + 1 ≤ (word.length + 1) ^ 3 := Nat.le_pow (by decide)
      omega
    · simpa [program, seq, hword] using hh

/-- A fixed cubic fuel budget suffices on every input, including malformed pairs. -/
theorem machine_runs (word : Word) :
    ∃ out, StackMachine.runInput machine (72 * (word.length + 1) ^ 3) word =
      some (decision word, out) := by
  obtain ⟨t, out, ht, he⟩ := program_runs word
  refine ⟨out, ?_⟩
  exact StackMachine.run_mono _ ht _ _ (compile_exec encoding he)

theorem paired_accepts_iff (input certificate : Word) :
    (∃ t out, StackMachine.runInput machine t (pairWords input certificate) = some (true, out)) ↔
      SATVerifier.verifyThree input certificate = true := by
  obtain ⟨out₀, hcorrect⟩ := machine_runs (pairWords input certificate)
  rw [decision_pairWords] at hcorrect
  constructor
  · rintro ⟨t, out, h⟩
    have heq := StackMachine.run_deterministic machine (StackMachine.initial machine (pairWords input certificate)) h hcorrect
    exact (congrArg Prod.fst heq).symm
  · intro h
    rw [h] at hcorrect
    exact ⟨_, out₀, hcorrect⟩

/-- 3-SAT's linear certificate bound is realized by this concrete, total machine. -/
theorem ThreeSAT_iff_certificates (input : Word) :
    SAT.ThreeSAT input ↔ ∃ certificate : Word, certificate.length ≤ input.length ∧
      ∃ t out, StackMachine.runInput machine t (pairWords input certificate) = some (true, out) := by
  rw [SATVerifier.ThreeSAT_iff_exists_certificate]
  constructor
  · rintro ⟨certificate, hlen, h⟩
    exact ⟨certificate, hlen, (paired_accepts_iff input certificate).mpr h⟩
  · rintro ⟨certificate, hlen, h⟩
    exact ⟨certificate, hlen, (paired_accepts_iff input certificate).mp h⟩

end Complexity.StackThreeSATMachine
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Membership.lean` (module `CobhamLean.Vendor.Complexity.Membership`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Membership.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Membership in machine-based NP

The verifier below is an actual finite one-tape machine. Its polynomial runtime
comes from the proved finite stack programs and the counted tape simulation.
Certificates are finite bit lists whose lengths are linear in the input size.
-/

@[expose] public section

namespace Complexity

def satVerifierMachine : Machine := StackCompile.compile StackSATMachine.machine

theorem satVerifier_polynomial : PolynomialTimeMachine satVerifierMachine := by
  apply StackCompile.polynomialTimeMachine_of_stack StackSATMachine.machine
    (powerBound 55 3) (PolynomialBound.power 55 3)
  intro input
  obtain ⟨out, h⟩ := StackSATMachine.machine_runs input
  exact ⟨55 * (input.length + 1) ^ 3, StackSATMachine.decision input, out, Nat.le_refl _, h⟩

theorem satVerifier_accepts_iff (input certificate : Word) :
    Accepts satVerifierMachine (pairWords input certificate) ↔
      SATVerifier.verify input certificate = true := by
  have htotal : ∃ time decision registers, StackMachine.runInput StackSATMachine.machine time
      (pairWords input certificate) = some (decision, registers) := by
    obtain ⟨out, h⟩ := StackSATMachine.machine_runs (pairWords input certificate)
    exact ⟨_, _, out, h⟩
  exact (StackCompile.accepts_iff StackSATMachine.machine (pairWords input certificate) htotal).trans
    (StackSATMachine.paired_accepts_iff input certificate)

/-- SAT has a uniform polynomial-time one-tape verifier and linear certificates. -/
theorem sat_inNP : InNP SAT.SAT := by
  refine ⟨satVerifierMachine, 1, 1, satVerifier_polynomial, ?_⟩
  intro input
  constructor
  · intro h
    obtain ⟨certificate, hlen, hverify⟩ := SATVerifier.verify_complete h
    refine ⟨certificate, ?_, (satVerifier_accepts_iff input certificate).mpr hverify⟩
    simpa [powerBound_eq] using Nat.le_trans hlen (Nat.le_succ input.length)
  · rintro ⟨certificate, _, haccept⟩
    exact SATVerifier.verify_sound ((satVerifier_accepts_iff input certificate).mp haccept)

def threeSATVerifierMachine : Machine := StackCompile.compile StackThreeSATMachine.machine

theorem threeSATVerifier_polynomial : PolynomialTimeMachine threeSATVerifierMachine := by
  apply StackCompile.polynomialTimeMachine_of_stack StackThreeSATMachine.machine
    (powerBound 72 3) (PolynomialBound.power 72 3)
  intro input
  obtain ⟨out, h⟩ := StackThreeSATMachine.machine_runs input
  exact ⟨72 * (input.length + 1) ^ 3, StackThreeSATMachine.decision input, out, Nat.le_refl _, h⟩

theorem threeSATVerifier_accepts_iff (input certificate : Word) :
    Accepts threeSATVerifierMachine (pairWords input certificate) ↔
      SATVerifier.verifyThree input certificate = true := by
  have htotal : ∃ time decision registers, StackMachine.runInput StackThreeSATMachine.machine time
      (pairWords input certificate) = some (decision, registers) := by
    obtain ⟨out, h⟩ := StackThreeSATMachine.machine_runs (pairWords input certificate)
    exact ⟨_, _, out, h⟩
  exact (StackCompile.accepts_iff StackThreeSATMachine.machine (pairWords input certificate) htotal).trans
    (StackThreeSATMachine.paired_accepts_iff input certificate)

/-- 3-SAT has a uniform polynomial-time one-tape verifier and linear certificates. -/
theorem threeSAT_inNP : InNP SAT.ThreeSAT := by
  refine ⟨threeSATVerifierMachine, 1, 1, threeSATVerifier_polynomial, ?_⟩
  intro input
  constructor
  · intro h
    obtain ⟨certificate, hlen, hverify⟩ := SATVerifier.verifyThree_complete h
    refine ⟨certificate, ?_, (threeSATVerifier_accepts_iff input certificate).mpr hverify⟩
    simpa [powerBound_eq] using Nat.le_trans hlen (Nat.le_succ input.length)
  · rintro ⟨certificate, _, haccept⟩
    exact SATVerifier.verifyThree_sound ((threeSATVerifier_accepts_iff input certificate).mp haccept)

end Complexity
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Reductions.lean` (module `CobhamLean.Vendor.Complexity.Reductions`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Reductions.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Many-one reductions compose through actual polynomial-time transducers. The
hardness transfer theorems quantify over the original machine-based NP class.
-/

@[expose] public section

namespace Complexity

/-- Transitivity of polynomial-time many-one reductions. -/
theorem PolyRed.trans {A B C : Language} (hAB : PolyRed A B) (hBC : PolyRed B C) :
    PolyRed A C := by
  obtain ⟨f, hf, hAB⟩ := hAB
  obtain ⟨g, hg, hBC⟩ := hBC
  exact ⟨fun input => g (f input), polyTime_comp (f := f) (g := g) hg hf,
    fun input => (hAB input).trans (hBC (f input))⟩

theorem polyRed_trans {A B C : Language} (hAB : PolyRed A B) (hBC : PolyRed B C) :
    PolyRed A C := hAB.trans hBC

/-- Reduce a known NP-hard language to the target. -/
theorem NPHard.of_reduction {A B : Language} (hA : NPHard A) (hAB : PolyRed A B) :
    NPHard B := by
  intro L hL
  exact (hA L hL).trans hAB

/-- NP membership plus a reduction from any NP-hard language gives completeness. -/
theorem NPComplete.of_reduction {A B : Language} (hA : NPHard A)
    (hAB : PolyRed A B) (hB : InNP B) : NPComplete B :=
  ⟨hB, hA.of_reduction hAB⟩

theorem NPComplete.npHard {L : Language} (hL : NPComplete L) : NPHard L := hL.2

theorem NPComplete.inNP {L : Language} (hL : NPComplete L) : InNP L := hL.1

/-- Transfer completeness along a polynomial reduction, when the destination's
NP verifier has separately been established. -/
theorem NPComplete.transfer {A B : Language} (hA : NPComplete A)
    (hAB : PolyRed A B) (hB : InNP B) : NPComplete B :=
  NPComplete.of_reduction hA.2 hAB hB

end Complexity
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/NPCompleteness.lean` (module `CobhamLean.Vendor.Complexity.NPCompleteness`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/NPCompleteness.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Cook–Levin and 3-SAT completeness for the concrete binary-word languages.
The reduction computes an explicit finite computation tableau using the
verified polynomial-time emitter compiler. Membership and all reductions use
the original finite single-tape machine model in `Complexity.Classes`.
-/

@[expose] public section

namespace Complexity

/-- Every machine-defined NP language admits a total polynomial-time
many-one reduction to the specified encoding of CNF satisfiability. -/
theorem InNP.polyRed_sat {L : Language} (hL : InNP L) : PolyRed L SAT.SAT := by
  obtain ⟨program, hprogram⟩ := CookLevinEmitter.inNP_emitter hL
  refine ⟨fun input => SAT.encode (program.emit input (fun _ => input.length)),
    StackTableauEmitter.polyTime_emitter program, ?_⟩
  intro input
  exact hprogram input

/-- Cook–Levin hardness, with actual polynomial-time tableau construction. -/
theorem sat_np_hard : NPHard SAT.SAT := by
  intro L hL
  exact hL.polyRed_sat

/-- Encoded CNF satisfiability is NP-complete. -/
theorem sat_np_complete : NPComplete SAT.SAT :=
  ⟨sat_inNP, sat_np_hard⟩

/-- Every machine-defined NP language reduces in polynomial time to encoded
3-CNF satisfiability, with clauses containing at most three literals. -/
theorem InNP.polyRed_threeSAT {L : Language} (hL : InNP L) :
    PolyRed L SAT.ThreeSAT :=
  hL.polyRed_sat.trans sat_polyRed_threeSAT

theorem threeSAT_np_hard : NPHard SAT.ThreeSAT := by
  intro L hL
  exact hL.polyRed_threeSAT

/-- Encoded 3-CNF satisfiability is NP-complete. -/
theorem threeSAT_np_complete : NPComplete SAT.ThreeSAT :=
  ⟨threeSAT_inNP, threeSAT_np_hard⟩

/-- A polynomial-time reduction from SAT proves hardness of its destination. -/
theorem npHard_of_sat_reduction {L : Language} (h : PolyRed SAT.SAT L) :
    NPHard L :=
  sat_np_hard.of_reduction h

/-- SAT provides a reusable source problem for downstream completeness proofs. -/
theorem npComplete_of_sat_reduction {L : Language} (hL : InNP L)
    (h : PolyRed SAT.SAT L) : NPComplete L :=
  sat_np_complete.transfer h hL

/-- A polynomial-time reduction from 3-SAT proves hardness of its destination. -/
theorem npHard_of_threeSAT_reduction {L : Language} (h : PolyRed SAT.ThreeSAT L) :
    NPHard L :=
  threeSAT_np_hard.of_reduction h

/-- 3-SAT provides a reusable source problem for downstream completeness proofs. -/
theorem npComplete_of_threeSAT_reduction {L : Language} (hL : InNP L)
    (h : PolyRed SAT.ThreeSAT L) : NPComplete L :=
  threeSAT_np_complete.transfer h hL

end Complexity
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Nondeterministic.lean` (module `CobhamLean.Vendor.Complexity.Nondeterministic`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Nondeterministic.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Nondeterministic machines

Nondeterministic single-tape machines in the style of Arora and Barak (*Computational
Complexity: A Modern Approach*, ch. 2): a machine has two transition tables and may follow
either at every step. `NondeterministicPolyTime L` says that such a machine accepts `L` and
that every computation path halts within a polynomial number of steps. The theorem
`inNP_iff_nondeterministicPolyTime` proves that this class is `InNP`.
-/

@[expose] public section

namespace Complexity

/-- A nondeterministic machine: like `Machine`, with two tables; each step may follow either. -/
structure NMachine where
  states : Nat
  start : Fin (states + 1)
  code : Bool → Fin (states + 1) → Symbol → Instruction (states + 1)

/-- `M.run choices q t` runs `M` from state `q` and tape `t`, using the table `code c` for the
step consuming choice `c`: `some (b, t')` if it executes `halt b` (halting counts as a step)
before the choices run out, with final tape `t'`, and `none` otherwise. -/
def NMachine.run (M : NMachine) :
    List Bool → Fin (M.states + 1) → Tape → Option (Bool × Tape)
  | [], _, _ => none
  | c :: choices, q, t =>
    match M.code c q t.read with
    | .halt b => some (b, t)
    | .step a d q' => M.run choices q' ((t.write a).move d)

/-- Nondeterministic polynomial time: some nondeterministic machine `M` and bound
`p n = c * (n + 1) ^ k` such that, on every input `x`, every computation path halts within
`p |x|` steps, and `x ∈ L` iff some computation path accepts. -/
def NondeterministicPolyTime (L : Language) : Prop :=
  ∃ M : NMachine, ∃ coefficient exponent, ∀ input : Word,
    (∀ choices : List Bool, choices.length = powerBound coefficient exponent input.length →
      M.run choices M.start (Tape.ofInput input) ≠ none) ∧
    (L input ↔ ∃ choices tape, M.run choices M.start (Tape.ofInput input) = some (true, tape))

end Complexity
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/NTM/Basic.lean` (module `CobhamLean.Vendor.Complexity.NTM.Basic`). Core-only source: compatibility preamble. 1 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/NTM/Basic.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Elementary tools for nondeterministic machines

This module provides the basic vocabulary for reasoning about `NMachine.run`:

* `runD` runs a nondeterministic machine along a choice list that is extended by `false`
  once it is exhausted, and `padChoices` is the corresponding finite choice list;
* `lift` regards a deterministic machine as a nondeterministic one;
* `Steps` is the relation "from a configuration, the machine executes exactly the given
  choices without halting and reaches another configuration", with lemmas that turn such
  phases into statements about `NMachine.run`;
* `seq` runs one nondeterministic machine after another, as `sequenceMachine` does for
  deterministic machines.
-/

@[expose] public section

namespace Complexity.NTM

open StackCompiler (continueInstruction)

/-! ## Runs along padded choice lists -/

/-- Run along `choices`, using the choice `false` after the list is exhausted. -/
def runD (M : NMachine) :
    Nat → List Bool → Fin (M.states + 1) → Tape → Option (Bool × Tape)
  | 0, _, _, _ => none
  | fuel + 1, cs, q, t =>
    match M.code (cs.headD false) q t.read with
    | .halt b => some (b, t)
    | .step a d q' => runD M fuel cs.tail q' ((t.write a).move d)

/-- The first `n` choices of `cs` followed by infinitely many `false` choices. -/
def padChoices : Nat → List Bool → List Bool
  | 0, _ => []
  | n + 1, cs => cs.headD false :: padChoices n cs.tail

@[simp] theorem padChoices_length (n : Nat) (cs : List Bool) :
    (padChoices n cs).length = n := by
  induction n generalizing cs with
  | zero => rfl
  | succ n ih => simp [padChoices, ih]

theorem padChoices_eq (n : Nat) (cs : List Bool) :
    padChoices n cs = cs.take n ++ List.replicate (n - cs.length) false := by
  induction n generalizing cs with
  | zero => simp [padChoices]
  | succ n ih =>
    cases cs with
    | nil =>
      simp only [padChoices, List.headD_nil, List.tail_nil, ih, List.take_nil, List.nil_append,
        List.length_nil, Nat.sub_zero, List.replicate_succ]
    | cons c cs =>
      simp only [padChoices, List.headD_cons, List.tail_cons, ih, List.take_succ_cons,
        List.length_cons, List.cons_append, Nat.add_sub_add_right]

theorem runD_eq_run (M : NMachine) (fuel : Nat) (cs : List Bool) (q : Fin (M.states + 1))
    (t : Tape) : runD M fuel cs q t = M.run (padChoices fuel cs) q t := by
  induction fuel generalizing cs q t with
  | zero => rfl
  | succ fuel ih =>
    simp only [runD, padChoices, NMachine.run]
    cases M.code (cs.headD false) q t.read with
    | halt b => rfl
    | step a d q' => exact ih _ _ _

/-- A halting run is not affected by additional choices. -/
theorem run_append (M : NMachine) (cs ds : List Bool) (q : Fin (M.states + 1)) (t : Tape)
    (result : Bool × Tape) (h : M.run cs q t = some result) :
    M.run (cs ++ ds) q t = some result := by
  induction cs generalizing q t with
  | nil => simp [NMachine.run] at h
  | cons c cs ih =>
    simp only [NMachine.run, List.cons_append] at h ⊢
    cases hc : M.code c q t.read with
    | halt b => simpa [hc] using h
    | step a d q' =>
      rw [hc] at h
      exact ih _ _ h

/-! ## Deterministic machines -/

/-- A deterministic machine, ignoring every choice. -/
def lift (D : Machine) : NMachine := ⟨D.states, D.start, fun _ => D.code⟩

theorem lift_run (D : Machine) (cs : List Bool) (q : Fin (D.states + 1)) (t : Tape) :
    (lift D).run cs q t = Complexity.run D cs.length ⟨q, t⟩ := by
  induction cs generalizing q t with
  | nil => rfl
  | cons c cs ih =>
    simp only [NMachine.run, lift, List.length_cons, Complexity.run]
    cases D.code q t.read with
    | halt b => rfl
    | step a d q' => exact ih _ _

theorem runD_lift (D : Machine) (fuel : Nat) (cs : List Bool) (q : Fin (D.states + 1))
    (t : Tape) : runD (lift D) fuel cs q t = Complexity.run D fuel ⟨q, t⟩ := by
  induction fuel generalizing cs q t with
  | zero => rfl
  | succ fuel ih =>
    simp only [runD, lift, Complexity.run]
    cases D.code q t.read with
    | halt b => rfl
    | step a d q' => exact ih _ _ _

/-! ## Non-halting phases -/

/-- `Steps N q t cs q' t'`: from control state `q` and tape `t`, the machine executes one
non-halting instruction for each choice in `cs` and reaches `q'` and `t'`. -/
inductive Steps (N : NMachine) :
    Fin (N.states + 1) → Tape → List Bool → Fin (N.states + 1) → Tape → Prop where
  | refl (q : Fin (N.states + 1)) (t : Tape) : Steps N q t [] q t
  | step {c : Bool} {q : Fin (N.states + 1)} {t : Tape} {a : Symbol} {d : Move}
      {q' : Fin (N.states + 1)} {cs : List Bool} {q'' : Fin (N.states + 1)} {t'' : Tape}
      (hc : N.code c q t.read = .step a d q')
      (rest : Steps N q' ((t.write a).move d) cs q'' t'') : Steps N q t (c :: cs) q'' t''

namespace Steps

variable {N : NMachine}

theorem run {q : Fin (N.states + 1)} {t : Tape} {cs : List Bool} {q' : Fin (N.states + 1)}
    {t' : Tape} (h : Steps N q t cs q' t') (rest : List Bool) :
    N.run (cs ++ rest) q t = N.run rest q' t' := by
  induction h with
  | refl => rfl
  | step hc _ ih =>
    simp only [List.cons_append, NMachine.run, hc]
    exact ih

theorem trans {q : Fin (N.states + 1)} {t : Tape} {cs : List Bool} {q' : Fin (N.states + 1)}
    {t' : Tape} {ds : List Bool} {q'' : Fin (N.states + 1)} {t'' : Tape}
    (h : Steps N q t cs q' t') (h' : Steps N q' t' ds q'' t'') :
    Steps N q t (cs ++ ds) q'' t'' := by
  induction h with
  | refl => exact h'
  | step hc _ ih => exact .step hc (ih h')

theorem single {c : Bool} {q : Fin (N.states + 1)} {t : Tape} {a : Symbol} {d : Move}
    {q' : Fin (N.states + 1)} (hc : N.code c q t.read = .step a d q') :
    Steps N q t [c] q' ((t.write a).move d) := .step hc (.refl _ _)

/-- A run that stops inside a non-halting phase has not halted. -/
theorem run_prefix {q : Fin (N.states + 1)} {t : Tape} {cs : List Bool}
    {q' : Fin (N.states + 1)} {t' : Tape} (h : Steps N q t cs q' t') :
    ∀ pre suf : List Bool, cs = pre ++ suf → N.run pre q t = none := by
  induction h with
  | refl =>
    intro pre suf hcs
    cases pre with
    | nil => rfl
    | cons c pre => simp at hcs
  | step hc _ ih =>
    intro pre suf hcs
    cases pre with
    | nil => rfl
    | cons c' pre =>
      simp only [List.cons_append, List.cons.injEq] at hcs
      obtain ⟨rfl, hcs⟩ := hcs
      simp only [NMachine.run, hc]
      exact ih pre suf hcs

/-- Execution along an equivalent tape representation. -/
theorem equivalent {q : Fin (N.states + 1)} {t : Tape} {cs : List Bool}
    {q' : Fin (N.states + 1)} {t' : Tape} (h : Steps N q t cs q' t') :
    ∀ u : Tape, t.Equivalent u → ∃ u', Steps N q u cs q' u' ∧ t'.Equivalent u' := by
  induction h with
  | refl q t => exact fun u hu => ⟨u, .refl _ _, hu⟩
  | @step c q t a d q₁ cs q'' t'' hc _ ih =>
    intro u hu
    obtain ⟨u', hs, he⟩ := ih _ ((hu.write a).move d)
    refine ⟨u', .step (by rw [← hu.read]; exact hc) hs, he⟩

end Steps

/-- A phase of exactly `n` non-halting instructions, whatever the choices, splits every
sufficiently long run. -/
theorem run_phase_long {N : NMachine} {q : Fin (N.states + 1)} {t : Tape} {n : Nat}
    {P : List Bool → Fin (N.states + 1) → Tape → Prop}
    (h : ∀ cs : List Bool, cs.length = n →
      ∃ q' t', Steps N q t cs q' t' ∧ P cs q' t')
    (cs : List Bool) (hn : n ≤ cs.length) :
    ∃ q' t', P (cs.take n) q' t' ∧ N.run cs q t = N.run (cs.drop n) q' t' := by
  obtain ⟨q', t', hs, hp⟩ := h (cs.take n) (by simp [Nat.min_eq_left hn])
  refine ⟨q', t', hp, ?_⟩
  have hr := hs.run (cs.drop n)
  rwa [List.take_append_drop] at hr

theorem run_phase_short {N : NMachine} {q : Fin (N.states + 1)} {t : Tape} {n : Nat}
    (h : ∀ cs : List Bool, cs.length = n → ∃ q' t', Steps N q t cs q' t')
    (cs : List Bool) (hn : cs.length ≤ n) : N.run cs q t = none := by
  obtain ⟨q', t', hs⟩ := h (cs ++ List.replicate (n - cs.length) false) (by simp <;> omega)
  exact hs.run_prefix cs _ rfl

/-- A deterministic halting run consists of a choice-independent non-halting phase,
followed by the halting instruction. -/
theorem halt_steps (D : Machine) (fuel : Nat) (q : Fin (D.states + 1)) (t : Tape)
    (b : Bool) (t' : Tape) (h : Complexity.run D fuel ⟨q, t⟩ = some (b, t')) :
    ∃ n q', n < fuel ∧
      (∀ cs : List Bool, cs.length = n → Steps (lift D) q t cs q' t') ∧
      D.code q' t'.read = .halt b := by
  induction fuel generalizing q t with
  | zero => simp [Complexity.run] at h
  | succ fuel ih =>
    cases hc : D.code q t.read with
    | halt b' =>
      have heq : (b', t) = (b, t') := by simpa [Complexity.run, hc] using h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨0, q, by omega, ?_, hc⟩
      intro cs hcs
      rw [List.length_eq_zero_iff.mp hcs]
      exact .refl _ _
    | step a d q₁ =>
      have h' : Complexity.run D fuel ⟨q₁, (t.write a).move d⟩ = some (b, t') := by
        simpa [Complexity.run, hc] using h
      obtain ⟨n, q', hn, hs, hq⟩ := ih q₁ _ h'
      refine ⟨n + 1, q', by omega, ?_, hq⟩
      intro cs hcs
      cases cs with
      | nil => simp at hcs
      | cons c cs => exact .step (N := lift D) hc (hs cs (by simpa using hcs))

/-! ## Sequential composition -/

def seqLeft (A B : NMachine) (q : Fin (A.states + 1)) : Fin (A.states + B.states + 1 + 1) :=
  ⟨q.val, by have := q.isLt; omega⟩

def seqRight (A B : NMachine) (q : Fin (B.states + 1)) : Fin (A.states + B.states + 1 + 1) :=
  ⟨A.states + 1 + q.val, by have := q.isLt; omega⟩

/-- Run `A`; when it accepts, continue with `B` on the same tape (one extra instruction);
when it rejects, reject. -/
def seq (A B : NMachine) : NMachine where
  states := A.states + B.states + 1
  start := seqLeft A B A.start
  code c q a :=
    if h : q.val < A.states + 1 then
      continueInstruction (seqLeft A B) (seqRight A B B.start) a (A.code c ⟨q.val, h⟩ a)
    else
      (B.code c ⟨q.val - (A.states + 1), by have := q.isLt; omega⟩ a).mapState (seqRight A B)

theorem seq_code_left (A B : NMachine) (c : Bool) (q : Fin (A.states + 1)) (a : Symbol) :
    (seq A B).code c (seqLeft A B q) a =
      continueInstruction (seqLeft A B) (seqRight A B B.start) a (A.code c q a) := by
  simp [seq, seqLeft, q.isLt]

theorem seq_code_right (A B : NMachine) (c : Bool) (q : Fin (B.states + 1)) (a : Symbol) :
    (seq A B).code c (seqRight A B q) a = (B.code c q a).mapState (seqRight A B) := by
  have h : ¬ A.states + 1 + q.val < A.states + 1 := by omega
  simp [seq, seqRight, h]

theorem Steps.seqLeft {A B : NMachine} {q : Fin (A.states + 1)} {t : Tape} {cs : List Bool}
    {q' : Fin (A.states + 1)} {t' : Tape} (h : Steps A q t cs q' t') :
    Steps (seq A B) (NTM.seqLeft A B q) t cs (NTM.seqLeft A B q') t' := by
  induction h with
  | refl => exact .refl _ _
  | step hc _ ih =>
    refine .step ?_ ih
    rw [seq_code_left, hc]
    rfl

theorem Steps.seqRight {A B : NMachine} {q : Fin (B.states + 1)} {t : Tape} {cs : List Bool}
    {q' : Fin (B.states + 1)} {t' : Tape} (h : Steps B q t cs q' t') :
    Steps (seq A B) (NTM.seqRight A B q) t cs (NTM.seqRight A B q') t' := by
  induction h with
  | refl => exact .refl _ _
  | step hc _ ih =>
    refine .step ?_ ih
    rw [seq_code_right, hc]
    rfl

/-- The accepting halt of the first machine becomes one instruction entering the second
machine; it rewrites the scanned symbol. -/
theorem steps_continue (A B : NMachine) (c : Bool) (q : Fin (A.states + 1)) (t : Tape)
    (hc : A.code c q t.read = .halt true) :
    Steps (seq A B) (seqLeft A B q) t [c] (seqRight A B B.start) (t.write t.read) := by
  have h := Steps.single (N := seq A B) (c := c) (q := seqLeft A B q) (t := t) (a := t.read)
    (d := .stay) (q' := seqRight A B B.start) (by rw [seq_code_left, hc]; rfl)
  simpa [Tape.move] using h

theorem run_seqRight (A B : NMachine) (cs : List Bool) (q : Fin (B.states + 1)) (t : Tape) :
    (seq A B).run cs (seqRight A B q) t = B.run cs q t := by
  induction cs generalizing q t with
  | nil => rfl
  | cons c cs ih =>
    simp only [NMachine.run, seq_code_right]
    cases B.code c q t.read with
    | halt b => rfl
    | step a d q' => exact ih _ _

theorem write_read_equivalent (t : Tape) : (t.write t.read).Equivalent t := by
  cases t with
  | mk left right =>
    cases right with
    | nil =>
      refine ⟨BlankEq.refl _, ?_⟩
      simpa [Tape.write, Tape.read] using BlankEq.replicate_blank 1
    | cons a rest => exact Tape.Equivalent.refl _

end Complexity.NTM
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/NTM/Core.lean` (module `CobhamLean.Vendor.Complexity.NTM.Core`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/NTM/Core.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Simulating a nondeterministic machine on Boolean stacks

A finite stack program simulating an `NMachine` along the choices stored in a register.
As in `TapeToStacks`, the scanned symbol is kept in finite control and the two halves of
the tape are stored, two bits per symbol, in two registers. Before every simulated
instruction one choice is popped from the choice register; an empty register supplies the
choice `false`, exactly as `runD` does. The program halts with the simulated decision.

The registers are parameters, so the program can be embedded in larger programs.
-/

@[expose] public section

namespace Complexity.NTM

open StackProgram
open StackMachine (Registers set branch)
open TapeToStacks (high low pairSymbol symbols symbolEncoding readCost pairSymbol_bits)

/-! ## Expanding raw bits into symbol pairs -/

/-- Pop the bits of `src` and push their symbol encodings onto `dst`, three instructions
per bit. -/
def expand {k : Nat} (src dst : Fin (k + 1)) : Program k (Fin 6) where
  start := 0
  code q := if q = 0 then .pop src 1 2 4
    else if q = 1 then .halt true
    else if q = 2 then .push dst true 3
    else if q = 3 then .push dst false 0
    else if q = 4 then .push dst false 5
    else .push dst true 0

theorem exec_expand {k : Nat} (src dst : Fin (k + 1)) (hne : src ≠ dst) (xs : List Bool)
    (r : Registers k) (hr : r src = xs) :
    Exec (expand src dst) 0 r (3 * xs.length + 2)
      (true, set (set r src []) dst (symbols (xs.reverse.map Symbol.bit) ++ r dst)) := by
  induction xs generalizing r with
  | nil =>
    have heq : set (set r src []) dst (symbols (([] : List Bool).reverse.map Symbol.bit) ++ r dst) =
        set r src [] := by
      funext j
      by_cases hj : j = dst
      · subst j; simp [Ne.symm hne, symbols]
      · simp [StackMachine.set, hj]
    rw [heq]
    exact .next (q' := 1) (r' := set r src [])
      (by simp [StackProgram.step, expand, hr, branch])
      (.halt (by simp [StackProgram.step, expand]))
  | cons b xs ih =>
    let r' := set (set r src xs) dst (high (.bit b) :: low (.bit b) :: r dst)
    have h := ih r' (by simp [r', hne])
    have hpop : StackProgram.step (expand src dst) 0 r =
        .inr ((if b then 4 else 2), set r src xs) := by
      cases b <;> simp [StackProgram.step, expand, hr, branch]
    have hlow : StackProgram.step (expand src dst) (if b then 4 else 2) (set r src xs) =
        .inr ((if b then 5 else 3), set (set r src xs) dst (low (.bit b) :: r dst)) := by
      cases b <;> simp [StackProgram.step, expand, low, Ne.symm hne]
    have hhigh : StackProgram.step (expand src dst) (if b then 5 else 3)
        (set (set r src xs) dst (low (.bit b) :: r dst)) = .inr (0, r') := by
      cases b <;> simp [StackProgram.step, expand, high, r', StackWords.set_overwrite]
    have hh := Exec.next hpop (Exec.next hlow (Exec.next hhigh h))
    have hout : set (set r' src []) dst (symbols (xs.reverse.map Symbol.bit) ++ r' dst) =
        set (set r src []) dst (symbols ((b :: xs).reverse.map Symbol.bit) ++ r dst) := by
      funext j
      by_cases hj : j = dst
      · subst j
        simp [r', symbols, List.reverse_cons, List.map_append, TapeToStacks.symbols_append]
      · by_cases hs : j = src
        · subst j; simp [hj]
        · simp [r', StackMachine.set, hj, hs]
    rw [hout] at hh
    have htime : 3 * xs.length + 2 + 1 + 1 + 1 = 3 * (b :: xs).length + 2 := by
      simp only [List.length_cons]; omega
    rw [htime] at hh
    exact hh

/-! ## The simulation program -/

inductive Label (M : NMachine) where
  | read (q : Fin (M.states + 1)) (fromLeft : Bool)
  | readLow (q : Fin (M.states + 1)) (fromLeft first : Bool)
  | choose (q : Fin (M.states + 1)) (head : Symbol)
  | exec (c : Bool) (q : Fin (M.states + 1)) (head : Symbol)
  | writeHigh (q : Fin (M.states + 1)) (goLeft first : Bool)

abbrev LabelSum (M : NMachine) :=
  Sum (Fin (M.states + 1) × Bool)
    (Sum (Fin (M.states + 1) × (Bool × Bool))
      (Sum (Fin (M.states + 1) × Symbol)
        (Sum (Bool × (Fin (M.states + 1) × Symbol))
          (Fin (M.states + 1) × (Bool × Bool)))))

def Label.toSum {M : NMachine} : Label M → LabelSum M
  | .read q b => .inl (q, b)
  | .readLow q b c => .inr (.inl (q, b, c))
  | .choose q a => .inr (.inr (.inl (q, a)))
  | .exec c q a => .inr (.inr (.inr (.inl (c, q, a))))
  | .writeHigh q b c => .inr (.inr (.inr (.inr (q, b, c))))

def Label.ofSum {M : NMachine} : LabelSum M → Label M
  | .inl (q, b) => .read q b
  | .inr (.inl (q, b, c)) => .readLow q b c
  | .inr (.inr (.inl (q, a))) => .choose q a
  | .inr (.inr (.inr (.inl (c, q, a)))) => .exec c q a
  | .inr (.inr (.inr (.inr (q, b, c)))) => .writeHigh q b c

@[simp] theorem Label.ofSum_toSum {M : NMachine} (q : Label M) :
    Label.ofSum q.toSum = q := by cases q <;> rfl

def labelSumEncoding (M : NMachine) : Encoding (LabelSum M) :=
  let q := Encoding.fin M.states
  let bb := Encoding.bool.prod Encoding.bool
  (q.prod Encoding.bool).sum ((q.prod bb).sum ((q.prod symbolEncoding).sum
    ((Encoding.bool.prod (q.prod symbolEncoding)).sum (q.prod bb))))

def labelEncoding (M : NMachine) : Encoding (Label M) where
  states := (labelSumEncoding M).states
  encode q := (labelSumEncoding M).encode q.toSum
  decode q := Label.ofSum ((labelSumEncoding M).decode q)
  decode_encode q := by simp [(labelSumEncoding M).decode_encode]

/-- The register holding the tape half on the given side (`true` is the left half). -/
def sideRegister {k : Nat} (lt rt : Fin (k + 1)) (side : Bool) : Fin (k + 1) :=
  if side then lt else rt

/-- Simulate `M` with the choices in register `ch`, the left half of the tape in `lt` and
the right half (after the scanned cell) in `rt`. -/
def core (M : NMachine) {k : Nat} (ch lt rt : Fin (k + 1)) : Program k (Label M) where
  start := .read M.start false
  code label := match label with
    | .read q side =>
      .pop (sideRegister lt rt side) (.choose q .blank)
        (.readLow q side false) (.readLow q side true)
    | .readLow q side first =>
      .pop (sideRegister lt rt side) (.choose q (pairSymbol first false))
        (.choose q (pairSymbol first false)) (.choose q (pairSymbol first true))
    | .choose q a => .pop ch (.exec false q a) (.exec false q a) (.exec true q a)
    | .exec c q a => match M.code c q a with
      | .halt b => .halt b
      | .step a' .stay q' => .goto (.choose q' a')
      | .step a' .left q' => .push rt (low a') (.writeHigh q' true (high a'))
      | .step a' .right q' => .push lt (low a') (.writeHigh q' false (high a'))
    | .writeHigh q side first => .push (sideRegister lt rt (!side)) first (.read q side)

theorem exec_read (M : NMachine) {k : Nat} (ch lt rt : Fin (k + 1))
    (q : Fin (M.states + 1)) (side : Bool) (xs : List Symbol) (r : Registers k)
    (hr : r (sideRegister lt rt side) = symbols xs) (time : Nat) (result : Bool × Registers k)
    (h : Exec (core M ch lt rt) (.choose q (xs.headD .blank))
      (set r (sideRegister lt rt side) (symbols (xs.drop 1))) time result) :
    Exec (core M ch lt rt) (.read q side) r (time + readCost xs) result := by
  cases xs with
  | nil =>
    exact .next (by simp [StackProgram.step, core, hr, branch, symbols]) h
  | cons a rest =>
    have hs : StackProgram.step (core M ch lt rt) (.read q side) r =
        .inr (.readLow q side (high a),
          set r (sideRegister lt rt side) (low a :: symbols rest)) := by
      cases hhigh : high a <;> simp [StackProgram.step, core, symbols, branch, hr, hhigh]
    have ht : StackProgram.step (core M ch lt rt) (.readLow q side (high a))
        (set r (sideRegister lt rt side) (low a :: symbols rest)) =
        .inr (.choose q a, set r (sideRegister lt rt side) (symbols rest)) := by
      have hp := pairSymbol_bits a
      cases hlow : low a <;> simp_all [StackProgram.step, core, branch]
    exact .next hs (.next ht (by simpa [readCost] using h))

theorem branch_headD {α : Type} (cs : List Bool) (f : Bool → α) :
    branch cs (f false) (f false) (f true) = f (cs.headD false) := by
  cases cs with
  | nil => rfl
  | cons c cs => cases c <;> rfl

/-- Each simulated instruction costs at most five stack instructions. -/
theorem core_simulates (M : NMachine) {k : Nat} (ch lt rt : Fin (k + 1))
    (hcl : ch ≠ lt) (hcr : ch ≠ rt) (hlr : lt ≠ rt)
    (fuel : Nat) (cs : List Bool) (q : Fin (M.states + 1)) (t : Tape) (b : Bool) (out : Tape)
    (hrun : runD M fuel cs q t = some (b, out)) (r : Registers k)
    (hch : r ch = cs) (hlt : r lt = symbols t.left) (hrt : r rt = symbols (t.right.drop 1)) :
    ∃ time r', time ≤ 5 * fuel ∧
      Exec (core M ch lt rt) (.choose q t.read) r time (b, r') := by
  induction fuel generalizing cs q t r with
  | zero => simp [runD] at hrun
  | succ fuel ih =>
    obtain ⟨c, hcd⟩ : ∃ c, cs.headD false = c := ⟨_, rfl⟩
    have hrun' : (match M.code c q t.read with
        | .halt b => some (b, t)
        | .step a d q' => runD M fuel cs.tail q' ((t.write a).move d)) = some (b, out) := by
      rw [← hcd]; exact hrun
    let r₁ := set r ch cs.tail
    have hchoose : StackProgram.step (core M ch lt rt) (.choose q t.read) r =
        .inr (.exec c q t.read, r₁) := by
      simp only [StackProgram.step, core, hch, r₁]
      rw [branch_headD cs (fun c => Label.exec c q t.read), hcd]
    have hlt₁ : r₁ lt = symbols t.left := by simp [r₁, Ne.symm hcl, hlt]
    have hrt₁ : r₁ rt = symbols (t.right.drop 1) := by simp [r₁, Ne.symm hcr, hrt]
    have hch₁ : r₁ ch = cs.tail := by simp [r₁]
    cases hc : M.code c q t.read with
    | halt b' =>
      have heq : (b', t) = (b, out) := by simpa [hc] using hrun'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨2, r₁, by omega, .next hchoose (.halt ?_)⟩
      simp [StackProgram.step, core, hc]
    | step a d q' =>
      have hnext : runD M fuel cs.tail q' ((t.write a).move d) = some (b, out) := by
        simpa [hc] using hrun'
      cases d with
      | stay =>
        obtain ⟨time, r', ht, he⟩ := ih cs.tail q' ((t.write a).move .stay) hnext r₁ hch₁
          (by simpa [Tape.move, Tape.write] using hlt₁)
          (by simpa [Tape.move, Tape.write] using hrt₁)
        have he' : Exec (core M ch lt rt) (.choose q' a) r₁ time (b, r') := by
          simpa [Tape.move, Tape.write, Tape.read] using he
        refine ⟨time + 1 + 1, r', by omega, .next hchoose (.next ?_ he')⟩
        simp [StackProgram.step, core, hc]
      | right =>
        let r₂ := set r₁ lt (low a :: r₁ lt)
        let r₃ := set r₂ lt (high a :: r₂ lt)
        have hlt₃ : r₃ lt = symbols (a :: t.left) := by simp [r₃, r₂, hlt₁, symbols]
        have hrt₃ : r₃ (sideRegister lt rt false) = symbols (t.right.drop 1) := by
          simp [r₃, r₂, sideRegister, Ne.symm hlr, hrt₁]
        have htape : (t.write a).move .right = ⟨a :: t.left, t.right.drop 1⟩ := by
          rw [Tape.move_right_eq]; simp [Tape.write]
        rw [htape] at hnext
        obtain ⟨time, r', ht, he⟩ := ih cs.tail q' ⟨a :: t.left, t.right.drop 1⟩ hnext
          (set r₃ (sideRegister lt rt false) (symbols ((t.right.drop 1).drop 1)))
          (by simp [r₃, r₂, sideRegister, hcl, hcr, hch₁])
          (by simp [sideRegister, hlr, hlt₃])
          (by simp [sideRegister])
        have hread := exec_read M ch lt rt q' false (t.right.drop 1) r₃ hrt₃ time (b, r')
          (by simpa [Tape.read] using he)
        have hcost := TapeToStacks.readCost_le (t.right.drop 1)
        refine ⟨time + readCost (t.right.drop 1) + 1 + 1 + 1, r', by omega,
          .next hchoose (.next (q' := .writeHigh q' false (high a)) (r' := r₂) ?_
            (.next (q' := .read q' false) (r' := r₃) ?_ hread))⟩
        · simp [StackProgram.step, core, hc, r₂]
        · simp [StackProgram.step, core, sideRegister, r₃, r₂]
      | left =>
        let r₂ := set r₁ rt (low a :: r₁ rt)
        let r₃ := set r₂ rt (high a :: r₂ rt)
        have hrt₃ : r₃ rt = symbols (a :: t.right.drop 1) := by
          simp [r₃, r₂, hrt₁, symbols]
        have hlt₃ : r₃ (sideRegister lt rt true) = symbols t.left := by
          simp [r₃, r₂, sideRegister, hlr, hlt₁]
        have htape : (t.write a).move .left =
            ⟨t.left.drop 1, t.left.headD .blank :: a :: t.right.drop 1⟩ := by
          rw [Tape.move_left_eq]; simp [Tape.write]
        rw [htape] at hnext
        obtain ⟨time, r', ht, he⟩ := ih cs.tail q'
          ⟨t.left.drop 1, t.left.headD .blank :: a :: t.right.drop 1⟩ hnext
          (set r₃ (sideRegister lt rt true) (symbols (t.left.drop 1)))
          (by simp [r₃, r₂, sideRegister, hcl, hcr, hch₁])
          (by simp [sideRegister])
          (by simp [sideRegister, Ne.symm hlr, hrt₃])
        have hread := exec_read M ch lt rt q' true t.left r₃ hlt₃ time (b, r')
          (by simpa [Tape.read] using he)
        have hcost := TapeToStacks.readCost_le t.left
        refine ⟨time + readCost t.left + 1 + 1 + 1, r', by omega,
          .next hchoose (.next (q' := .writeHigh q' true (high a)) (r' := r₂) ?_
            (.next (q' := .read q' true) (r' := r₃) ?_ hread))⟩
        · simp [StackProgram.step, core, hc, r₂]
        · simp [StackProgram.step, core, sideRegister, r₃, r₂]

/-- The simulation from the start of the program on an input tape. -/
theorem core_runs (M : NMachine) {k : Nat} (ch lt rt : Fin (k + 1))
    (hcl : ch ≠ lt) (hcr : ch ≠ rt) (hlr : lt ≠ rt)
    (fuel : Nat) (cs : List Bool) (input : List Bool) (b : Bool) (out : Tape)
    (hrun : runD M fuel cs M.start (Tape.ofInput input) = some (b, out)) (r : Registers k)
    (hch : r ch = cs) (hlt : r lt = []) (hrt : r rt = symbols (input.map Symbol.bit)) :
    ∃ time r', time ≤ 5 * fuel + 2 ∧
      Exec (core M ch lt rt) (core M ch lt rt).start r time (b, r') := by
  obtain ⟨time, r', ht, he⟩ := core_simulates M ch lt rt hcl hcr hlr fuel cs M.start
    (Tape.ofInput input) b out hrun
    (set r (sideRegister lt rt false) (symbols ((input.map Symbol.bit).drop 1)))
    (by simp [sideRegister, hcr, hch])
    (by simp [sideRegister, hlr, hlt, Tape.ofInput, symbols])
    (by simp [sideRegister, Tape.ofInput])
  have hread := exec_read M ch lt rt M.start false (input.map Symbol.bit) r
    (by simpa [sideRegister] using hrt) time (b, r')
    (by simpa [Tape.ofInput, Tape.read] using he)
  have hcost := TapeToStacks.readCost_le (input.map Symbol.bit)
  exact ⟨time + readCost (input.map Symbol.bit), r', by omega, hread⟩

end Complexity.NTM
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/NTM/Verifier.lean` (module `CobhamLean.Vendor.Complexity.NTM.Verifier`). Core-only source: compatibility preamble. 2 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/NTM/Verifier.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# From nondeterministic machines to verifiers

The verifier for a nondeterministic machine `M` decodes its input `pairWords x w`, writes
`x` on a simulated tape and simulates `M` on `x`, taking the `i`-th choice from the
certificate `w` and the choice `false` once `w` is exhausted. It accepts iff the simulated
run executes `halt true`.

No step counter is needed: if every choice list of length `p |x|` makes `M` halt, then the
simulated run halts within `p |x|` simulated steps, whatever the certificate.
-/

@[expose] public section

namespace Complexity.NTM

open StackProgram
open StackMachine (Registers set)

/-- Decode the pair, expand `x` into the right tape half, then simulate `M` with the
certificate (register 1) as choice register. -/
def verifierProgram (M : NMachine) :=
  StackProgram.seq StackPair.unpack (StackProgram.seq (StackWords.transfer (k := 6) 0 2)
    (StackProgram.seq (expand (k := 6) 2 3) (core M (k := 6) 1 4 3)))

def verifierEncoding (M : NMachine) :=
  StackPair.unpackEncoding.sum ((Encoding.fin 3).sum ((Encoding.fin 5).sum (labelEncoding M)))

def verifierStack (M : NMachine) : StackMachine.Machine :=
  compile (verifierProgram M) (verifierEncoding M)

/-- The verifier as a single-tape machine. -/
def verifierMachine (M : NMachine) : Machine := StackCompile.compile (verifierStack M)

/-- The time bound of the stack verifier for a machine whose paths all halt within
`bound`. -/
def verifierTime (bound : Nat → Nat) (n : Nat) : Nat := 9 * n + 14 + 5 * bound n

theorem verifier_stack_runs (M : NMachine) (bound : Nat → Nat)
    (hmono : ∀ n m, n ≤ m → bound n ≤ bound m)
    (htotal : ∀ x y : List Bool, ∃ b out, runD M (bound x.length) y M.start (Tape.ofInput x) =
      some (b, out))
    (word : List Bool) :
    ∃ time decision registers, time ≤ verifierTime bound word.length ∧
      StackMachine.runInput (verifierStack M) time word = some (decision, registers) ∧
      ∀ x y, word = pairWords x y →
        (decision = true ↔
          ∃ tape, runD M (bound x.length) y M.start (Tape.ofInput x) = some (true, tape)) := by
  obtain ⟨t, out, ht, he, hout⟩ := StackPair.unpack_runs word
  cases hp : StackPair.decodePair word with
  | none =>
    rw [hp] at he
    have hf := exec_seq_failure StackPair.unpack
      (StackProgram.seq (StackWords.transfer (k := 6) 0 2)
        (StackProgram.seq (expand (k := 6) 2 3) (core M (k := 6) 1 4 3)))
      he
    refine ⟨t, false, out, ?_, compile_exec (verifierEncoding M) hf, ?_⟩
    · unfold verifierTime; omega
    · intro x y hxy
      rw [hxy, StackPair.decodePair_pairWords] at hp
      cases hp
  | some pair =>
    obtain ⟨x, y⟩ := pair
    rw [hp] at he
    have hword : word = pairWords x y := (StackPair.decodePair_eq_some_iff word x y).mp hp
    have hlen : x.length ≤ word.length := by
      rw [hword, pairWords_length] <;> omega
    rw [hout x y hp] at he
    have htr := StackWords.exec_transfer (k := 6) 0 2 (by decide) (StackPair.unpacked x y)
    let r₁ := set (set (StackPair.unpacked x y) 0 []) 2
      ((StackPair.unpacked x y 0).reverse ++ StackPair.unpacked x y 2)
    have hr₁ : r₁ 2 = x.reverse := by
      simp [r₁, StackPair.unpacked, StackPair.input, StackPair.certificate]
    have hex := exec_expand (k := 6) 2 3 (by decide) x.reverse r₁ hr₁
    let r₂ := set (set r₁ 2 []) 3
      (TapeToStacks.symbols (x.reverse.reverse.map Symbol.bit) ++ r₁ 3)
    obtain ⟨b, final, hrun⟩ := htotal x y
    obtain ⟨time, r', htime, hcore⟩ := core_runs M (k := 6) 1 4 3 (by decide) (by decide)
      (by decide) (bound x.length) y x b final hrun r₂
      (by simp [r₂, r₁, StackPair.unpacked, StackPair.input, StackPair.certificate])
      (by simp [r₂, r₁, StackPair.unpacked, StackPair.input, StackPair.certificate])
      (by simp [r₂, r₁, StackPair.unpacked, StackPair.input, StackPair.certificate])
    have hall := exec_seq _ _ he (exec_seq _ _ htr (exec_seq _ _ hex hcore))
    refine ⟨_, b, r', ?_, compile_exec (verifierEncoding M) hall, ?_⟩
    · have hb := hmono _ _ hlen
      have hx : (StackPair.unpacked x y 0).length = x.length := by
        simp [StackPair.unpacked, StackPair.input]
      rw [hx]
      simp only [List.length_reverse]
      unfold verifierTime
      omega
    · intro x' y' hxy
      rw [hxy, StackPair.decodePair_pairWords] at hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
      constructor
      · intro hb
        subst hb
        exact ⟨final, hrun⟩
      · rintro ⟨tape, htape⟩
        rw [hrun] at htape
        exact (Prod.mk.inj (Option.some.inj htape)).1

theorem polynomialBound_verifierTime (c k : Nat) :
    PolynomialBound (verifierTime (powerBound c k)) := by
  have h := ((((PolynomialBound.constant 9).mul PolynomialBound.identity).add
    (PolynomialBound.constant 14)).add ((PolynomialBound.constant 5).mul
      (PolynomialBound.power c k)))
  exact h.weaken (fun n => by unfold verifierTime; exact Nat.le_refl _)

/-- The verifier of a nondeterministic polynomial-time machine runs in polynomial time and
accepts `pairWords x w` iff the run along `w`, padded by `false`, accepts. -/
theorem verifierMachine_spec (M : NMachine) (c k : Nat)
    (htotal : ∀ input : Word, ∀ choices : List Bool,
      choices.length = powerBound c k input.length →
        M.run choices M.start (Tape.ofInput input) ≠ none) :
    PolynomialTimeMachine (verifierMachine M) ∧
      ∀ x y, Accepts (verifierMachine M) (pairWords x y) ↔
        ∃ tape, M.run (padChoices (powerBound c k x.length) y) M.start (Tape.ofInput x) =
          some (true, tape) := by
  have htotal' : ∀ x y : List Bool, ∃ b out,
      runD M (powerBound c k x.length) y M.start (Tape.ofInput x) = some (b, out) := by
    intro x y
    rw [runD_eq_run]
    cases hr : M.run (padChoices (powerBound c k x.length) y) M.start (Tape.ofInput x) with
    | none => exact absurd hr (htotal x _ (padChoices_length _ _))
    | some result => exact ⟨result.1, result.2, rfl⟩
  have hruns := verifier_stack_runs M (powerBound c k) (fun n m h => powerBound_mono c k h)
    htotal'
  constructor
  · apply StackCompile.polynomialTimeMachine_of_stack (verifierStack M)
      (verifierTime (powerBound c k)) (polynomialBound_verifierTime c k)
    intro word
    obtain ⟨time, decision, registers, ht, hr, _⟩ := hruns word
    exact ⟨time, decision, registers, ht, hr⟩
  · intro x y
    obtain ⟨time, decision, registers, _, hr, hspec⟩ := hruns (pairWords x y)
    unfold verifierMachine
    rw [StackCompile.accepts_iff (verifierStack M) (pairWords x y)
      ⟨time, decision, registers, hr⟩]
    rw [← runD_eq_run]
    rw [← hspec x y rfl]
    constructor
    · rintro ⟨time', registers', hr'⟩
      have heq := StackMachine.run_deterministic (verifierStack M) _ hr hr'
      exact (Prod.mk.inj heq).1
    · intro hd
      subst hd
      exact ⟨time, registers, hr⟩

/-- Nondeterministic polynomial time is contained in NP (certificate form). -/
theorem inNP_of_nondeterministicPolyTime {L : Language} (h : NondeterministicPolyTime L) :
    InNP L := by
  obtain ⟨M, c, k, hM⟩ := h
  have htotal : ∀ input : Word, ∀ choices : List Bool,
      choices.length = powerBound c k input.length →
        M.run choices M.start (Tape.ofInput input) ≠ none := fun input => (hM input).1
  obtain ⟨hpoly, hacc⟩ := verifierMachine_spec M c k htotal
  refine ⟨verifierMachine M, c, k, hpoly, ?_⟩
  intro x
  rw [(hM x).2]
  constructor
  · rintro ⟨choices, tape, hrun⟩
    let p := powerBound c k x.length
    refine ⟨choices.take p, List.length_take_le _ _, (hacc x _).mpr ?_⟩
    by_cases hle : choices.length ≤ p
    · refine ⟨tape, ?_⟩
      rw [padChoices_eq, List.take_take, Nat.min_self, List.take_of_length_le hle]
      exact run_append M _ _ _ _ _ hrun
    · have hpad : padChoices p (choices.take p) = choices.take p := by
        rw [padChoices_eq, List.take_take, Nat.min_self, List.length_take]
        have : p - min p choices.length = 0 := by omega
        simp [this]
      rw [hpad]
      cases hr : M.run (choices.take p) M.start (Tape.ofInput x) with
      | none => exact absurd hr (htotal x _ (by simp [p] <;> omega))
      | some result =>
        have hall := run_append M (choices.take p) (choices.drop p) _ _ result hr
        rw [List.take_append_drop, hrun] at hall
        exact ⟨tape, hall.symm⟩
  · rintro ⟨w, _, haccept⟩
    obtain ⟨tape, hrun⟩ := (hacc x w).mp haccept
    exact ⟨_, tape, hrun⟩

end Complexity.NTM
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/NTM/Guess.lean` (module `CobhamLean.Vendor.Complexity.NTM.Guess`). Core-only source: compatibility preamble. 1 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/NTM/Guess.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# A small guessing machine

`guessMachine` overwrites every bit cell from the head rightwards with a guessed bit (one
choice per cell). At the first non-bit cell it turns around, walks back over the guessed
bits and halts, accepting, on the cell just left of them.

Started on a separator-delimited block of `m` bit cells, it executes exactly `2 * m + 1`
non-halting instructions, whatever the choices, and the guessed word is the first `m`
choices.
-/

@[expose] public section

namespace Complexity.NTM

def guessMachine : NMachine where
  states := 1
  start := 0
  code c q a :=
    if q = 0 then
      match a with
      | .bit _ => .step (.bit c) .right 0
      | _ => .step a .left 1
    else
      match a with
      | .bit _ => .step a .left 1
      | _ => .halt true

theorem guess_code_bit0 (c b : Bool) :
    guessMachine.code c 0 (.bit b) = .step (.bit c) .right 0 := rfl

theorem guess_code_sep0 (c : Bool) : guessMachine.code c 0 .sep = .step .sep .left 1 := rfl

theorem guess_code_bit1 (c b : Bool) :
    guessMachine.code c 1 (.bit b) = .step (.bit b) .left 1 := rfl

theorem guess_code_sep1 (c : Bool) : guessMachine.code c 1 .sep = .halt true := rfl

theorem guess_forward (R : List Symbol) : ∀ (tokens : List Bool) (acc : List Symbol)
    (gs : List Bool), gs.length = tokens.length →
    Steps guessMachine 0 ⟨acc, tokens.map Symbol.bit ++ R⟩ gs 0
      ⟨(gs.map Symbol.bit).reverse ++ acc, R⟩
  | [], acc, gs, h => by
    have hg : gs = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst hg
    exact .refl _ _
  | t :: ts, acc, gs, h => by
    cases gs with
    | nil => simp at h
    | cons g gs =>
      have hr := guess_forward R ts (.bit g :: acc) gs (by simpa using h)
      refine .step (a := .bit g) (d := .right) (q' := 0) (guess_code_bit0 g t) ?_
      simpa [Tape.write, Tape.move, List.reverse_cons, List.append_assoc] using hr

theorem guess_back (L : List Symbol) : ∀ (ys : List Bool) (h : Bool) (right : List Symbol)
    (cs : List Bool), cs.length = ys.length + 1 →
    Steps guessMachine 1 ⟨ys.map Symbol.bit ++ .sep :: L, .bit h :: right⟩ cs 1
      ⟨L, .sep :: (ys.reverse.map Symbol.bit ++ .bit h :: right)⟩
  | [], h, right, cs, hc => by
    match cs, hc with
    | [c], _ =>
      refine .step (a := .bit h) (d := .left) (q' := 1) (guess_code_bit1 c h) ?_
      simpa [Tape.write, Tape.move] using Steps.refl (N := guessMachine) 1
        ⟨L, .sep :: .bit h :: right⟩
  | y :: ys, h, right, cs, hc => by
    cases cs with
    | nil => simp at hc
    | cons c cs =>
      have hr := guess_back L ys y (.bit h :: right) cs (by simpa using hc)
      refine .step (a := .bit h) (d := .left) (q' := 1) (guess_code_bit1 c h) ?_
      simpa [Tape.write, Tape.move, List.reverse_cons, List.append_assoc] using hr

/-- The complete non-halting phase of the guessing machine on a block of `m` bit cells
delimited by separators. -/
theorem guess_phase (tokens : List Bool) (L R : List Symbol) (cs : List Bool)
    (hcs : cs.length = 2 * tokens.length + 1) :
    Steps guessMachine 0 ⟨.sep :: L, tokens.map Symbol.bit ++ .sep :: R⟩ cs 1
      ⟨L, .sep :: ((cs.take tokens.length).map Symbol.bit ++ .sep :: R)⟩ := by
  obtain ⟨gs, hgsdef⟩ : ∃ gs, cs.take tokens.length = gs := ⟨_, rfl⟩
  have hgs : gs.length = tokens.length := by rw [← hgsdef]; simp <;> omega
  obtain ⟨c, rest, hrest⟩ : ∃ c rest, cs.drop tokens.length = c :: rest := by
    cases h : cs.drop tokens.length with
    | nil =>
      have := congrArg List.length h
      simp at this; omega
    | cons c rest => exact ⟨c, rest, rfl⟩
  have hlen : rest.length = tokens.length := by
    have := congrArg List.length hrest
    simp at this; omega
  have hsplit : cs = gs ++ ([c] ++ rest) := by
    rw [← List.take_append_drop tokens.length cs, hrest, hgsdef]
    rfl
  rw [hgsdef, hsplit]
  refine (guess_forward (.sep :: R) tokens (.sep :: L) gs hgs).trans ?_
  refine Steps.trans (Steps.single (t := ⟨(gs.map Symbol.bit).reverse ++ .sep :: L, .sep :: R⟩)
    (guess_code_sep0 c)) ?_
  cases hrev : gs.reverse with
  | nil =>
    have hg : gs = [] := List.reverse_eq_nil_iff.mp hrev
    subst hg
    have hr : rest = [] := List.length_eq_zero_iff.mp (by rw [hlen, ← hgs]; rfl)
    subst hr
    simpa [Tape.write, Tape.move] using Steps.refl (N := guessMachine) 1 ⟨L, .sep :: .sep :: R⟩
  | cons g ys =>
    have hg : gs = ys.reverse ++ [g] := by
      rw [← List.reverse_reverse gs, hrev]; simp
    have hmap : (gs.map Symbol.bit).reverse = .bit g :: ys.map Symbol.bit := by
      rw [← List.map_reverse, hrev]; rfl
    have hb := guess_back L ys g (.sep :: R) rest (by
      have := congrArg List.length hg
      simp at this; omega)
    rw [hmap]
    rw [hg]
    simpa [Tape.write, Tape.move, List.append_assoc] using hb

theorem guess_halt (c : Bool) (t : Tape) (ht : t.read = .sep) :
    guessMachine.code c 1 t.read = .halt true := by
  rw [ht]; rfl

end Complexity.NTM
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/NTM/Checker.lean` (module `CobhamLean.Vendor.Complexity.NTM.Checker`). Core-only source: compatibility preamble. 4 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/NTM/Checker.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Checking a guessed certificate on Boolean stacks

The nondeterministic machine for a language in NP guesses a word `g` in register 0 (and
keeps the instance `x` in register 1). The certificate is the word `decodeW g`: the bit
pairs `true v` of `g` before the first pair starting with `false`, each giving the bit `v`.
Every certificate of length at most `|g| / 2` arises in this way.

The stack program `checkerProgram V` decodes the certificate `w`, builds the tape contents
`pairWords x w` and simulates the deterministic verifier `V` on it, halting with the
verifier's decision.
-/

@[expose] public section

namespace Complexity.NTM

open StackProgram
open StackMachine (Registers set branch)
open TapeToStacks (symbols)

/-! ## Certificates encoded by bit pairs -/

/-- The certificate encoded by a guessed word. -/
def decodeW : List Bool → List Bool
  | true :: v :: rest => v :: decodeW rest
  | _ => []

/-- The canonical encoding of a certificate. -/
def encodeW : List Bool → List Bool
  | [] => []
  | v :: w => true :: v :: encodeW w

@[simp] theorem encodeW_length (w : List Bool) : (encodeW w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons v w ih => simp [encodeW, ih] <;> omega

theorem decodeW_replicate_false (n : Nat) : decodeW (List.replicate n false) = [] := by
  cases n <;> rfl

theorem decodeW_encodeW (w : List Bool) (n : Nat) :
    decodeW (encodeW w ++ List.replicate n false) = w := by
  induction w with
  | nil => simpa [encodeW] using decodeW_replicate_false n
  | cons v w ih => simp [encodeW, decodeW, ih]

theorem decodeW_length (g : List Bool) : 2 * (decodeW g).length ≤ g.length := by
  match g with
  | [] => simp [decodeW]
  | [b] => cases b <;> simp [decodeW]
  | false :: _ :: rest => simp [decodeW]
  | true :: v :: rest =>
    have := decodeW_length rest
    simp only [decodeW, List.length_cons]
    omega

/-- A guessed word of length `2 * p` for every certificate of length at most `p`. -/
theorem exists_guess (w : List Bool) (p : Nat) (hw : w.length ≤ p) :
    ∃ g : List Bool, g.length = 2 * p ∧ decodeW g = w :=
  ⟨encodeW w ++ List.replicate (2 * p - 2 * w.length) false,
    by simp <;> omega, decodeW_encodeW w _⟩

/-! ## Decoding on stacks -/

def decode {k : Nat} (src dst : Fin (k + 1)) : Program k (Fin 5) where
  start := 0
  code q := if q = 0 then .pop src 1 1 2
    else if q = 1 then .halt true
    else if q = 2 then .pop src 1 3 4
    else if q = 3 then .push dst false 0
    else .push dst true 0

theorem set_set_same_value {k : Nat} (r : Registers k) (src dst : Fin (k + 1)) (hne : src ≠ dst)
    (xs : List Bool) : set (set r src xs) dst (r dst) = set r src xs := by
  have h : (set r src xs) dst = r dst := by simp [Ne.symm hne]
  rw [← h, StackWords.set_unchanged]

theorem exec_decode {k : Nat} (src dst : Fin (k + 1)) (hne : src ≠ dst) :
    ∀ (g : List Bool) (r : Registers k), r src = g →
      ∃ rest time, time ≤ 2 * g.length + 3 ∧
        Exec (decode src dst) 0 r time
          (true, set (set r src rest) dst ((decodeW g).reverse ++ r dst))
  | [], r, hr => by
    refine ⟨[], 2, by omega, ?_⟩
    simp only [decodeW, List.reverse_nil, List.nil_append, set_set_same_value r src dst hne]
    exact .next (q' := 1) (r' := set r src [])
      (by simp [StackProgram.step, decode, hr, branch])
      (.halt (by simp [StackProgram.step, decode]))
  | false :: rest, r, hr => by
    refine ⟨rest, 2, by omega, ?_⟩
    simp only [decodeW, List.reverse_nil, List.nil_append, set_set_same_value r src dst hne]
    exact .next (q' := 1) (r' := set r src rest)
      (by simp [StackProgram.step, decode, hr, branch])
      (.halt (by simp [StackProgram.step, decode]))
  | [true], r, hr => by
    refine ⟨[], 3, by simp, ?_⟩
    simp only [decodeW, List.reverse_nil, List.nil_append, set_set_same_value r src dst hne]
    refine .next (q' := 2) (r' := set r src []) (by simp [StackProgram.step, decode, hr, branch]) ?_
    refine .next (q' := 1) (r' := set r src []) ?_ (.halt (by simp [StackProgram.step, decode]))
    simp [StackProgram.step, decode, branch, StackWords.set_overwrite]
  | true :: v :: rest, r, hr => by
    let r' := set (set r src rest) dst (v :: r dst)
    obtain ⟨rest', time, ht, he⟩ := exec_decode src dst hne rest r' (by simp [r', hne])
    refine ⟨rest', time + 1 + 1 + 1, by simp <;> omega, ?_⟩
    have hout : set (set r' src rest') dst ((decodeW rest).reverse ++ r' dst) =
        set (set r src rest') dst ((decodeW (true :: v :: rest)).reverse ++ r dst) := by
      funext j
      by_cases hj : j = dst
      · subst j; simp [r', decodeW]
      · by_cases hs : j = src
        · subst j; simp [hj]
        · simp [r', StackMachine.set, hj, hs]
    rw [← hout]
    refine .next (q' := 2) (r' := set r src (v :: rest))
      (by simp [StackProgram.step, decode, hr, branch]) ?_
    refine .next (q' := if v then 4 else 3) (r' := set r src rest) ?_ ?_
    · cases v <;> simp [StackProgram.step, decode, branch, StackWords.set_overwrite]
    refine .next (q' := 0) (r' := r') ?_ he
    cases v <;> simp [StackProgram.step, decode, r', Ne.symm hne]

/-! ## The checker -/

/-- Decode the certificate (register 3), build `(pairWords x w).reverse` in register 6,
expand it into the right tape half (register 7) and simulate `V` (choices in register 8,
left tape half in register 9). -/
def checkerProgram (V : Machine) :=
  StackProgram.seq (decode (k := 9) 0 2)
  (StackProgram.seq (StackWords.transfer (k := 9) 2 3)
  (StackProgram.seq (StackWords.length (k := 9) 1 6 5)
  (StackProgram.seq (StackProgram.push (k := 9) 6 false)
  (StackProgram.seq (StackWords.transfer (k := 9) 1 6)
  (StackProgram.seq (StackWords.transfer (k := 9) 3 6)
  (StackProgram.seq (expand (k := 9) 6 7)
  (core (lift V) (k := 9) 8 9 7)))))))

def checkerEncoding (V : Machine) :=
  (Encoding.fin 4).sum ((Encoding.fin 3).sum (StackWords.copyMapEncoding.sum
    (Encoding.bool.sum ((Encoding.fin 3).sum ((Encoding.fin 3).sum ((Encoding.fin 5).sum
      (labelEncoding (lift V))))))))

def checkerMachine (V : Machine) : StackMachine.Machine :=
  compile (checkerProgram V) (checkerEncoding V)

/-- A bound on the checker's instruction count. -/
def checkTime (guessLength inputLength verifierTime : Nat) : Nat :=
  10 * guessLength + 15 * inputLength + 30 + 5 * verifierTime

theorem pairWords_reverse (x w : List Bool) :
    (w.reverse ++ (x.reverse ++ false :: List.replicate x.length true)).reverse =
      pairWords x w := by
  simp [pairWords, List.reverse_append, List.reverse_replicate, List.append_assoc]

theorem checker_exec (V : Machine) (g x : List Bool) (r : Registers 9)
    (h0 : r 0 = g) (h1 : r 1 = x) (hj : ∀ j : Fin 10, 2 ≤ j.val → r j = [])
    (T : Nat) (d : Bool) (tape : Tape)
    (hV : runInput V T (pairWords x (decodeW g)) = some (d, tape)) :
    ∃ time r', time ≤ checkTime g.length x.length T ∧
      Exec (checkerProgram V) (checkerProgram V).start r time (d, r') := by
  have h2 : r 2 = [] := hj 2 (by decide)
  have h3 : r 3 = [] := hj 3 (by decide)
  have h5 : r 5 = [] := hj 5 (by decide)
  have h6 : r 6 = [] := hj 6 (by decide)
  have h7 : r 7 = [] := hj 7 (by decide)
  have h8 : r 8 = [] := hj 8 (by decide)
  have h9 : r 9 = [] := hj 9 (by decide)
  let w := decodeW g
  have hw : 2 * w.length ≤ g.length := decodeW_length g
  obtain ⟨rest, tdec, htdec, hdec⟩ := exec_decode (k := 9) 0 2 (by decide) g r h0
  let rA := set (set r 0 rest) 2 (w.reverse ++ r 2)
  have hA2 : rA 2 = w.reverse := by simp [rA, h2, w]
  have htr1 := StackWords.exec_transfer (k := 9) 2 3 (by decide) rA
  let rB := set (set rA 2 []) 3 ((rA 2).reverse ++ rA 3)
  have hB1 : rB 1 = x := by simp [rB, rA, h1]
  have hB5 : rB 5 = [] := by simp [rB, rA, h5]
  have hB3 : rB 3 = w := by simp [rB, rA, h2, h3, w]
  have hlen := StackWords.exec_length (k := 9) 1 6 5 (by decide) (by decide) (by decide) rB hB5
  let rC := set rB 6 (List.replicate (rB 1).length true)
  have hpush := StackProgram.exec_push (k := 9) 6 false rC
  let rD := set rC 6 (false :: rC 6)
  have htr2 := StackWords.exec_transfer (k := 9) 1 6 (by decide) rD
  let rE := set (set rD 1 []) 6 ((rD 1).reverse ++ rD 6)
  have htr3 := StackWords.exec_transfer (k := 9) 3 6 (by decide) rE
  let rF := set (set rE 3 []) 6 ((rE 3).reverse ++ rE 6)
  have hF6 : rF 6 = w.reverse ++ (x.reverse ++ false :: List.replicate x.length true) := by
    simp [rF, rE, rD, rC, hB1, hB3]
  have hex := exec_expand (k := 9) 6 7 (by decide) (rF 6) rF rfl
  let rG := set (set rF 6 []) 7 (symbols ((rF 6).reverse.map Symbol.bit) ++ rF 7)
  have hG7 : rG 7 = symbols ((pairWords x w).map Symbol.bit) := by
    have h7' : rF 7 = [] := by simp [rF, rE, rD, rC, rB, rA, h7]
    simp only [rG, StackMachine.set_same, h7', List.append_nil]
    rw [hF6, pairWords_reverse]
  have hG8 : rG 8 = [] := by simp [rG, rF, rE, rD, rC, rB, rA, h8]
  have hG9 : rG 9 = [] := by simp [rG, rF, rE, rD, rC, rB, rA, h9]
  have hrun : runD (lift V) T [] (lift V).start (Tape.ofInput (pairWords x w)) =
      some (d, tape) := by
    exact (runD_lift V T [] V.start _).trans hV
  obtain ⟨tcore, r', htcore, hcore⟩ := core_runs (lift V) (k := 9) 8 9 7 (by decide)
    (by decide) (by decide) T [] (pairWords x w) d tape hrun rG hG8 hG9 hG7
  have hall := exec_seq _ _ hdec (exec_seq _ _ htr1 (exec_seq _ _ hlen (exec_seq _ _ hpush
    (exec_seq _ _ htr2 (exec_seq _ _ htr3 (exec_seq _ _ hex hcore))))))
  refine ⟨_, r', ?_, hall⟩
  have e1 : (rA 2).length = w.length := by simp [hA2]
  have e2 : (rB 6).length = 0 := by simp [rB, rA, h6]
  have e3 : (rB 1).length = x.length := by simp [hB1]
  have e4 : (rD 1).length = x.length := by simp [rD, rC, hB1]
  have e5 : (rE 3).length = w.length := by simp [rE, rD, rC, hB3]
  have e6 : (rF 6).length = w.length + x.length + 1 + x.length := by simp [hF6] <;> omega
  rw [e1, e2, e3, e4, e5, e6]
  unfold checkTime
  omega

/-- The compiled checker runs within `checkTime` and halts with the verifier's decision. -/
theorem checker_runs (V : Machine) (g x : List Bool) (r : Registers 9)
    (h0 : r 0 = g) (h1 : r 1 = x) (hj : ∀ j : Fin 10, 2 ≤ j.val → r j = [])
    (T : Nat) (d : Bool) (tape : Tape)
    (hV : runInput V T (pairWords x (decodeW g)) = some (d, tape)) :
    ∃ time, ∃ r' : Registers 9, time ≤ checkTime g.length x.length T ∧
      StackMachine.run (checkerMachine V) time ⟨(checkerMachine V).start, r⟩ =
        some (d, r') := by
  obtain ⟨time, r', ht, he⟩ := checker_exec V g x r h0 h1 hj T d tape hV
  exact ⟨time, r', ht, compile_exec (checkerEncoding V) he⟩

end Complexity.NTM
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/NTM/ClockProgram.lean` (module `CobhamLean.Vendor.Complexity.NTM.ClockProgram`). Core-only source: compatibility preamble. 1 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/NTM/ClockProgram.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# A unary clock on Boolean stacks

A ten-register stack program that, on input `x`, leaves the unary numeral
`powerBound (2 * c) k |x|` in register 0 and `x` in register 1, all other registers
being empty. It is written in the command language of `StackTableauProgram`, whose
execution judgment counts every primitive stack instruction.
-/

@[expose] public section

namespace Complexity.NTM

open StackTableauProgram (Command Exec)
open StackMachine (Registers set)

/-- Multiply register 4 by register 2, `i` times (register 5 is the product, 6 the loop
counter and 3 the scratch register). -/
def powLoop : Nat → Command 9
  | 0 => .stop true
  | i + 1 => .seq (.seq (.multiply 4 2 5 6 3) (.copy 5 4 3)) (powLoop i)

/-- A bound on the cost of one multiplication round when all registers involved have
length at most `B`. -/
def iterCost (B : Nat) : Nat := 5 * (B * B) + 20 * B + 20

theorem exec_powLoop (n : Nat) : ∀ (i a : Nat) (r : Registers 9) (B : Nat),
    r 2 = List.replicate (n + 1) true → r 3 = [] → r 4 = List.replicate a true → r 6 = [] →
    (r 5).length ≤ B → a * (n + 1) ^ i + n + 1 ≤ B →
    ∃ time r', time ≤ i * iterCost B + 1 ∧ Exec (powLoop i) r time (true, r') ∧
      r' 4 = List.replicate (a * (n + 1) ^ i) true ∧ (r' 5).length ≤ B ∧
      ∀ j, j ≠ 4 → j ≠ 5 → r' j = r j
  | 0, a, r, B, _, _, h4, _, h5, _ =>
    ⟨1, r, by omega, Exec.stop true r, by simpa using h4, h5, fun _ _ _ => rfl⟩
  | i + 1, a, r, B, h2, h3, h4, h6, h5, hB => by
    have hmul := Exec.multiply (k := 9) (src := 4) (factor := 2) (dst := 5) (counter := 6)
      (scratch := 3) (r := r) (m := n + 1) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) h3 h2
    let r₁ := set (set r 6 []) 5 (List.replicate ((n + 1) * (r 4).length) true)
    have hcopy := Exec.copy (k := 9) (src := 5) (dst := 4) (scratch := 3) (r := r₁)
      (by decide) (by decide) (by decide) (by simp [r₁, h3])
    let r₂ := set r₁ 4 (r₁ 5)
    have hpow : (n + 1) * a * (n + 1) ^ i = a * (n + 1) ^ (i + 1) := by
      simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_assoc]
    have hone : 1 ≤ (n + 1) ^ i := Nat.pos_of_ne_zero (by simp)
    have ha : a ≤ (n + 1) * a * (n + 1) ^ i := by
      have h1 : a ≤ (n + 1) * a := by
        have := Nat.mul_le_mul_right a (show 1 ≤ n + 1 by omega)
        simpa using this
      have h2 := Nat.mul_le_mul h1 hone
      simpa using h2
    have hna : (n + 1) * a ≤ (n + 1) * a * (n + 1) ^ i := by
      simpa using Nat.mul_le_mul (Nat.le_refl ((n + 1) * a)) hone
    have hlen4 : (r 4).length = a := by simp [h4]
    obtain ⟨time, r', ht, he, h4', h5', hframe⟩ := exec_powLoop n i ((n + 1) * a) r₂ B
      (by simp [r₂, r₁, h2]) (by simp [r₂, r₁, h3]) (by simp [r₂, r₁, hlen4])
      (by simp [r₂, r₁]) (by simp [r₂, r₁, hlen4] <;> omega) (by omega)
    refine ⟨_, r', ?_, Exec.seq (Exec.seq hmul hcopy) he, ?_, h5', ?_⟩
    · have hm : (n + 1) * (5 * (r 4).length + 5) ≤ B * (5 * B + 5) := by
        rw [hlen4]
        exact Nat.mul_le_mul (by omega) (by omega)
      have hBB : B * (5 * B + 5) = 5 * (B * B) + 5 * B := by
        rw [Nat.mul_add, Nat.mul_comm B (5 * B), Nat.mul_assoc]
        omega
      have hc : (r₁ 4).length + 5 * (r₁ 5).length + 6 ≤ 6 * B + 6 := by
        simp [r₁, hlen4]
        omega
      have hi : i * iterCost B + iterCost B = (i + 1) * iterCost B := by
        rw [Nat.add_mul, Nat.one_mul]
      have hic : iterCost B = 5 * (B * B) + 20 * B + 20 := rfl
      simp only [h6, List.length_nil] at hm hc ⊢
      omega
    · rw [h4', hpow]
    · intro j hj4 hj5
      rw [hframe j hj4 hj5]
      by_cases hj6 : j = 6
      · subst j; simp [r₂, r₁, h6]
      · simp [r₂, r₁, StackMachine.set, hj4, hj5, hj6]

/-- The clock program. -/
def clockCommand (c k : Nat) : Command 9 :=
  .seq (.length 0 2 3) (.seq (.push 2 true) (.seq (StackTableauEmitterCompile.pushTrue 4 (2 * c))
    (.seq (powLoop k) (.seq (.copy 0 1 3) (.seq (.copy 4 0 3)
      (.seq (.clear 2) (.seq (.clear 4) (.clear 5))))))))

def clockMachine (c k : Nat) : StackMachine.Machine :=
  StackTableauProgram.machine (clockCommand c k)

/-- The length of the clock. -/
def clockLength (c k n : Nat) : Nat := powerBound (2 * c) k n

def clockBound (c k n : Nat) : Nat := clockLength c k n + n + 1

def clockTime (c k n : Nat) : Nat :=
  k * iterCost (clockBound c k n) + 20 * clockBound c k n + 4 * c + 40

/-- The final registers of the clock. -/
def ClockResult (c k : Nat) (x : List Bool) (R : Registers 9) : Prop :=
  R 0 = List.replicate (clockLength c k x.length) true ∧ R 1 = x ∧
    ∀ j : Fin 10, 2 ≤ j.val → R j = []

theorem exec_clock (c k : Nat) (x : List Bool) :
    ∃ time R, time ≤ clockTime c k x.length ∧
      Exec (clockCommand c k) (fun j => if j = 0 then x else []) time (true, R) ∧
      ClockResult c k x R := by
  let r₀ : Registers 9 := fun j => if j = 0 then x else []
  have hlength := Exec.length (k := 9) (src := 0) (dst := 2) (scratch := 3) (r := r₀)
    (by decide) (by decide) (by decide) (by simp [r₀])
  let r₁ := set r₀ 2 (List.replicate (r₀ 0).length true)
  have hpush := Exec.push (k := 9) 2 true r₁
  let r₂ := set r₁ 2 (true :: r₁ 2)
  have hconst := StackTableauEmitterCompile.exec_pushTrue (k := 9) 4 (2 * c) r₂
  let r₃ := set r₂ 4 (List.replicate (2 * c) true ++ r₂ 4)
  have h0 : r₀ 0 = x := by simp [r₀]
  have hr₃2 : r₃ 2 = List.replicate (x.length + 1) true := by
    simp [r₃, r₂, r₁, h0, List.replicate_succ]
  have hr₃4 : r₃ 4 = List.replicate (2 * c) true := by simp [r₃, r₂, r₁, r₀]
  have hpowEq : 2 * c * (x.length + 1) ^ k = clockLength c k x.length := by
    simp [clockLength, powerBound_eq]
  obtain ⟨tpow, r₄, htpow, hpowExec, h44, h45, hframe⟩ :=
    exec_powLoop x.length k (2 * c) r₃ (clockBound c k x.length) hr₃2
      (by simp [r₃, r₂, r₁, r₀]) hr₃4 (by simp [r₃, r₂, r₁, r₀])
      (by simp [r₃, r₂, r₁, r₀])
      (by rw [hpowEq]; simp [clockBound])
  rw [hpowEq] at h44
  have hr₄ : ∀ j, j ≠ 4 → j ≠ 5 → r₄ j = r₃ j := hframe
  have hcopy1 := Exec.copy (k := 9) (src := 0) (dst := 1) (scratch := 3) (r := r₄)
    (by decide) (by decide) (by decide)
    (by rw [hr₄ 3 (by decide) (by decide)]; simp [r₃, r₂, r₁, r₀])
  let r₅ := set r₄ 1 (r₄ 0)
  have hcopy2 := Exec.copy (k := 9) (src := 4) (dst := 0) (scratch := 3) (r := r₅)
    (by decide) (by decide) (by decide)
    (by simp [r₅]; rw [hr₄ 3 (by decide) (by decide)]; simp [r₃, r₂, r₁, r₀])
  let r₆ := set r₅ 0 (r₅ 4)
  have hclear2 := Exec.clear (k := 9) 2 r₆
  let r₇ := set r₆ 2 []
  have hclear4 := Exec.clear (k := 9) 4 r₇
  let r₈ := set r₇ 4 []
  have hclear5 := Exec.clear (k := 9) 5 r₈
  let r₉ := set r₈ 5 []
  have hall := Exec.seq hlength (Exec.seq hpush (Exec.seq hconst (Exec.seq hpowExec
    (Exec.seq hcopy1 (Exec.seq hcopy2 (Exec.seq hclear2 (Exec.seq hclear4 hclear5)))))))
  have hr₄0 : r₄ 0 = x := by rw [hr₄ 0 (by decide) (by decide)]; simp [r₃, r₂, r₁, r₀]
  have hr₄1 : r₄ 1 = [] := by
    rw [hr₄ 1 (by decide) (by decide)]; simp [r₃, r₂, r₁, r₀]
  have hr₄2 : r₄ 2 = List.replicate (x.length + 1) true := by
    rw [hr₄ 2 (by decide) (by decide)]; exact hr₃2
  refine ⟨_, r₉, ?_, hall, ?_, ?_, ?_⟩
  · have hL : clockBound c k x.length = clockLength c k x.length + x.length + 1 := rfl
    have e1 : (r₀ 2).length = 0 := by simp [r₀]
    have e2 : (r₀ 0).length = x.length := by simp [h0]
    have e3 : (r₄ 1).length = 0 := by simp [hr₄1]
    have e4 : (r₄ 0).length = x.length := by simp [hr₄0]
    have e5 : (r₅ 0).length = x.length := by simp [r₅, hr₄0]
    have e6 : (r₅ 4).length = clockLength c k x.length := by simp [r₅, h44]
    have e7 : (r₆ 2).length = x.length + 1 := by simp [r₆, r₅, hr₄2]
    have e8 : (r₇ 4).length = clockLength c k x.length := by simp [r₇, r₆, r₅, h44]
    have e9 : (r₈ 5).length = (r₄ 5).length := by simp [r₈, r₇, r₆, r₅]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
    unfold clockTime
    omega
  · simp [r₉, r₈, r₇, r₆, r₅, h44]
  · simp [r₉, r₈, r₇, r₆, r₅, hr₄0]
  · intro j hj
    by_cases h2 : j = 2
    · subst j; simp [r₉, r₈, r₇]
    by_cases h4 : j = 4
    · subst j; simp [r₉, r₈]
    by_cases h5 : j = 5
    · subst j; simp [r₉]
    have hj0 : j ≠ 0 := fun h => by subst h; simp at hj
    have hj1 : j ≠ 1 := fun h => by subst h; simp at hj
    simp only [r₉, r₈, r₇, r₆, r₅, StackMachine.set, h2, h4, h5, hj0, hj1, ite_false]
    rw [hr₄ j h4 h5]
    simp [r₃, r₂, r₁, r₀, StackMachine.set, h2, h4, hj0]

theorem clock_runs (c k : Nat) (x : List Bool) :
    ∃ time, ∃ R : Registers 9, time ≤ clockTime c k x.length ∧
      StackMachine.runInput (clockMachine c k) time x = some (true, R) ∧
      ClockResult c k x R := by
  obtain ⟨time, R, ht, he, hR⟩ := exec_clock c k x
  exact ⟨time, R, ht, he.machine_run, hR⟩

theorem polynomialBound_clockLength (c k : Nat) : PolynomialBound (clockLength c k) :=
  PolynomialBound.power (2 * c) k

theorem polynomialBound_clockBound (c k : Nat) : PolynomialBound (clockBound c k) :=
  ((polynomialBound_clockLength c k).add PolynomialBound.identity).add
    (PolynomialBound.constant 1)

theorem polynomialBound_clockTime (c k : Nat) : PolynomialBound (clockTime c k) := by
  have hB := polynomialBound_clockBound c k
  have hiter : PolynomialBound (fun n => iterCost (clockBound c k n)) :=
    ((((PolynomialBound.constant 5).mul (hB.mul hB)).add
      ((PolynomialBound.constant 20).mul hB)).add (PolynomialBound.constant 20))
  exact ((((PolynomialBound.constant k).mul hiter).add
    ((PolynomialBound.constant 20).mul hB)).add (PolynomialBound.constant (4 * c))).add
      (PolynomialBound.constant 40)

end Complexity.NTM
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/NTM/CompileTape.lean` (module `CobhamLean.Vendor.Complexity.NTM.CompileTape`). 2 standalone occurrence(s) of ['stacks', 'variables'] written with guillemets. Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/NTM/CompileTape.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Compiled stack machines with their complete final tape

`StackSimulation.controller_simulates` records only the decision and the output of the
compiled controller. Composing a compiled machine with a further tape machine requires the
complete final tape: it is the home-tape encoding of the final registers, with the head moved
one cell right. The proof is the one of `controller_simulates`, with this stronger
postcondition.
-/

@[expose] public section

namespace Complexity.NTM

open StackCompiler StackSimulation

/-- The decision agrees and the final tape represents all final registers. -/
def TapeMatches {«stacks» : Nat} (source : Bool × StackMachine.Registers «stacks»)
    (target : Bool × Tape) : Prop :=
  target.1 = source.1 ∧
    ((StackEncoding.homeTape source.2).move .right).Equivalent target.2

/-- Full bounded simulation of the finite stack controller, retaining the final tape. -/
theorem controller_simulates_tape (M : StackMachine.Machine) (fuel : Nat)
    (c : StackMachine.Config M) (result : Bool × StackMachine.Registers M.stacks)
    (hrun : StackMachine.run M fuel c = some result) (capacity : Nat)
    (hroom : Room c.registers fuel capacity) (actual : Tape)
    (hi : (StackEncoding.homeTape c.registers).Equivalent actual) :
    HaltsWithin (compiledController M) (fuel * instructionBudget M capacity)
      ((controlEncoding M).encode (.main c.state)) actual (TapeMatches result) := by
  induction fuel generalizing c actual with
  | zero => simp [StackMachine.run] at hrun
  | succ fuel ih =>
    have hlength := StackEncoding.encodeRegisters_length_le c.registers capacity hroom.bound
    have hcost : 4 * (StackEncoding.encodeRegisters c.registers).length + 13 ≤
        instructionBudget M capacity :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 4 hlength) 13
    cases hc : M.code c.state with
    | halt b =>
      have he : (b, c.registers) = result := by simpa [StackMachine.run, hc] using hrun
      rw [← he]
      have hh := controller_halt M c.state b hc (StackEncoding.homeTape c.registers)
        actual hi (by simp)
      have hh' := hh.post (fun out hout => show TapeMatches (b, c.registers) out from
        ⟨hout.1, hout.2⟩)
      apply hh'.mono
      rw [Nat.succ_mul fuel (instructionBudget M capacity)]
      omega
    | goto next =>
      simp only [StackMachine.run, hc] at hrun
      have hn := ih ⟨next, c.registers⟩ hrun hroom.next actual hi
      have hh := controller_goto M c.state next hc actual
        (by rw [← hi.read]; simp) (fuel * instructionBudget M capacity) _ hn
      apply hh.mono
      rw [Nat.succ_mul fuel (instructionBudget M capacity)]
      omega
    | push k b next =>
      simp only [StackMachine.run, hc] at hrun
      have hsplit := encodeRegisters_split_length c.registers k
      have hin : (regionTape (StackEncoding.before c.registers k)
          (StackEncoding.suffix c.registers k)).Equivalent actual := by
        rw [← homeTape_region]
        exact hi
      have hn : ∀ t, (regionTape (StackEncoding.before c.registers k)
          (.bit b :: StackEncoding.suffix c.registers k)).Equivalent t →
          HaltsWithin (compiledController M) (fuel * instructionBudget M capacity)
            ((controlEncoding M).encode (.main next)) t (TapeMatches result) := by
        intro t ht
        apply ih ⟨next, StackMachine.set c.registers k (b :: c.registers k)⟩
          hrun (hroom.push k b) t
        rw [homeTape_set_region]
        simpa only [List.map_cons, List.cons_append, StackEncoding.suffix] using ht
      have hh := controller_push M c.state next k b hc (StackEncoding.before c.registers k)
        (StackEncoding.before_length ..) (StackEncoding.suffix c.registers k)
        (StackEncoding.suffix_nonblank c.registers k) (StackEncoding.suffix_ne_nil c.registers k)
        actual hin (fuel * instructionBudget M capacity) _ hn
      apply hh.mono
      rw [Nat.succ_mul fuel (instructionBudget M capacity)]
      omega
    | peek k e z o =>
      simp only [StackMachine.run, hc] at hrun
      have hsplit := encodeRegisters_split_length c.registers k
      obtain ⟨head, rest, hs⟩ : ∃ head rest,
          StackEncoding.suffix c.registers k = head :: rest := by
        cases hs : StackEncoding.suffix c.registers k with
        | nil => exact False.elim (StackEncoding.suffix_ne_nil c.registers k hs)
        | cons a xs => exact ⟨a, xs, rfl⟩
      have hhhead : head ≠ .blank :=
        StackEncoding.suffix_nonblank c.registers k head (by simp [hs])
      have hb : readBranch head e z o = StackMachine.branch (c.registers k) e z o := by
        simpa [hs] using readBranch_suffix c.registers k e z o
      have hin : (regionTape (StackEncoding.before c.registers k) (head :: rest)).Equivalent actual := by
        rw [← hs, ← homeTape_region]
        exact hi
      have hn : ∀ t, (regionTape (StackEncoding.before c.registers k) (head :: rest)).Equivalent t →
          HaltsWithin (compiledController M) (fuel * instructionBudget M capacity)
            ((controlEncoding M).encode (.main (readBranch head e z o))) t (TapeMatches result) := by
        intro t ht
        rw [hb]
        apply ih ⟨StackMachine.branch (c.registers k) e z o, c.registers⟩ hrun hroom.next t
        rw [homeTape_region c.registers k, hs]
        exact ht
      have hh := controller_peek M c.state e z o k hc (StackEncoding.before c.registers k)
        (StackEncoding.before_length ..) head rest hhhead actual hin
        (fuel * instructionBudget M capacity) _ hn
      apply hh.mono
      rw [Nat.succ_mul fuel (instructionBudget M capacity)]
      omega
    | pop k e z o =>
      simp only [StackMachine.run, hc] at hrun
      have hsplit := encodeRegisters_split_length c.registers k
      cases hx : c.registers k with
      | nil =>
        have hset : StackMachine.set c.registers k [] = c.registers := by
          rw [← hx]
          exact set_current c.registers k
        have hr : StackMachine.run M fuel ⟨e, c.registers⟩ = some result := by
          simpa only [hx, StackMachine.branch, List.tail_nil, hset] using hrun
        obtain ⟨rest, htail⟩ := StackEncoding.tail_eq_cons c.registers k
        have hs : StackEncoding.suffix c.registers k = .sep :: rest := by
          simp [StackEncoding.suffix, hx, htail]
        have hin : (regionTape (StackEncoding.before c.registers k) (.sep :: rest)).Equivalent actual := by
          rw [← hs, ← homeTape_region]
          exact hi
        have hn : ∀ t, (regionTape (StackEncoding.before c.registers k) (.sep :: rest)).Equivalent t →
            HaltsWithin (compiledController M) (fuel * instructionBudget M capacity)
              ((controlEncoding M).encode (.main e)) t (TapeMatches result) := by
          intro t ht
          apply ih ⟨e, c.registers⟩ hr hroom.next t
          rw [homeTape_region c.registers k, hs]
          exact ht
        have hh := controller_pop_empty M c.state e z o k hc (StackEncoding.before c.registers k)
          (StackEncoding.before_length ..) rest actual hin (fuel * instructionBudget M capacity) _ hn
        apply hh.mono
        rw [Nat.succ_mul fuel (instructionBudget M capacity)]
        omega
      | cons b rest =>
        let remaining := rest.map Symbol.bit ++ StackEncoding.tail c.registers k
        have hs : StackEncoding.suffix c.registers k = .bit b :: remaining := by
          simp only [StackEncoding.suffix, hx, List.map_cons, List.cons_append, remaining]
        have hr : StackMachine.run M fuel
            ⟨if b then o else z, StackMachine.set c.registers k rest⟩ = some result := by
          cases b <;> simpa only [hx, StackMachine.branch, List.tail_cons, Bool.false_eq_true,
            ↓reduceIte] using hrun
        have hroom' : Room (StackMachine.set c.registers k rest) fuel capacity := by
          simpa only [hx, List.tail_cons] using hroom.pop k
        have hremaining : ∀ a ∈ remaining, a ≠ .blank := by
          intro a ha
          exact StackEncoding.suffix_nonblank c.registers k a (by simp [hs, ha])
        have hin : (regionTape (StackEncoding.before c.registers k) (.bit b :: remaining)).Equivalent actual := by
          rw [← hs, ← homeTape_region]
          exact hi
        have hn : ∀ t, (regionTape (StackEncoding.before c.registers k) remaining).Equivalent t →
            HaltsWithin (compiledController M) (fuel * instructionBudget M capacity)
              ((controlEncoding M).encode (.main (if b then o else z))) t (TapeMatches result) := by
          intro t ht
          apply ih ⟨if b then o else z, StackMachine.set c.registers k rest⟩ hr hroom' t
          rw [homeTape_set_region]
          exact ht
        have hh := controller_pop_bit M c.state e z o k hc (StackEncoding.before c.registers k)
          (StackEncoding.before_length ..) b remaining hremaining actual hin
          (fuel * instructionBudget M capacity) _ hn
        apply hh.mono
        have hslen : (StackEncoding.suffix c.registers k).length = remaining.length + 1 := by
          rw [hs]
          rfl
        rw [Nat.succ_mul fuel (instructionBudget M capacity)]
        omega

/-- The compiled machine (initialization and controller) on raw input, retaining the final
tape. -/
theorem compile_simulate_tape (S : StackMachine.Machine) (fuel : Nat) (input : Word)
    (result : Bool × StackMachine.Registers S.stacks)
    (hrun : StackMachine.runInput S fuel input = some result) :
    ∃ time tape, time ≤ StackCompile.budget S input.length fuel ∧
      runInput (StackCompile.compile S) time input = some (result.1, tape) ∧
      ((StackEncoding.homeTape result.2).move .right).Equivalent tape := by
  have hroom : Room (StackMachine.initial S input).registers fuel (input.length + fuel) := by
    intro k
    by_cases hk : k = 0 <;> simp [StackMachine.initial, hk]
  have hi : (StackEncoding.homeTape (StackMachine.initial S input).registers).Equivalent
      (StackInit.initialTape S.stacks input) := by
    rw [StackEncoding.homeTape_initial]
    exact Tape.Equivalent.refl _
  obtain ⟨time, ⟨decision, tape⟩, ht, hr, hp⟩ :=
    controller_simulates_tape S fuel (StackMachine.initial S input) result hrun
      (input.length + fuel) hroom (StackInit.initialTape S.stacks input) hi
  have hb : decision = result.1 := hp.1
  subst decision
  have hseq := sequence_run (StackInit.initMachine S.stacks) (compiledController S)
    (StackInit.initBudget S.stacks input.length) time
    (initial (StackInit.initMachine S.stacks) input) (StackInit.initialTape S.stacks input)
    (result.1, tape) (StackInit.initMachine_run S.stacks input)
    (by simp [StackInit.initialTape]) hr
  refine ⟨StackInit.initBudget S.stacks input.length + time, tape,
    Nat.add_le_add_left ht _, ?_, hp.2⟩
  exact hseq

end Complexity.NTM
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/NTM/Guesser.lean` (module `CobhamLean.Vendor.Complexity.NTM.Guesser`). 2 standalone occurrence(s) of ['stacks', 'variables'] written with guillemets. Core-only source: compatibility preamble. 5 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/NTM/Guesser.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# From verifiers to nondeterministic machines

For a verifier `V` with certificate bound `p = powerBound c k`, the nondeterministic
machine `guesser V c k` runs three phases on the tape, each entered from the accepting halt
of the previous one:

1. the compiled clock program writes `1^(2 p(|x|))` into register 0 and `x` into
   register 1 of the tape encoding of ten stack registers;
2. `guessMachine` overwrites the clock with `2 p(|x|)` guessed bits `g`, one choice each,
   and returns to the start of the register encoding;
3. the compiled controller of `checkerMachine V` (started directly on the register
   encoding) decodes the certificate `decodeW g`, which ranges over all words of length at
   most `p(|x|)`, and simulates `V` on `pairWords x (decodeW g)`.

The first and third phases are deterministic and the second takes `2 * 2 p(|x|) + 2`
instructions whatever the choices, so every computation path halts within a polynomial
bound.
-/

@[expose] public section

namespace Complexity.NTM

open StackMachine (Registers set)
open StackSimulation (compiledController instructionBudget)

/-- The clock as a single-tape machine. -/
def clockTape (c k : Nat) : Machine := StackCompile.compile (clockMachine c k)

/-- The checker's finite controller, started on encoded registers. -/
def checkerTape (V : Machine) : Machine := compiledController (checkerMachine V)

/-- The nondeterministic machine: clock, guess, check. -/
def guesser (V : Machine) (c k : Nat) : NMachine :=
  seq (lift (clockTape c k)) (seq guessMachine (lift (checkerTape V)))

/-! ## Bounds -/

def guesserCheckBound (c k cV kV n : Nat) : Nat :=
  checkTime (clockLength c k n) n (powerBound cV kV (2 * n + 1 + clockLength c k n))

def guesserCapacity (c k cV kV n : Nat) : Nat :=
  clockLength c k n + n + guesserCheckBound c k cV kV n

def guesserTail (V : Machine) (c k cV kV n : Nat) : Nat :=
  guesserCheckBound c k cV kV n *
    instructionBudget (checkerMachine V) (guesserCapacity c k cV kV n)

def guesserBound (V : Machine) (c k cV kV n : Nat) : Nat :=
  StackCompile.budget (clockMachine c k) n (clockTime c k n) + (2 * clockLength c k n + 2) +
    guesserTail V c k cV kV n

theorem polynomialBound_guesserCheckBound (c k cV kV : Nat) :
    PolynomialBound (guesserCheckBound c k cV kV) := by
  have hL := polynomialBound_clockLength c k
  have hin := ((PolynomialBound.constant 2).mul PolynomialBound.identity).add
    (PolynomialBound.constant 1) |>.add hL
  have hV := (PolynomialBound.power cV kV).comp hin
  have h := ((((PolynomialBound.constant 10).mul hL).add
    ((PolynomialBound.constant 15).mul PolynomialBound.identity)).add
      (PolynomialBound.constant 30)).add ((PolynomialBound.constant 5).mul hV)
  exact h.weaken (fun n => Nat.le_refl _)

theorem polynomialBound_guesserBound (V : Machine) (c k cV kV : Nat) :
    PolynomialBound (guesserBound V c k cV kV) := by
  have hL := polynomialBound_clockLength c k
  have hC := polynomialBound_guesserCheckBound c k cV kV
  have hcap : PolynomialBound (guesserCapacity c k cV kV) :=
    ((hL.add PolynomialBound.identity).add hC).weaken (fun n => Nat.le_refl _)
  have hib : PolynomialBound
      (fun n => instructionBudget (checkerMachine V) (guesserCapacity c k cV kV n)) :=
    (((PolynomialBound.constant 4).mul
      (((PolynomialBound.constant ((checkerMachine V).stacks + 1)).mul
        (hcap.add (PolynomialBound.constant 1))).add (PolynomialBound.constant 1))).add
          (PolynomialBound.constant 13)).weaken (fun n => Nat.le_refl _)
  have hbudget := StackCompile.polynomialBound_budget (clockMachine c k) (clockTime c k)
    (polynomialBound_clockTime c k)
  exact ((hbudget.add (((PolynomialBound.constant 2).mul hL).add
    (PolynomialBound.constant 2))).add (hC.mul hib)).weaken (fun n => Nat.le_refl _)

/-! ## The register encoding around register 0 -/

theorem homeTape_register_zero {«stacks» : Nat} (r : Registers «stacks») :
    ∃ rest : List Symbol,
      StackEncoding.homeTape r = ⟨[.blank], .sep :: ((r 0).map Symbol.bit ++ .sep :: rest)⟩ ∧
      ∀ g : List Bool, StackEncoding.homeTape (set r 0 g) =
        ⟨[.blank], .sep :: (g.map Symbol.bit ++ .sep :: rest)⟩ := by
  obtain ⟨rest, ht⟩ := StackEncoding.tail_eq_cons r 0
  have hb : StackEncoding.before r 0 = [] := by simp [StackEncoding.before]
  refine ⟨rest, ?_, ?_⟩
  · simp only [StackEncoding.homeTape]
    rw [StackEncoding.encodeRegisters_split r 0, hb]
    simp [StackEncoding.suffix, ht, StackCompiler.stackPrefix]
  · intro g
    simp only [StackEncoding.homeTape]
    rw [StackEncoding.encodeRegisters_set r 0 g, hb]
    simp [ht, StackCompiler.stackPrefix]

/-! ## The first two phases -/

theorem guesser_phases (V : Machine) (c k : Nat) (x : Word) :
    ∃ off : Nat,
      off ≤ StackCompile.budget (clockMachine c k) x.length (clockTime c k x.length) ∧
      ∃ R : Registers 9, ClockResult c k x R ∧
      ∀ cs : List Bool, cs.length = off + (2 * clockLength c k x.length + 2) →
        ∃ q' t', Steps (guesser V c k) (guesser V c k).start (Tape.ofInput x) cs q' t' ∧
          (q' = seqRight (lift (clockTape c k)) (seq guessMachine (lift (checkerTape V)))
            (seqRight guessMachine (lift (checkerTape V)) (lift (checkerTape V)).start) ∧
          (StackEncoding.homeTape
            (set R 0 ((cs.drop off).take (clockLength c k x.length)))).Equivalent t') := by
  obtain ⟨T₁, R₁, hT₁, hrun₁, hR₁⟩ := clock_runs c k x
  obtain ⟨time₁, t₁, htime₁, hD1, heq₁⟩ :=
    compile_simulate_tape (clockMachine c k) T₁ x (true, R₁) hrun₁
  obtain ⟨n₁, q₁, hn₁, hsteps₁, hhalt₁⟩ :=
    halt_steps (clockTape c k) time₁ (clockTape c k).start (Tape.ofInput x) true t₁ hD1
  have hbudget := StackCompile.budget_mono (clockMachine c k) x.length hT₁
  refine ⟨n₁ + 1, by omega, R₁, hR₁, ?_⟩
  intro cs hcs
  -- split the choices
  obtain ⟨c₁, B, hB⟩ : ∃ c₁ B, cs.drop n₁ = c₁ :: B := by
    cases h : cs.drop n₁ with
    | nil => have := congrArg List.length h; simp at this; omega
    | cons c₁ B => exact ⟨c₁, B, rfl⟩
  have hBlen : B.length = 2 * clockLength c k x.length + 2 := by
    have := congrArg List.length hB; simp at this; omega
  obtain ⟨c₂, hB2⟩ : ∃ c₂, B.drop (2 * clockLength c k x.length + 1) = [c₂] := by
    cases h : B.drop (2 * clockLength c k x.length + 1) with
    | nil => have := congrArg List.length h; simp at this; omega
    | cons c₂ rest =>
      have := congrArg List.length h
      simp at this
      have hr : rest = [] := List.length_eq_zero_iff.mp (by omega)
      exact ⟨c₂, by rw [hr]⟩
  have hcsplit :
      cs = cs.take n₁ ++ ([c₁] ++ (B.take (2 * clockLength c k x.length + 1) ++ [c₂])) := by
    rw [← hB2, List.take_append_drop, List.singleton_append, ← hB, List.take_append_drop]
  have hdrop : cs.drop (n₁ + 1) = B := by
    rw [← List.drop_drop, hB]; rfl
  -- phase 1: the clock
  have hlenA : (cs.take n₁).length = n₁ := by
    have := congrArg List.length hB
    simp at this
    simp
    omega
  have hA := (hsteps₁ (cs.take n₁) hlenA).seqLeft (B := seq guessMachine (lift (checkerTape V)))
  have hcont₁ := steps_continue (lift (clockTape c k)) (seq guessMachine (lift (checkerTape V)))
    c₁ q₁ t₁ hhalt₁
  -- phase 2: guessing on the canonical tape, transferred to the actual tape
  obtain ⟨rest, hhome, hhomeSet⟩ := homeTape_register_zero R₁
  have hR0 : R₁ 0 = List.replicate (clockLength c k x.length) true := hR₁.1
  let canonical : Tape :=
    ⟨[.sep, .blank],
      (List.replicate (clockLength c k x.length) true).map Symbol.bit ++ .sep :: rest⟩
  have hcanon : canonical.Equivalent (t₁.write t₁.read) := by
    have h1 : ((StackEncoding.homeTape R₁).move .right) = canonical := by
      rw [hhome, hR0]; rfl
    rw [← h1]
    exact heq₁.trans (write_read_equivalent t₁).symm
  have hG := guess_phase (List.replicate (clockLength c k x.length) true) [.blank] rest
    (B.take (2 * clockLength c k x.length + 1)) (by simp <;> omega)
  simp only [List.length_replicate] at hG
  obtain ⟨u', hGu, hequ⟩ := hG.equivalent (t₁.write t₁.read) hcanon
  have hu'read : u'.read = .sep := by rw [← hequ.read]; rfl
  have hcont₂ := steps_continue guessMachine (lift (checkerTape V)) c₂ 1 u'
    (guess_halt c₂ u' hu'read)
  have hBsteps := (hGu.seqLeft (B := lift (checkerTape V))).trans hcont₂
  have hall := hA.trans (hcont₁.trans (hBsteps.seqRight (A := lift (clockTape c k))))
  refine ⟨_, u'.write u'.read, ?_, rfl, ?_⟩
  · rw [hcsplit]
    exact hall
  · rw [hdrop, hhomeSet]
    have htake : (B.take (2 * clockLength c k x.length + 1)).take (clockLength c k x.length) =
        B.take (clockLength c k x.length) := by
      rw [List.take_take]; congr 1; omega
    rw [← htake]
    exact hequ.trans (write_read_equivalent u').symm

/-! ## The third phase -/

theorem checker_phase (V : Machine) (c k cV kV : Nat)
    (hV : ∀ u : Word, ∃ time decision tape, time ≤ powerBound cV kV u.length ∧
      runInput V time u = some (decision, tape))
    (x g : Word) (R : Registers 9) (hR : ClockResult c k x R)
    (hg : g.length = clockLength c k x.length) (t : Tape)
    (ht : (StackEncoding.homeTape (set R 0 g)).Equivalent t) :
    ∃ time res, time ≤ guesserTail V c k cV kV x.length ∧
      Complexity.run (checkerTape V) time ⟨(checkerTape V).start, t⟩ = some res ∧
      (res.1 = true ↔ Accepts V (pairWords x (decodeW g))) := by
  let u := pairWords x (decodeW g)
  obtain ⟨T, d, tape, hT, hVu⟩ := hV u
  have hdec := decodeW_length g
  have hu : u.length ≤ 2 * x.length + 1 + clockLength c k x.length := by
    simp only [u, pairWords_length]; omega
  have hTV : T ≤ powerBound cV kV (2 * x.length + 1 + clockLength c k x.length) :=
    Nat.le_trans hT (powerBound_mono cV kV hu)
  obtain ⟨T₂, r', hT₂, hS2⟩ := checker_runs V g x (set R 0 g) (by simp) (by simp [hR.2.1])
    (by
      intro j hj
      have hj0 : j ≠ 0 := fun h => by subst h; simp at hj
      simp [StackMachine.set, hj0, hR.2.2 j hj])
    T d tape hVu
  have hT₂' : T₂ ≤ guesserCheckBound c k cV kV x.length := by
    unfold guesserCheckBound checkTime at *
    rw [hg] at hT₂
    omega
  have hroom : StackSimulation.Room (set R 0 g) T₂ (guesserCapacity c k cV kV x.length) := by
    intro j
    unfold guesserCapacity
    by_cases hj0 : j = 0
    · subst j; simp [hg] <;> omega
    by_cases hj1 : j = 1
    · subst j; simp [hR.2.1] <;> omega
    have hj : 2 ≤ j.val := by
      have h0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
      have h1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
      omega
    simp [StackMachine.set, hj0, hR.2.2 j hj]
    omega
  obtain ⟨time, res, htime, hrun, hpost⟩ := StackSimulation.controller_simulates
    (checkerMachine V) T₂ ⟨(checkerMachine V).start, set R 0 g⟩ (d, r') hS2
    (guesserCapacity c k cV kV x.length) hroom t ht
  refine ⟨time, res, ?_, hrun, ?_⟩
  · refine Nat.le_trans htime ?_
    exact Nat.mul_le_mul_right _ hT₂'
  · rw [hpost.1]
    constructor
    · intro hd
      subst hd
      exact ⟨T, tape, hVu⟩
    · rintro ⟨T', tape', hacc⟩
      exact (Prod.mk.inj (run_deterministic V (initial V u) hVu hacc)).1

/-! ## Assembly -/

theorem guesser_run_checker (V : Machine) (c k : Nat) (cs : List Bool) (t : Tape) :
    (guesser V c k).run cs
      (seqRight (lift (clockTape c k)) (seq guessMachine (lift (checkerTape V)))
        (seqRight guessMachine (lift (checkerTape V)) (lift (checkerTape V)).start)) t =
      Complexity.run (checkerTape V) cs.length ⟨(checkerTape V).start, t⟩ :=
  (run_seqRight _ _ _ _ _).trans ((run_seqRight _ _ _ _ _).trans (lift_run _ _ _ _))

theorem guesser_spec (V : Machine) (c k cV kV : Nat)
    (hV : ∀ u : Word, ∃ time decision tape, time ≤ powerBound cV kV u.length ∧
      runInput V time u = some (decision, tape))
    (x : Word) :
    (∀ cs : List Bool, guesserBound V c k cV kV x.length ≤ cs.length →
      (guesser V c k).run cs (guesser V c k).start (Tape.ofInput x) ≠ none) ∧
    ((∃ cs tape, (guesser V c k).run cs (guesser V c k).start (Tape.ofInput x) =
        some (true, tape)) ↔
      ∃ w : Word, w.length ≤ powerBound c k x.length ∧ Accepts V (pairWords x w)) := by
  obtain ⟨off, hoff, R, hR, hphase⟩ := guesser_phases V c k x
  let pre := off + (2 * clockLength c k x.length + 2)
  have hshort : ∀ cs : List Bool, cs.length ≤ pre →
      (guesser V c k).run cs (guesser V c k).start (Tape.ofInput x) = none := by
    intro cs hcs
    apply run_phase_short (n := pre) _ cs hcs
    intro cs' hcs'
    obtain ⟨q', t', hs, _⟩ := hphase cs' hcs'
    exact ⟨q', t', hs⟩
  -- every long run is a run of the checker phase
  have hlong : ∀ cs : List Bool, pre ≤ cs.length →
      ∃ time res, time ≤ guesserTail V c k cV kV x.length ∧
        (res.1 = true ↔
          Accepts V (pairWords x (decodeW ((cs.drop off).take (clockLength c k x.length))))) ∧
        ∃ t', Complexity.run (checkerTape V) time ⟨(checkerTape V).start, t'⟩ = some res ∧
          (guesser V c k).run cs (guesser V c k).start (Tape.ofInput x) =
            Complexity.run (checkerTape V) (cs.length - pre) ⟨(checkerTape V).start, t'⟩ := by
    intro cs hcs
    obtain ⟨q', t', ⟨hq', heq⟩, hrun⟩ := run_phase_long (n := pre)
      (P := fun (cs : List Bool) (q' : Fin ((guesser V c k).states + 1)) (t' : Tape) =>
        q' = seqRight (lift (clockTape c k))
          (seq guessMachine (lift (checkerTape V)))
            (seqRight guessMachine (lift (checkerTape V)) (lift (checkerTape V)).start) ∧
          (StackEncoding.homeTape
            (set R 0 ((cs.drop off).take (clockLength c k x.length)))).Equivalent t')
      (fun cs' hcs' => by
        obtain ⟨q', t', hs, hq, he⟩ := hphase cs' hcs'
        exact ⟨q', t', hs, hq, he⟩) cs hcs
    have hgtake : ((cs.take pre).drop off).take (clockLength c k x.length) =
        (cs.drop off).take (clockLength c k x.length) := by
      rw [List.drop_take, List.take_take]; congr 1; omega
    rw [hgtake] at heq
    have hglen : ((cs.drop off).take (clockLength c k x.length)).length =
        clockLength c k x.length := by simp <;> omega
    obtain ⟨time, res, htime, hres, hacc⟩ :=
      checker_phase V c k cV kV hV x ((cs.drop off).take (clockLength c k x.length)) R hR hglen
        t' heq
    refine ⟨time, res, htime, hacc, t', hres, ?_⟩
    rw [hrun, hq', guesser_run_checker, List.length_drop]
  have hbound :
      pre + guesserTail V c k cV kV x.length ≤ guesserBound V c k cV kV x.length := by
    unfold guesserBound
    omega
  have hm : clockLength c k x.length = 2 * powerBound c k x.length := by
    simp only [clockLength, powerBound_eq, Nat.mul_assoc]
  refine ⟨?_, ?_⟩
  · intro cs hcs
    obtain ⟨time, res, htime, _, t', hres, hrun⟩ := hlong cs (by omega)
    rw [hrun, run_mono (checkerTape V) (by omega) _ res hres]
    simp
  · constructor
    · rintro ⟨cs, tape, hrun⟩
      by_cases hcs : pre ≤ cs.length
      · obtain ⟨time, res, htime, hacc, t', hres, hrun'⟩ := hlong cs hcs
        rw [hrun'] at hrun
        have hdet := run_deterministic (checkerTape V) _ hres hrun
        have hres1 : res.1 = true := by rw [hdet]
        refine ⟨decodeW ((cs.drop off).take (clockLength c k x.length)), ?_, hacc.mp hres1⟩
        have := decodeW_length ((cs.drop off).take (clockLength c k x.length))
        have hlen : ((cs.drop off).take (clockLength c k x.length)).length ≤
            clockLength c k x.length := List.length_take_le _ _
        omega
      · rw [hshort cs (by omega)] at hrun
        cases hrun
    · rintro ⟨w, hw, hacc⟩
      obtain ⟨g, hglen, hgw⟩ := exists_guess w (powerBound c k x.length) hw
      let cs := List.replicate off false ++
        (g ++ List.replicate (clockLength c k x.length + 2 + guesserTail V c k cV kV x.length)
          false)
      have hcslen : cs.length = pre + guesserTail V c k cV kV x.length := by
        simp [cs, pre, hglen, hm] <;> omega
      obtain ⟨time, res, htime, hacc', t', hres, hrun⟩ := hlong cs (by omega)
      have hg : (cs.drop off).take (clockLength c k x.length) = g := by
        simp [cs, hm, ← hglen]
      rw [hg, hgw] at hacc'
      refine ⟨cs, res.2, ?_⟩
      rw [hrun, run_mono (checkerTape V) (by omega) _ res hres]
      have h1 : res.1 = true := hacc'.mpr hacc
      rw [← h1]

/-- NP (certificate form) is contained in nondeterministic polynomial time. -/
theorem nondeterministicPolyTime_of_inNP {L : Language} (h : InNP L) :
    NondeterministicPolyTime L := by
  obtain ⟨V, c, k, ⟨cV, kV, hV⟩, hL⟩ := h
  obtain ⟨c', k', hbound⟩ := polynomialBound_guesserBound V c k cV kV
  refine ⟨guesser V c k, c', k', fun x => ⟨?_, ?_⟩⟩
  · intro choices hlen
    exact (guesser_spec V c k cV kV hV x).1 choices (by rw [hlen]; exact hbound x.length)
  · rw [hL x]
    exact (guesser_spec V c k cV kV hV x).2.symm

end Complexity.NTM
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/NondeterministicEquiv.lean` (module `CobhamLean.Vendor.Complexity.NondeterministicEquiv`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/NondeterministicEquiv.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# NP by verifiers equals NP by nondeterministic machines

`InNP` (polynomial-time verifiers with polynomially bounded certificates) and
`NondeterministicPolyTime` (nondeterministic machines all of whose computation paths halt
within a polynomial bound) define the same class of languages.

* `NTM.inNP_of_nondeterministicPolyTime`: the verifier simulates the nondeterministic
  machine on Boolean stacks, taking its choices from the certificate.
* `NTM.nondeterministicPolyTime_of_inNP`: the nondeterministic machine computes a unary
  clock, guesses a word of that length and runs the verifier on the decoded certificate.
-/

@[expose] public section

namespace Complexity

theorem inNP_iff_nondeterministicPolyTime (L : Language) :
    InNP L ↔ NondeterministicPolyTime L :=
  ⟨NTM.nondeterministicPolyTime_of_inNP, NTM.inNP_of_nondeterministicPolyTime⟩

end Complexity
end
end

/-! ## Source file `CobhamLean/Machine/Bridge.lean` (module `CobhamLean.Machine.Bridge`). Core-only source: compatibility preamble. -/

section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Class-level facts for the single-tape machine model of PALOMAR-2026-10-02-000013

The machine model, `PolyTime`, `InP`, `InNP`, `PolyRed`, `NPComplete`, `polyTime_comp` and the
Cook–Levin theorem `Complexity.sat_np_complete` come from the Palomar entry
PALOMAR-2026-10-02-000013 (RBarish-UTokyo/NPCompleteness-Lean4, commit
`3e603e795b44fedcf7d6dd65b7d1e30547ead925`, Apache License 2.0), copied under
`CobhamLean/Vendor/`. That library does not prove anything about its decider class `InP`.
This file adds, with proofs:

* `inP_iff_polyTime_indicator`: `InP L` iff the one-bit indicator `x ↦ [decide (L x)]` is
  `PolyTime` (two machine transformations, `readMachine` and `writeMachine`);
* `inP_of_polyRed`: `InP` is closed under polynomial-time many-one reductions;
* `inNP_of_inP`: `InP ⊆ InNP` (a deterministic machine as a nondeterministic one, then the
  library's `inNP_iff_nondeterministicPolyTime`);
* `PEqNP` (a `def … : Prop`, never asserted), and the Cook–Levin consequences
  `inP_sat_iff_pEqNP`, `inP_threeSAT_iff_pEqNP`.
-/

namespace PNP.Machine

open Complexity

/-! ### From a one-bit transducer to a decider -/

/-- `true` exactly on the symbol `bit true`. -/
def isTrueSymbol : Symbol → Bool
  | .bit true => true
  | _ => false

/-- `M` with every `halt` replaced by "halt with decision = (scanned symbol is `bit true`)". -/
def readMachine (M : Machine) : Machine where
  states := M.states
  start := M.start
  code q a :=
    match M.code q a with
    | .halt _ => .halt (isTrueSymbol a)
    | .step w d n => .step w d n

theorem run_readMachine (M : Machine) (fuel : Nat) (q : Fin (M.states + 1)) (t : Tape) :
    run (readMachine M) fuel ⟨q, t⟩ =
      (run M fuel ⟨q, t⟩).map (fun r => (isTrueSymbol r.2.read, r.2)) := by
  induction fuel generalizing q t with
  | zero => rfl
  | succ fuel ih =>
    simp only [run, readMachine]
    cases hc : M.code q t.read with
    | halt b => simp
    | step w d n => exact ih n _

theorem output_eq_singleton {t : Tape} {b : Bool} (h : t.output = [b]) :
    isTrueSymbol t.read = b := by
  unfold Tape.output at h
  unfold Tape.read
  match hr : t.right, h with
  | .bit c :: rest, h =>
    simp only [Tape.bits, List.cons.injEq] at h
    rw [List.headD_cons, ← h.1]
    cases c <;> rfl
  | [], h => simp [Tape.bits] at h
  | .blank :: _, h => simp [Tape.bits] at h
  | .sep :: _, h => simp [Tape.bits] at h

/-- A polynomial-time one-bit indicator gives a polynomial-time decider. -/
theorem inP_of_polyTime_indicator {L : Language}
    (h : PolyTime (fun x => [@decide (L x) (Classical.propDecidable _)])) : InP L := by
  obtain ⟨M, c, k, hM⟩ := h
  refine ⟨readMachine M, ⟨c, k, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨time, tape, ht, hr, _⟩ := hM x
    refine ⟨time, isTrueSymbol tape.read, tape, ht, ?_⟩
    unfold runInput initial at hr ⊢
    rw [show (⟨(readMachine M).start, Tape.ofInput x⟩ : Config (readMachine M)) =
      ⟨M.start, Tape.ofInput x⟩ from rfl, run_readMachine, hr]
    rfl
  · obtain ⟨time, tape, _, hr, ho⟩ := hM x
    have hrun : runInput (readMachine M) time x =
        some (@decide (L x) (Classical.propDecidable _), tape) := by
      unfold runInput initial
      rw [show (⟨(readMachine M).start, Tape.ofInput x⟩ : Config (readMachine M)) =
        ⟨M.start, Tape.ofInput x⟩ from rfl, run_readMachine]
      unfold runInput initial at hr
      rw [hr, Option.map_some, output_eq_singleton ho]
    constructor
    · intro hx
      refine ⟨time, tape, ?_⟩
      rw [hrun]
      simp [hx]
    · rintro ⟨time', tape', h'⟩
      have := run_deterministic (readMachine M) _ hrun h'
      simp only [Prod.mk.injEq, decide_eq_true_iff] at this
      exact this.1

/-! ### From a decider to a one-bit transducer -/

/-- The control code of `writeMachine M` (states `0 … N` are those of `M`, `N + 1` writes
`true`, `N + 2` writes `false`, `N + 3` halts). On `halt b` the machine writes `sep`, moves
left, writes the bit `b` and halts with decision `true`, so the output is `[b]`. -/
def writeCode (N : Nat) (code : Fin (N + 1) → Symbol → Instruction (N + 1))
    (q : Fin (N + 3 + 1)) (a : Symbol) : Instruction (N + 3 + 1) :=
  if h : q.val ≤ N then
    match code ⟨q.val, by omega⟩ a with
    | .halt b => .step .sep .left (if b then ⟨N + 1, by omega⟩ else ⟨N + 2, by omega⟩)
    | .step w d n => .step w d ⟨n.val, by omega⟩
  else if q.val = N + 1 then .step (.bit true) .stay ⟨N + 3, by omega⟩
  else if q.val = N + 2 then .step (.bit false) .stay ⟨N + 3, by omega⟩
  else .halt true

/-- `M` followed by "write the decision as a one-bit output". -/
def writeMachine (M : Machine) : Machine where
  states := M.states + 3
  start := ⟨M.start.val, by omega⟩
  code := writeCode M.states M.code

/-- The tape left by `writeMachine` when `M` halts with decision `b` on tape `t`. -/
def finishTape (b : Bool) (t : Tape) : Tape :=
  ((t.write .sep).move .left).write (.bit b)

theorem output_finishTape (b : Bool) (t : Tape) : (finishTape b t).output = [b] := by
  obtain ⟨l, r⟩ := t
  cases l <;> simp [finishTape, Tape.output, Tape.write, Tape.move, Tape.bits]

theorem run_halt_eq {M : Machine} {fuel : Nat} {c : Config M} {b : Bool}
    (h : M.code c.state c.tape.read = .halt b) : run M (fuel + 1) c = some (b, c.tape) := by
  simp [run, h]

theorem run_step_eq {M : Machine} {fuel : Nat} {c : Config M} {w : Symbol} {d : Move}
    {n : Fin (M.states + 1)} (h : M.code c.state c.tape.read = .step w d n) :
    run M (fuel + 1) c = run M fuel ⟨n, (c.tape.write w).move d⟩ := by
  simp [run, h]

/-- An old state of `M` as a state of `writeMachine M`. -/
def embedState (M : Machine) (q : Fin (M.states + 1)) : Fin ((writeMachine M).states + 1) :=
  ⟨q.val, by show q.val < M.states + 3 + 1; have := q.isLt; omega⟩

/-- The state of `writeMachine M` writing the bit `b`. -/
def bitState (M : Machine) (b : Bool) : Fin ((writeMachine M).states + 1) :=
  if b then ⟨M.states + 1, by show _ < M.states + 3 + 1; omega⟩
  else ⟨M.states + 2, by show _ < M.states + 3 + 1; omega⟩

/-- The final state of `writeMachine M`. -/
def haltState (M : Machine) : Fin ((writeMachine M).states + 1) :=
  ⟨M.states + 3, by show _ < M.states + 3 + 1; omega⟩

theorem writeCode_halt {M : Machine} {q : Fin (M.states + 1)} {a : Symbol} {b : Bool}
    (h : M.code q a = .halt b) :
    (writeMachine M).code (embedState M q) a = .step .sep .left (bitState M b) := by
  have hq : q.val ≤ M.states := by have := q.isLt; omega
  have h' : M.code ⟨q.val, by omega⟩ a = .halt b := h
  cases b <;> simp [writeMachine, writeCode, embedState, bitState, hq, h']

theorem writeCode_step {M : Machine} {q : Fin (M.states + 1)} {a w : Symbol} {d : Move}
    {n : Fin (M.states + 1)} (h : M.code q a = .step w d n) :
    (writeMachine M).code (embedState M q) a = .step w d (embedState M n) := by
  have hq : q.val ≤ M.states := by have := q.isLt; omega
  have h' : M.code ⟨q.val, by omega⟩ a = .step w d n := h
  simp [writeMachine, writeCode, embedState, hq, h']

theorem writeCode_bit (M : Machine) (b : Bool) (a : Symbol) :
    (writeMachine M).code (bitState M b) a = .step (.bit b) .stay (haltState M) := by
  have h1 : ¬ M.states + 1 ≤ M.states := by omega
  have h2 : ¬ M.states + 2 ≤ M.states := by omega
  cases b <;> simp [writeMachine, writeCode, bitState, haltState, h1, h2]

theorem writeCode_final (M : Machine) (a : Symbol) :
    (writeMachine M).code (haltState M) a = .halt true := by
  have h3 : ¬ M.states + 3 ≤ M.states := by omega
  simp [writeMachine, writeCode, haltState, h3]

theorem run_writeMachine (M : Machine) (fuel : Nat) (q : Fin (M.states + 1)) (t : Tape)
    (b : Bool) (t' : Tape) (h : run M fuel ⟨q, t⟩ = some (b, t')) :
    run (writeMachine M) (fuel + 3) ⟨embedState M q, t⟩ = some (true, finishTape b t') := by
  induction fuel generalizing q t with
  | zero => simp [run] at h
  | succ fuel ih =>
    rw [show fuel + 1 + 3 = (fuel + 3) + 1 by omega]
    cases hc : M.code q t.read with
    | halt b0 =>
      have h2 : run M (fuel + 1) ⟨q, t⟩ = some (b0, t) := run_halt_eq hc
      rw [h2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [run_step_eq (writeCode_halt hc), run_step_eq (writeCode_bit _ _ _),
        show fuel + 2 = (fuel + 1) + 1 by omega, run_halt_eq (writeCode_final _ _)]
      rfl
    | step w d n =>
      rw [run_step_eq hc] at h
      rw [run_step_eq (writeCode_step hc)]
      exact ih n _ h

theorem powerBound_add_le (c k n e : Nat) : powerBound c k n + e ≤ powerBound (c + e) k n := by
  unfold powerBound
  have : 1 ≤ Nat.pow (n + 1) k := Nat.pow_pos (Nat.succ_pos n)
  rw [Nat.add_mul]
  have : e ≤ e * Nat.pow (n + 1) k := Nat.le_mul_of_pos_right e this
  omega

/-- A polynomial-time decider gives a polynomial-time one-bit indicator. -/
theorem polyTime_indicator_of_inP {L : Language} (h : InP L) :
    PolyTime (fun x => [@decide (L x) (Classical.propDecidable _)]) := by
  obtain ⟨M, ⟨c, k, hM⟩, hL⟩ := h
  refine ⟨writeMachine M, c + 3, k, fun x => ?_⟩
  obtain ⟨time, d, tape, ht, hr⟩ := hM x
  have hd : d = @decide (L x) (Classical.propDecidable _) := by
    have hacc : L x ↔ d = true := by
      rw [hL x]
      constructor
      · rintro ⟨time', tape', h'⟩
        exact congrArg Prod.fst (run_deterministic M _ hr h')
      · intro hd
        exact ⟨time, tape, hd ▸ hr⟩
    cases d <;> simp_all
  refine ⟨time + 3, finishTape d tape, ?_, ?_, ?_⟩
  · exact Nat.le_trans (Nat.add_le_add_right ht 3) (powerBound_add_le c k _ 3)
  · exact run_writeMachine M time M.start _ d tape hr
  · rw [output_finishTape, hd]

/-- **`InP` is polynomial-time decidability of the one-bit indicator.** -/
theorem inP_iff_polyTime_indicator (L : Language) :
    InP L ↔ PolyTime (fun x => [@decide (L x) (Classical.propDecidable _)]) :=
  ⟨polyTime_indicator_of_inP, inP_of_polyTime_indicator⟩

/-! ### Closure of `InP` under reductions -/

/-- If `A ≤ₚ B` and `B ∈ P` then `A ∈ P`. -/
theorem inP_of_polyRed {A B : Language} (hB : InP B) (hAB : PolyRed A B) : InP A := by
  obtain ⟨f, hf, hfAB⟩ := hAB
  apply inP_of_polyTime_indicator
  have := polyTime_comp (polyTime_indicator_of_inP hB) hf
  refine polyTime_congr ?_ this
  intro x
  simp only [List.cons.injEq, and_true]
  exact decide_eq_decide.2 (hfAB x).symm

/-! ### `P ⊆ NP` -/

/-- A deterministic machine as a nondeterministic one (both tables equal). -/
def toNMachine (M : Machine) : NMachine where
  states := M.states
  start := M.start
  code _ := M.code

theorem toNMachine_run (M : Machine) (choices : List Bool) (q : Fin (M.states + 1)) (t : Tape) :
    (toNMachine M).run choices q t = run M choices.length ⟨q, t⟩ := by
  induction choices generalizing q t with
  | nil => rfl
  | cons c cs ih =>
    simp only [NMachine.run, toNMachine, List.length_cons, run]
    cases M.code q t.read with
    | halt b => rfl
    | step w d n => exact ih n _

/-- **`P ⊆ NP`** in this machine model. -/
theorem inNP_of_inP {L : Language} (h : InP L) : InNP L := by
  rw [inNP_iff_nondeterministicPolyTime]
  obtain ⟨M, ⟨c, k, hM⟩, hL⟩ := h
  refine ⟨toNMachine M, c, k, fun x => ⟨fun choices hlen => ?_, ?_⟩⟩
  · obtain ⟨time, d, tape, ht, hr⟩ := hM x
    show (toNMachine M).run choices M.start (Tape.ofInput x) ≠ none
    rw [toNMachine_run, hlen]
    unfold runInput initial at hr
    rw [run_mono M ht _ _ hr]
    simp
  · rw [hL x]
    constructor
    · rintro ⟨time, tape, hr⟩
      refine ⟨List.replicate time false, tape, ?_⟩
      show (toNMachine M).run _ M.start (Tape.ofInput x) = _
      rw [toNMachine_run, List.length_replicate]
      exact hr
    · rintro ⟨choices, tape, hr⟩
      have hr' : (toNMachine M).run choices M.start (Tape.ofInput x) = some (true, tape) := hr
      rw [toNMachine_run] at hr'
      exact ⟨choices.length, tape, hr'⟩

/-! ### `P = NP` and the Cook–Levin consequences -/

/-- The proposition **P = NP** for this machine model (a `def`; never asserted). -/
def PEqNP : Prop := InP = InNP

theorem pEqNP_iff : PEqNP ↔ ∀ L, InNP L → InP L := by
  constructor
  · intro h L hL
    rw [PEqNP] at h
    rw [h]
    exact hL
  · intro h
    funext L
    exact propext ⟨inNP_of_inP, h L⟩

/-- An NP-complete language is in P iff P = NP. -/
theorem inP_iff_pEqNP_of_npComplete {H : Language} (hH : NPComplete H) : InP H ↔ PEqNP := by
  rw [pEqNP_iff]
  exact ⟨fun hP L hL => inP_of_polyRed hP (hH.2 L hL), fun h => h H hH.1⟩

/-- **SAT ∈ P ⇔ P = NP** (Cook–Levin, `Complexity.sat_np_complete`). -/
theorem inP_sat_iff_pEqNP : InP SAT.SAT ↔ PEqNP := inP_iff_pEqNP_of_npComplete sat_np_complete

/-- **3-SAT ∈ P ⇔ P = NP** (`Complexity.threeSAT_np_complete`). -/
theorem inP_threeSAT_iff_pEqNP : InP SAT.ThreeSAT ↔ PEqNP :=
  inP_iff_pEqNP_of_npComplete threeSAT_np_complete

end PNP.Machine
end

/-! ## Source file `CobhamLean/Machine/Pairing.lean` (module `CobhamLean.Machine.Pairing`). Core-only source: compatibility preamble. 5 proof-step rewrite(s). -/

section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Pairing combinators for the single-tape machine model

For the machine model of PALOMAR-2026-10-02-000013 (copied under `CobhamLean/Vendor/`),
this file proves:

* `polyTime_pair`: if `f` and `g` are `PolyTime`, so is `x ↦ pairWords (f x) (g x)`;
* `polyTime_keepInput`: if `g` is `PolyTime`, so is `x ↦ pairWords x (g x)`;
* `polyTime_pairFst`, `polyTime_pairSnd`: the two projections of `pairWords` (total
  functions, `[]` on words that are not pairs) are `PolyTime`.

The constructions are stack programs in the library's `StackProgram` algebra, compiled with
`StackCompile.polyTime_of_stack`. Two generic program combinators are added: `lift` (run a
program on the first registers of a larger register file, leaving the others untouched) and
`cond` (branch on the decision of a program).
-/

namespace PNP.Machine.Pairing

open Complexity Complexity.StackProgram
open Complexity.StackMachine (Registers)

/-! ### Running a program on the first registers of a larger register file -/

section Lift

variable {k m : Nat} (h : k ≤ m)

/-- The register `j` of the small file, seen in the large file. -/
def embed (j : Fin (k + 1)) : Fin (m + 1) := Fin.castLE (by omega) j

/-- Relabel the registers of one instruction. -/
def liftOp {L : Type} : Op k L → Op m L
  | .halt b => .halt b
  | .goto q => .goto q
  | .push j b q => .push (embed h j) b q
  | .pop j e z o => .pop (embed h j) e z o
  | .peek j e z o => .peek (embed h j) e z o

/-- `p` acting on registers `0, …, k` of an `m + 1`-register file. -/
def lift {L : Type} (p : Program k L) : Program m L where
  start := p.start
  code := fun q => liftOp h (p.code q)

/-- The first `k + 1` registers. -/
def restrict (R : Registers m) : Registers k := fun j => R (embed h j)

/-- Overwrite the first `k + 1` registers of `R` by `r`. -/
def merge (R : Registers m) (r : Registers k) : Registers m :=
  fun i => if hi : i.val < k + 1 then r ⟨i.val, hi⟩ else R i

theorem restrict_merge (R : Registers m) (r : Registers k) : restrict h (merge R r) = r := by
  funext j
  simp [restrict, merge, embed, j.isLt]

theorem merge_merge (R : Registers m) (r r' : Registers k) :
    merge (merge R r) r' = merge R r' := by
  funext i
  by_cases hi : i.val < k + 1 <;> simp [merge, hi]

theorem merge_restrict (R : Registers m) : merge R (restrict h R) = R := by
  funext i
  by_cases hi : i.val < k + 1
  · simp only [merge, hi, dite_true, restrict, embed]
    congr 1
  · simp [merge, hi]

theorem set_embed (R : Registers m) (j : Fin (k + 1)) (v : Word) :
    StackMachine.set R (embed h j) v = merge R (StackMachine.set (restrict h R) j v) := by
  funext i
  by_cases hi : i.val < k + 1
  · by_cases hij : i = embed h j
    · subst hij; simp [merge, StackMachine.set, embed]
    · have : (⟨i.val, hi⟩ : Fin (k + 1)) ≠ j := by
        intro hc; apply hij; apply Fin.ext; simp [← hc, embed]
      simp only [merge, hi, dite_true, StackMachine.set, restrict, hij, this, ite_false]
      congr 1
  · have hij : i ≠ embed h j := by
      intro hc; apply hi; rw [hc]; simp [embed]
    simp [merge, hi, StackMachine.set, hij]

theorem step_lift {L : Type} (p : Program k L) (q : L) (R : Registers m) :
    StackProgram.step (lift h p) q R =
      Sum.map (fun x => (x.1, merge R x.2)) (fun x => (x.1, merge R x.2))
        (StackProgram.step p q (restrict h R)) := by
  cases hc : p.code q with
  | halt b => simp [StackProgram.step, lift, liftOp, hc, merge_restrict]
  | goto q' => simp [StackProgram.step, lift, liftOp, hc, merge_restrict]
  | push j b q' => simp [StackProgram.step, lift, liftOp, hc, set_embed]; rfl
  | pop j e z o => simp [StackProgram.step, lift, liftOp, hc, set_embed]; exact ⟨rfl, rfl⟩
  | peek j e z o => simp [StackProgram.step, lift, liftOp, hc, merge_restrict]; rfl

/-- A lifted program runs exactly as the original on the first registers, in the same number
of instructions, and leaves the other registers untouched. -/
theorem exec_lift {L : Type} {p : Program k L} {q : L} {r : Registers k} {t : Nat}
    {res : Bool × Registers k} (he : Exec p q r t res) :
    ∀ R, restrict h R = r → Exec (lift h p) q R t (res.1, merge R res.2) := by
  induction he with
  | halt hs =>
    intro R hR
    subst hR
    exact .halt (by rw [step_lift, hs]; rfl)
  | @next q r q' r' t result hs _ ih =>
    intro R hR
    subst hR
    have h' := ih (merge R r') (restrict_merge h R r')
    rw [merge_merge] at h'
    exact .next (by rw [step_lift, hs]; rfl) h'

end Lift

/-! ### Branching on a decision -/

/-- Run `p`; on `true` continue with `yes`, on `false` with `no`. -/
def cond {k : Nat} {A B C : Type} (p : Program k A) (yes : Program k B) (no : Program k C) :
    Program k (Sum A (Sum B C)) where
  start := .inl p.start
  code := fun label => match label with
    | .inl a => mapOp Sum.inl
        (fun b => if b then .goto (.inr (.inl yes.start)) else .goto (.inr (.inr no.start)))
        (p.code a)
    | .inr (.inl b) => mapOp (fun x => .inr (.inl x)) Op.halt (yes.code b)
    | .inr (.inr c) => mapOp (fun x => .inr (.inr x)) Op.halt (no.code c)

theorem step_cond_left {k : Nat} {A B C : Type} (p : Program k A) (yes : Program k B)
    (no : Program k C) (a : A) (r : Registers k) :
    StackProgram.step (cond p yes no) (.inl a) r = match StackProgram.step p a r with
      | .inl (true, out) => .inr (.inr (.inl yes.start), out)
      | .inl (false, out) => .inr (.inr (.inr no.start), out)
      | .inr (a', out) => .inr (.inl a', out) := by
  cases hc : p.code a with
  | halt b => cases b <;> simp [StackProgram.step, cond, hc, mapOp]
  | goto a' => simp [StackProgram.step, cond, hc, mapOp]
  | push j b a' => simp [StackProgram.step, cond, hc, mapOp]
  | pop j e z o => simp [StackProgram.step, cond, hc, mapOp, branch_map]
  | peek j e z o => simp [StackProgram.step, cond, hc, mapOp, branch_map]

theorem exec_cond {k : Nat} {A B C : Type} (p : Program k A) (yes : Program k B)
    (no : Program k C) {a : A} {r : Registers k} {t s : Nat} {b : Bool} {mid : Registers k}
    {result : Bool × Registers k} (hp : Exec p a r t (b, mid))
    (hyes : b = true → Exec yes yes.start mid s result)
    (hno : b = false → Exec no no.start mid s result) :
    Exec (cond p yes no) (.inl a) r (t + s) result := by
  apply exec_link p (cond p yes no) Sum.inl hp
  · intro a r a' r' hs
    rw [step_cond_left, hs]
  · intro a r hs
    cases b with
    | true =>
      exact .next (by rw [step_cond_left, hs])
        (exec_embed yes (cond p yes no) (fun x => .inr (.inl x)) (fun _ => rfl) (hyes rfl))
    | false =>
      exact .next (by rw [step_cond_left, hs])
        (exec_embed no (cond p yes no) (fun x => .inr (.inr x)) (fun _ => rfl) (hno rfl))

/-! ### Register growth -/

/-- A register gains at most one bit per instruction. -/
theorem exec_length_le {k : Nat} {L : Type} {p : Program k L} {q : L} {r : Registers k}
    {t : Nat} {res : Bool × Registers k} (he : Exec p q r t res) :
    ∀ B, (∀ j, (r j).length ≤ B) → ∀ j, (res.2 j).length ≤ B + t := by
  induction he with
  | @halt q r result hs =>
    intro B hB j
    have : result.2 = r := by
      unfold StackProgram.step at hs
      split at hs <;> simp_all
      cases hs; rfl
    rw [this]
    have := hB j
    omega
  | @next q r q' r' t result hs _ ih =>
    intro B hB j
    have hB' : ∀ j, (r' j).length ≤ B + 1 := by
      intro i
      have hi0 := hB i
      cases hc : p.code q with
      | halt b => simp [StackProgram.step, hc] at hs
      | goto a =>
        simp only [StackProgram.step, hc, Sum.inr.injEq, Prod.mk.injEq] at hs
        obtain ⟨-, rfl⟩ := hs; omega
      | push j' b a =>
        simp only [StackProgram.step, hc, Sum.inr.injEq, Prod.mk.injEq] at hs
        obtain ⟨-, rfl⟩ := hs
        by_cases hi : i = j'
        · subst hi; simp <;> omega
        · simp [StackMachine.set, hi] <;> omega
      | pop j' e z o =>
        simp only [StackProgram.step, hc, Sum.inr.injEq, Prod.mk.injEq] at hs
        obtain ⟨-, rfl⟩ := hs
        by_cases hi : i = j'
        · subst hi; simp <;> omega
        · simp [StackMachine.set, hi] <;> omega
      | peek j' e z o =>
        simp only [StackProgram.step, hc, Sum.inr.injEq, Prod.mk.injEq] at hs
        obtain ⟨-, rfl⟩ := hs; omega
    have := ih (B + 1) hB' j
    omega

/-! ### Six explicit registers -/

/-- A six-register file given by its contents. -/
def r6 (a b c d e f : Word) : Registers 5 :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else
    if i = 3 then d else if i = 4 then e else f

section R6

variable (a b c d e f v : Word)

@[simp] theorem r6_0 : r6 a b c d e f 0 = a := rfl
@[simp] theorem r6_1 : r6 a b c d e f 1 = b := rfl
@[simp] theorem r6_2 : r6 a b c d e f 2 = c := rfl
@[simp] theorem r6_3 : r6 a b c d e f 3 = d := rfl
@[simp] theorem r6_4 : r6 a b c d e f 4 = e := rfl
@[simp] theorem r6_5 : r6 a b c d e f 5 = f := rfl

theorem r6_ext {r : Registers 5} {a b c d e f : Word} (h0 : r 0 = a) (h1 : r 1 = b)
    (h2 : r 2 = c) (h3 : r 3 = d) (h4 : r 4 = e) (h5 : r 5 = f) : r = r6 a b c d e f := by
  funext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨5, _⟩ => exact h5
  | ⟨n + 6, hn⟩ => omega

@[simp] theorem set_r6_0 : StackMachine.set (r6 a b c d e f) 0 v = r6 v b c d e f :=
  r6_ext rfl rfl rfl rfl rfl rfl
@[simp] theorem set_r6_1 : StackMachine.set (r6 a b c d e f) 1 v = r6 a v c d e f :=
  r6_ext rfl rfl rfl rfl rfl rfl
@[simp] theorem set_r6_2 : StackMachine.set (r6 a b c d e f) 2 v = r6 a b v d e f :=
  r6_ext rfl rfl rfl rfl rfl rfl
@[simp] theorem set_r6_3 : StackMachine.set (r6 a b c d e f) 3 v = r6 a b c v e f :=
  r6_ext rfl rfl rfl rfl rfl rfl
@[simp] theorem set_r6_4 : StackMachine.set (r6 a b c d e f) 4 v = r6 a b c d v f :=
  r6_ext rfl rfl rfl rfl rfl rfl
@[simp] theorem set_r6_5 : StackMachine.set (r6 a b c d e f) 5 v = r6 a b c d e v :=
  r6_ext rfl rfl rfl rfl rfl rfl

theorem le25 : 2 ≤ 5 := by decide

@[simp] theorem merge_r6_regs (o p q : Word) :
    merge (r6 a b c d e f) (TapeToStacks.regs o p q) = r6 o p q d e f :=
  r6_ext rfl rfl rfl rfl rfl rfl

theorem restrict_r6 : restrict le25 (r6 a b c d e f) = TapeToStacks.regs a b c := by
  funext j
  rcases TapeToStacks.fin_three_cases j with rfl | rfl | rfl <;> rfl

theorem initial_r6 (x : Word) :
    (fun j : Fin 6 => if j = 0 then x else []) = r6 x [] [] [] [] [] :=
  r6_ext rfl rfl rfl rfl rfl rfl

end R6

/-! ### Pairing two transducers -/

open TapeToStacks StackWords in
/-- On input `x`: save `x`; run `G`; park `g x` (reversed); restore `x`; run `F`; write the
unary length of `f x`; then assemble `1^{|f x|} 0 (f x) (g x)` in register 0. -/
def pairProg (F G : Machine) :=
  seq (copy (0 : Fin 6) 3 5) (seq (lift le25 (normalized G)) (seq (transfer (0 : Fin 6) 4)
    (seq (copy (3 : Fin 6) 0 5) (seq (lift le25 (normalized F))
    (seq (StackWords.length (0 : Fin 6) 1 5) (seq (transfer (0 : Fin 6) 2)
    (seq (transfer (4 : Fin 6) 0) (seq (transfer (2 : Fin 6) 0)
    (seq (push (0 : Fin 6) false) (transfer (1 : Fin 6) 0))))))))))

open TapeToStacks StackWords in
/-- The finite encoding of the control labels of `pairProg`. -/
def pairEncoding (F G : Machine) :=
  copyMapEncoding.sum ((normalEncoding G).sum ((Encoding.fin 3).sum (copyMapEncoding.sum
    ((normalEncoding F).sum (copyMapEncoding.sum ((Encoding.fin 3).sum ((Encoding.fin 3).sum
    ((Encoding.fin 3).sum (Encoding.bool.sum (Encoding.fin 3))))))))))

/-- **Pairing combinator.** If `f` and `g` are polynomial-time, so is
`x ↦ pairWords (f x) (g x)`. -/
theorem polyTime_pair {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => pairWords (f x) (g x)) := by
  obtain ⟨F, c, k, hF⟩ := hf
  obtain ⟨G, d, l, hG⟩ := hg
  refine StackCompile.polyTime_of_stack (compile (pairProg F G) (pairEncoding F G))
    (fun n => 200 * (n + powerBound c k n + powerBound d l n + 1))
    ((PolynomialBound.constant 200).mul ((((PolynomialBound.identity).add
      (PolynomialBound.power c k)).add (PolynomialBound.power d l)).add
      (PolynomialBound.constant 1))) ?_
  intro x
  obtain ⟨tf, tapeF, htf, hrunF, houtF⟩ := hF x
  obtain ⟨tg, tapeG, htg, hrunG, houtG⟩ := hG x
  obtain ⟨sF, hsF, heF⟩ := TapeToStacks.exec_normalized F tf x tapeF hrunF
  obtain ⟨sG, hsG, heG⟩ := TapeToStacks.exec_normalized G tg x tapeG hrunG
  have hlf := runInput_output_length_le F tf x _ hrunF
  have hlg := runInput_output_length_le G tg x _ hrunG
  simp only [houtF, houtG] at hlf hlg heF heG
  have e1 := StackWords.exec_copy (0 : Fin 6) 3 5 (by decide) (by decide) (by decide)
    (r6 x [] [] [] [] []) rfl
  have e2 := exec_lift le25 heG (r6 x [] [] x [] []) (restrict_r6 ..)
  have e3 := StackWords.exec_transfer (0 : Fin 6) 4 (by decide) (r6 (g x) [] [] x [] [])
  have e4 := StackWords.exec_copy (3 : Fin 6) 0 5 (by decide) (by decide) (by decide)
    (r6 [] [] [] x (g x).reverse []) rfl
  have e5 := exec_lift le25 heF (r6 x [] [] x (g x).reverse []) (restrict_r6 ..)
  have e6 := StackWords.exec_length (0 : Fin 6) 1 5 (by decide) (by decide) (by decide)
    (r6 (f x) [] [] x (g x).reverse []) rfl
  have e7 := StackWords.exec_transfer (0 : Fin 6) 2 (by decide)
    (r6 (f x) (List.replicate (f x).length true) [] x (g x).reverse [])
  have e8 := StackWords.exec_transfer (4 : Fin 6) 0 (by decide)
    (r6 [] (List.replicate (f x).length true) (f x).reverse x (g x).reverse [])
  have e9 := StackWords.exec_transfer (2 : Fin 6) 0 (by decide)
    (r6 (g x) (List.replicate (f x).length true) (f x).reverse x [] [])
  have e10 := exec_push (0 : Fin 6) false
    (r6 (f x ++ g x) (List.replicate (f x).length true) [] x [] [])
  have e11 := StackWords.exec_transfer (1 : Fin 6) 0 (by decide)
    (r6 (false :: (f x ++ g x)) (List.replicate (f x).length true) [] x [] [])
  simp only [r6_0, r6_1, r6_2, r6_3, r6_4, set_r6_0, set_r6_1, set_r6_2, set_r6_3,
    set_r6_4, merge_r6_regs, List.length_nil, List.length_reverse,
    List.reverse_reverse, List.append_nil, List.length_replicate, List.reverse_replicate]
    at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  have E := exec_seq _ _ e1 (exec_seq _ _ e2 (exec_seq _ _ e3 (exec_seq _ _ e4
    (exec_seq _ _ e5 (exec_seq _ _ e6 (exec_seq _ _ e7 (exec_seq _ _ e8 (exec_seq _ _ e9
    (exec_seq _ _ e10 e11)))))))))
  have hc := compile_exec (pairEncoding F G) E
  rw [← initial_r6] at hc
  refine ⟨_, _, ?_, hc, rfl⟩
  omega

/-- **Keep-input combinator.** If `g` is polynomial-time, so is `x ↦ pairWords x (g x)`. -/
theorem polyTime_keepInput {g : Word → Word} (hg : PolyTime g) :
    PolyTime (fun x => pairWords x (g x)) :=
  polyTime_pair polyTime_id hg

/-! ### Projections -/

/-- First component of a `pairWords`-encoded word; `[]` if the word is not a pair. -/
def pairFst (s : Word) : Word :=
  match StackPair.decodePair s with
  | some (x, _) => x
  | none => []

/-- Second component of a `pairWords`-encoded word; `[]` if the word is not a pair. -/
def pairSnd (s : Word) : Word :=
  match StackPair.decodePair s with
  | some (_, y) => y
  | none => []

@[simp] theorem pairFst_pairWords (x y : Word) : pairFst (pairWords x y) = x := by
  simp [pairFst]

@[simp] theorem pairSnd_pairWords (x y : Word) : pairSnd (pairWords x y) = y := by
  simp [pairSnd]

/-- Unpack, then keep register 0 (success) or clear it (failure). -/
def fstProg := cond StackPair.unpack (stop 6 true) (StackWords.clear (0 : Fin 7))

/-- Unpack, then copy the second component to register 0 (success) or clear it (failure). -/
def sndProg :=
  cond StackPair.unpack (StackWords.copy (1 : Fin 7) 0 5) (StackWords.clear (0 : Fin 7))

theorem initial_le_length (s : Word) (j : Fin 7) : (StackPair.initial s j).length ≤ s.length := by
  unfold StackPair.initial
  split <;> simp

/-- A failing unpack, followed by clearing register 0. -/
theorem exec_unpack_clear {A : Type} (yes : Program 6 A) (s : Word)
    (hp : StackPair.decodePair s = none) :
    ∃ T R, T ≤ 9 * s.length + 18 ∧
      Exec (cond StackPair.unpack yes (StackWords.clear (0 : Fin 7))) (.inl StackPair.unpack.start)
        (StackPair.initial s) T (true, R) ∧ R 0 = [] := by
  obtain ⟨t, out, ht, he, -⟩ := StackPair.unpack_runs s
  rw [hp] at he
  have hl := exec_length_le he s.length (initial_le_length s) 0
  refine ⟨_, _, ?_, exec_cond _ _ _ he (fun h => by simp at h)
    (fun _ => StackWords.exec_clear (0 : Fin 7) out), by simp⟩
  simp only at hl
  omega

theorem polyTime_pairFst : PolyTime pairFst := by
  refine StackCompile.polyTime_of_stack
    (compile fstProg (StackPair.unpackEncoding.sum (Encoding.unit.sum Encoding.bool)))
    (fun n => 9 * n + 18)
    (((PolynomialBound.constant 9).mul PolynomialBound.identity).add
      (PolynomialBound.constant 18)) ?_
  intro s
  cases hp : StackPair.decodePair s with
  | none =>
    obtain ⟨T, R, hT, he, hR⟩ := exec_unpack_clear (stop 6 true) s hp
    exact ⟨T, R, hT, compile_exec _ he, hR.trans (by simp [pairFst, hp])⟩
  | some xy =>
    obtain ⟨x, y⟩ := xy
    obtain ⟨t, out, ht, he, hout⟩ := StackPair.unpack_runs s
    rw [hp, hout x y hp] at he
    have he' := exec_cond StackPair.unpack (stop 6 true) (StackWords.clear (0 : Fin 7)) he
      (fun _ => exec_stop 6 true _) (fun h => by simp at h)
    refine ⟨_, _, ?_, compile_exec _ he', ?_⟩
    · omega
    · rw [show pairFst s = x by simp [pairFst, hp]]; rfl

theorem polyTime_pairSnd : PolyTime pairSnd := by
  refine StackCompile.polyTime_of_stack
    (compile sndProg (StackPair.unpackEncoding.sum (StackWords.copyMapEncoding.sum Encoding.bool)))
    (fun n => 9 * n + 18)
    (((PolynomialBound.constant 9).mul PolynomialBound.identity).add
      (PolynomialBound.constant 18)) ?_
  intro s
  cases hp : StackPair.decodePair s with
  | none =>
    obtain ⟨T, R, hT, he, hR⟩ := exec_unpack_clear (StackWords.copy (1 : Fin 7) 0 5) s hp
    exact ⟨T, R, hT, compile_exec _ he, hR.trans (by simp [pairSnd, hp])⟩
  | some xy =>
    obtain ⟨x, y⟩ := xy
    have hs := (StackPair.decodePair_eq_some_iff s x y).1 hp
    obtain ⟨t, out, ht, he, hout⟩ := StackPair.unpack_runs s
    rw [hp, hout x y hp] at he
    have hc := StackWords.exec_copy (1 : Fin 7) 0 5 (by decide) (by decide) (by decide)
      (StackPair.unpacked x y) (by simp [StackPair.unpacked, StackPair.input,
        StackPair.certificate])
    have he' := exec_cond StackPair.unpack _ (StackWords.clear (0 : Fin 7)) he
      (fun _ => hc) (fun h => by simp at h)
    refine ⟨_, _, ?_, compile_exec _ he', ?_⟩
    · subst hs
      simp [StackPair.unpacked, StackPair.input, StackPair.certificate, pairWords] at ht ⊢
      omega
    · have h1 : StackMachine.set (StackPair.unpacked x y) (0 : Fin 7)
          (StackPair.unpacked x y 1) 0 = y := by
        simp [StackMachine.set, StackPair.unpacked, StackPair.input, StackPair.certificate]
      exact h1.trans (by simp [pairSnd, hp])

/-! ### An equality test -/

/-- Compare registers 0 and 1 bit by bit, popping both. -/
def cmpProg : Program 6 (Fin 6) where
  start := 0
  code := fun q => match q with
    | 0 => .pop 0 1 2 3
    | 1 => .pop 1 4 5 5
    | 2 => .pop 1 5 0 5
    | 3 => .pop 1 5 5 0
    | 4 => .halt true
    | 5 => .halt false

theorem exec_cmp (x : Word) : ∀ (y : Word) (r : Registers 6), r 0 = x → r 1 = y →
    ∃ t out, t ≤ 2 * x.length + 3 ∧ Exec cmpProg 0 r t (decide (x = y), out) := by
  induction x with
  | nil =>
    intro y r h0 h1
    cases y with
    | nil =>
      refine ⟨3, _, Nat.le_refl _, .next (q' := 1) (r' := StackMachine.set r 0 [])
        (by simp [StackProgram.step, cmpProg, h0, StackMachine.branch]) (.next (q' := 4)
        (r' := StackMachine.set (StackMachine.set r 0 []) 1 []) ?_ (.halt rfl))⟩
      simp [StackProgram.step, cmpProg, h1, StackMachine.set, StackMachine.branch]
    | cons c y =>
      refine ⟨3, StackMachine.set (StackMachine.set r 0 []) 1 y, Nat.le_refl _, .next (q' := 1) (r' := StackMachine.set r 0 [])
        (by simp [StackProgram.step, cmpProg, h0, StackMachine.branch]) (.next (q' := 5)
        (r' := StackMachine.set (StackMachine.set r 0 []) 1 y) ?_ ?_)⟩
      · cases c <;> simp [StackProgram.step, cmpProg, h1, StackMachine.set, StackMachine.branch]
      · exact .halt (by simp [StackProgram.step, cmpProg])
  | cons b x ih =>
    intro y r h0 h1
    have hstep0 : StackProgram.step cmpProg 0 r =
        .inr ((if b then 3 else 2), StackMachine.set r 0 x) := by
      cases b <;> simp [StackProgram.step, cmpProg, h0, StackMachine.branch]
    cases y with
    | nil =>
      refine ⟨3, _, by omega, .next hstep0 (.next (q' := 5)
        (r' := StackMachine.set (StackMachine.set r 0 x) 1 []) ?_ (.halt rfl))⟩
      cases b <;> simp [StackProgram.step, cmpProg, h1, StackMachine.set, StackMachine.branch]
    | cons c y =>
      by_cases hbc : b = c
      · subst hbc
        obtain ⟨t, out, ht, he⟩ := ih y (StackMachine.set (StackMachine.set r 0 x) 1 y)
          (by simp [StackMachine.set]) (by simp)
        refine ⟨t + 1 + 1, out, by simp <;> omega, .next hstep0 (.next (q' := 0)
          (r' := StackMachine.set (StackMachine.set r 0 x) 1 y) ?_ ?_)⟩
        · cases b <;> simp [StackProgram.step, cmpProg, h1, StackMachine.set, StackMachine.branch]
        · simpa using he
      · refine ⟨3, StackMachine.set (StackMachine.set r 0 x) 1 y, by omega, .next hstep0
          (.next (q' := 5)
          (r' := StackMachine.set (StackMachine.set r 0 x) 1 y) ?_ ?_)⟩
        · cases b <;> cases c <;> simp_all [StackProgram.step, cmpProg, StackMachine.set,
            StackMachine.branch]
        · exact .halt (by simp [StackProgram.step, cmpProg, hbc])

/-- Write the one-bit word `[b]` into register 0. -/
def writeBit (b : Bool) := seq (StackWords.clear (0 : Fin 7)) (push (0 : Fin 7) b)

theorem exec_writeBit (b : Bool) (r : Registers 6) :
    Exec (writeBit b) (writeBit b).start r ((r 0).length + 2 + 2)
      (true, StackMachine.set r 0 [b]) := by
  have h := exec_seq _ _ (StackWords.exec_clear (0 : Fin 7) r)
    (exec_push (0 : Fin 7) b (StackMachine.set r 0 []))
  simp only [StackWords.set_overwrite] at h
  exact h

/-- Unpack a pair and write `[true]` iff its two components are equal. -/
def eqProg := cond StackPair.unpack (cond cmpProg (writeBit true) (writeBit false)) (writeBit true)

/-- The pairs whose two components are equal (non-pairs count as `([], [])`). -/
def EqLang : Language := fun s => pairFst s = pairSnd s

theorem polyTime_eqIndicator : PolyTime (fun s => [decide (pairFst s = pairSnd s)]) := by
  refine StackCompile.polyTime_of_stack
    (compile eqProg (StackPair.unpackEncoding.sum
      (((Encoding.fin 5).sum (((Encoding.bool).sum Encoding.bool).sum
        ((Encoding.bool).sum Encoding.bool))).sum ((Encoding.bool).sum Encoding.bool))))
    (fun n => 20 * n + 40)
    (((PolynomialBound.constant 20).mul PolynomialBound.identity).add
      (PolynomialBound.constant 40)) ?_
  intro s
  obtain ⟨t, out, ht, he, hout⟩ := StackPair.unpack_runs s
  have hl := exec_length_le he s.length (initial_le_length s)
  cases hp : StackPair.decodePair s with
  | none =>
    rw [hp] at he
    have hw := exec_writeBit true out
    have he' := exec_cond StackPair.unpack (cond cmpProg (writeBit true) (writeBit false))
      (writeBit true) he (fun h => by simp at h) (fun _ => hw)
    refine ⟨_, _, ?_, compile_exec _ he', ?_⟩
    · have := hl 0; simp only at this; omega
    · have h1 : StackMachine.set out (0 : Fin 7) [true] (0 : Fin 7) =
          [true] := by simp
      exact h1.trans (by simp [pairFst, pairSnd, hp])
  | some xy =>
    obtain ⟨x, y⟩ := xy
    have hs := (StackPair.decodePair_eq_some_iff s x y).1 hp
    rw [hp, hout x y hp] at he
    obtain ⟨tc, oc, htc, hc⟩ := exec_cmp x y (StackPair.unpacked x y) rfl rfl
    have hlc := exec_length_le hc (x.length + y.length) (fun j => by
      unfold StackPair.unpacked; split
      · simp
      · split <;> simp) 0
    simp only at hlc
    have hcond : Exec (cond cmpProg (writeBit true) (writeBit false)) (.inl 0)
        (StackPair.unpacked x y) (tc + ((oc 0).length + 2 + 2))
        (true, StackMachine.set oc 0 [decide (x = y)]) := by
      cases hxy : decide (x = y) <;> rw [hxy] at hc
      · exact exec_cond _ _ _ hc (fun h => by simp at h) (fun _ => exec_writeBit false oc)
      · exact exec_cond _ _ _ hc (fun _ => exec_writeBit true oc) (fun h => by simp at h)
    have he' := exec_cond StackPair.unpack _ (writeBit true) he (fun _ => hcond)
      (fun h => by simp at h)
    refine ⟨_, _, ?_, compile_exec _ he', ?_⟩
    · subst hs
      simp only [pairWords, List.length_append, List.length_replicate, List.length_cons] at ht ⊢
      omega
    · have h1 : StackMachine.set oc (0 : Fin 7) [decide (x = y)] (0 : Fin 7) = [decide (x = y)] := by simp
      exact h1.trans (by simp [pairFst, pairSnd, hp])

theorem inP_eqLang : InP EqLang :=
  inP_of_polyTime_indicator (polyTime_congr (fun s => by
    simp only [EqLang, List.cons.injEq, and_true]; exact decide_eq_decide.2 Iff.rfl)
    polyTime_eqIndicator)

/-- **Equality of two polynomial-time maps is decidable in polynomial time.** -/
theorem inP_eq {A B : Word → Word} (hA : PolyTime A) (hB : PolyTime B) :
    InP (fun x => A x = B x) :=
  inP_of_polyRed inP_eqLang ⟨fun x => pairWords (A x) (B x), polyTime_pair hA hB,
    fun x => by simp [EqLang]⟩

/-! ### Prepending a bit -/

theorem polyTime_cons (b : Bool) : PolyTime (fun x => b :: x) := by
  refine StackCompile.polyTime_of_stack (compile (push (0 : Fin 1) b) Encoding.bool)
    (fun _ => 2) (PolynomialBound.constant 2) ?_
  intro x
  have h := compile_exec Encoding.bool (exec_push (0 : Fin 1) b (fun j => if j = 0 then x else []))
  exact ⟨2, _, Nat.le_refl _, h, rfl⟩

end PNP.Machine.Pairing
end

/-! ## Source file `CobhamLean/Machine/Arith.lean` (module `CobhamLean.Machine.Arith`). -/

section
/-!
# Word programs and bounded iteration for the single-tape machine model

For the machine model of PALOMAR-2026-10-02-000013 (copied under `CobhamLean/Vendor/`),
this file adds the following closure properties of `Complexity.PolyTime`, each proved by a stack
program compiled with `StackCompile.polyTime_of_stack`:

* `polyTime_tail`, `polyTime_reverse`, `polyTime_const`;
* `polyTime_branchHead`: case split on the first bit of the input;
* `polyTime_iterW`: **bounded iteration** `pairWords x u ↦ f^[|u|] x`, provided the iterates
  stay polynomially bounded in length.

Derived combinators (no new programs): `polyTime_branchOn` (case split on the first bit of a
computed word), `polyTime_bitCase`, `polyTime_take1`.
-/

namespace PNP.Machine.Arith

open Complexity Complexity.StackProgram PNP.Machine.Pairing
open Complexity.StackMachine (Registers)

/-! ### Normalized simulations of a polynomial-time map -/

/-- A polynomial-time map is computed by the three-register program `normalized F`, which
starts from `regs x [] []` and ends in `regs (f x) [] []`. -/
theorem normal_of_polyTime {f : Word → Word} (hf : PolyTime f) :
    ∃ F : Machine, ∃ c k, ∀ x, ∃ t, t ≤ 18 * (x.length + powerBound c k x.length + 2) ∧
      Exec (TapeToStacks.normalized F) (TapeToStacks.normalized F).start
        (TapeToStacks.regs x [] []) t (true, TapeToStacks.regs (f x) [] []) := by
  obtain ⟨F, c, k, hF⟩ := hf
  refine ⟨F, c, k, fun x => ?_⟩
  obtain ⟨tf, tape, htf, hrun, hout⟩ := hF x
  obtain ⟨s, hs, he⟩ := TapeToStacks.exec_normalized F tf x tape hrun
  rw [hout] at he
  refine ⟨s, Nat.le_trans hs ?_, he⟩
  exact Nat.mul_le_mul_left 18 (by omega)

/-! ### Tail, reverse, constants -/

theorem polyTime_tail : PolyTime List.tail := by
  refine StackCompile.polyTime_of_stack (compile (pop (0 : Fin 1)) Encoding.bool)
    (fun _ => 2) (PolynomialBound.constant 2) ?_
  intro x
  have h := compile_exec Encoding.bool (exec_pop (0 : Fin 1) (fun j => if j = 0 then x else []))
  exact ⟨2, _, Nat.le_refl _, h, rfl⟩

/-- Three transfers: `0 → 1 → 2 → 0`. -/
def revProg :=
  seq (StackWords.transfer (0 : Fin 3) 1)
    (seq (StackWords.transfer (1 : Fin 3) 2) (StackWords.transfer (2 : Fin 3) 0))

theorem polyTime_reverse : PolyTime List.reverse := by
  refine StackCompile.polyTime_of_stack
    (compile revProg ((Encoding.fin 3).sum ((Encoding.fin 3).sum (Encoding.fin 3))))
    (fun n => 6 * n + 6)
    (((PolynomialBound.constant 6).mul PolynomialBound.identity).add
      (PolynomialBound.constant 6)) ?_
  intro x
  have e1 := StackWords.exec_transfer (0 : Fin 3) 1 (by decide) (TapeToStacks.regs x [] [])
  have e2 := StackWords.exec_transfer (1 : Fin 3) 2 (by decide)
    (TapeToStacks.regs [] x.reverse [])
  have e3 := StackWords.exec_transfer (2 : Fin 3) 0 (by decide)
    (TapeToStacks.regs [] [] x)
  simp only [TapeToStacks.regs_zero, TapeToStacks.regs_one, TapeToStacks.regs_two,
    TapeToStacks.set_regs_zero, TapeToStacks.set_regs_one, TapeToStacks.set_regs_two,
    List.append_nil, List.reverse_reverse, List.length_reverse] at e1 e2 e3
  have E := exec_seq _ _ e1 (exec_seq _ _ e2 e3)
  have hc := compile_exec ((Encoding.fin 3).sum ((Encoding.fin 3).sum (Encoding.fin 3))) E
  rw [← TapeToStacks.registers_initial] at hc
  refine ⟨_, _, ?_, hc, ?_⟩
  · omega
  · rfl

theorem polyTime_nil : PolyTime (fun _ => ([] : Word)) :=
  polyTime_congr (fun x => by simp [pairFst]; rfl)
    (polyTime_comp polyTime_pairFst (polyTime_cons false))

theorem polyTime_const (c : Word) : PolyTime (fun _ => c) := by
  induction c with
  | nil => exact polyTime_nil
  | cons b c ih => exact polyTime_comp (polyTime_cons b) ih

/-! ### Case split on the first bit -/

/-- The case split on the first bit of a word. -/
def headCase {A : Type} (x : Word) (e z o : A) : A :=
  match x with
  | [] => e
  | false :: _ => z
  | true :: _ => o

open TapeToStacks in
/-- Peek at the first bit, then run the simulation of `E`, `Z` or `O`. -/
def branchProg (E Z O : Machine) :=
  peekCase (0 : Fin 3) (normalized E) (normalized Z) (normalized O)

theorem polyTime_branchHead {e z o : Word → Word} (he : PolyTime e) (hz : PolyTime z)
    (ho : PolyTime o) : PolyTime (fun x => headCase x (e x) (z x) (o x)) := by
  obtain ⟨E, c₁, k₁, hE⟩ := normal_of_polyTime he
  obtain ⟨Z, c₂, k₂, hZ⟩ := normal_of_polyTime hz
  obtain ⟨O, c₃, k₃, hO⟩ := normal_of_polyTime ho
  let enc := Encoding.unit.sum ((TapeToStacks.normalEncoding E).sum
    ((TapeToStacks.normalEncoding Z).sum (TapeToStacks.normalEncoding O)))
  refine StackCompile.polyTime_of_stack (compile (branchProg E Z O) enc)
    (fun n => 18 * (n + powerBound c₁ k₁ n + powerBound c₂ k₂ n + powerBound c₃ k₃ n + 2) + 1)
    ((((PolynomialBound.constant 18).mul ((((PolynomialBound.identity.add
      (PolynomialBound.power c₁ k₁)).add (PolynomialBound.power c₂ k₂)).add
      (PolynomialBound.power c₃ k₃)).add (PolynomialBound.constant 2))).add
      (PolynomialBound.constant 1))) ?_
  intro x
  have hinit := TapeToStacks.registers_initial x
  match x with
  | [] =>
    obtain ⟨t, ht, hx⟩ := hE []
    have h := compile_exec enc (exec_peekCase_empty (0 : Fin 3) (TapeToStacks.normalized E)
      (TapeToStacks.normalized Z) (TapeToStacks.normalized O) rfl hx)
    rw [← hinit] at h
    exact ⟨_, _, by simp at ht ⊢; omega, h, rfl⟩
  | false :: y =>
    obtain ⟨t, ht, hx⟩ := hZ (false :: y)
    have h := compile_exec enc (exec_peekCase_zero (0 : Fin 3) (TapeToStacks.normalized E)
      (TapeToStacks.normalized Z) (TapeToStacks.normalized O) rfl hx)
    rw [← hinit] at h
    exact ⟨_, _, by omega, h, rfl⟩
  | true :: y =>
    obtain ⟨t, ht, hx⟩ := hO (true :: y)
    have h := compile_exec enc (exec_peekCase_one (0 : Fin 3) (TapeToStacks.normalized E)
      (TapeToStacks.normalized Z) (TapeToStacks.normalized O) rfl hx)
    rw [← hinit] at h
    exact ⟨_, _, by omega, h, rfl⟩

/-- The first bit of a word, as a word of length at most one. -/
def take1 (x : Word) : Word := headCase x [] [false] [true]

theorem polyTime_take1 : PolyTime take1 :=
  polyTime_branchHead (polyTime_const []) (polyTime_const [false]) (polyTime_const [true])

theorem polyTime_drop2 : PolyTime (fun x : Word => x.tail.tail) :=
  polyTime_comp polyTime_tail polyTime_tail

/-- **Case split on the first bit of a computed word.** -/
theorem polyTime_branchOn {p e z o : Word → Word} (hp : PolyTime p) (he : PolyTime e)
    (hz : PolyTime z) (ho : PolyTime o) :
    PolyTime (fun x => headCase (p x) (e x) (z x) (o x)) := by
  -- `w = pairWords (take1 (p x)) x` is `0 x` if `p x = []`, else `1 0 b x` with `b` the head.
  have hw : PolyTime (fun x => pairWords (take1 (p x)) x) :=
    polyTime_pair (polyTime_comp polyTime_take1 hp) polyTime_id
  have hinner : PolyTime (fun v : Word => headCase v (z v.tail) (z v.tail) (o v.tail)) :=
    polyTime_branchHead (polyTime_comp hz polyTime_tail) (polyTime_comp hz polyTime_tail)
      (polyTime_comp ho polyTime_tail)
  have hout : PolyTime (fun w : Word => headCase w (e w.tail) (e w.tail)
      (headCase w.tail.tail (z w.tail.tail.tail) (z w.tail.tail.tail) (o w.tail.tail.tail))) :=
    polyTime_branchHead (polyTime_comp he polyTime_tail) (polyTime_comp he polyTime_tail)
      (polyTime_comp hinner polyTime_drop2)
  refine polyTime_congr (fun x => ?_) (polyTime_comp hout hw)
  rcases hpx : p x with _ | ⟨_ | _, _⟩ <;>
    simp [take1, headCase, pairWords]

/-- Case split on the first bit of a computed word, with `[]` read as `false`. -/
theorem polyTime_bitCase {p : Word → Word} {f : Bool → Word → Word} (hp : PolyTime p)
    (hf : ∀ b, PolyTime (f b)) : PolyTime (fun x => f ((p x).headD false) (x)) :=
  polyTime_congr (fun x => by rcases hpx : p x with _ | ⟨_ | _, _⟩ <;> simp [headCase])
    (polyTime_branchOn hp (hf false) (hf false) (hf true))

/-! ### Bounded iteration -/

theorem le26 : 2 ≤ 6 := by decide

/-- `iterate f n x = f^[n] x`, by recursion on `n` (outermost application last). -/
def iterate (f : Word → Word) : Nat → Word → Word
  | 0, x => x
  | n + 1, x => iterate f n (f x)

@[simp] theorem iterate_zero (f : Word → Word) (x : Word) : iterate f 0 x = x := rfl

theorem iterate_fixed {f : Word → Word} {x : Word} (h : f x = x) : ∀ n, iterate f n x = x
  | 0 => rfl
  | n + 1 => by simp only [iterate, h]; exact iterate_fixed h n

theorem merge_ge {k m : Nat} (R : Registers m) (r : Registers k) {i : Fin (m + 1)}
    (hi : ¬ i.val < k + 1) : merge R r i = R i := by
  simp [merge, hi]

theorem restrict_seven (R : Registers 6) (h1 : R 1 = []) (h2 : R 2 = []) :
    restrict le26 R = TapeToStacks.regs (R 0) [] [] := by
  funext j
  rcases TapeToStacks.fin_three_cases j with rfl | rfl | rfl
  · rfl
  · exact h1
  · exact h2

/-- The loop: one simulation of `S` on registers `0, 1, 2` per bit of the counter register 3. -/
def iterLoop (S : Machine) :=
  whileCounter (3 : Fin 7) (lift le26 (TapeToStacks.normalized S))

theorem exec_iterLoop {f : Word → Word} {S : Machine} {c k : Nat}
    (hS : ∀ x, ∃ t, t ≤ 18 * (x.length + powerBound c k x.length + 2) ∧
      Exec (TapeToStacks.normalized S) (TapeToStacks.normalized S).start
        (TapeToStacks.regs x [] []) t (true, TapeToStacks.regs (f x) [] [])) (B : Nat) :
    ∀ (u : Word) (R : Registers 6), R 1 = [] → R 2 = [] → R 3 = u →
      (∀ i, i ≤ u.length → (iterate f i (R 0)).length ≤ B) →
      ∃ t R', t ≤ u.length * (18 * (B + powerBound c k B + 2) + 1) + 2 ∧
        Exec (iterLoop S) (.inl false) R t (true, R') ∧ R' 0 = iterate f u.length (R 0) := by
  intro u
  induction u with
  | nil =>
    intro R _ _ h3 _
    exact ⟨2, R, by omega, exec_whileCounter_done _ _ R h3, rfl⟩
  | cons b u ih =>
    intro R h1 h2 h3 hB
    let R₀ := StackMachine.set R 3 u
    have hr : restrict le26 R₀ = TapeToStacks.regs (R 0) [] [] := restrict_seven R₀ h1 h2
    obtain ⟨t₀, ht₀, he₀⟩ := hS (R 0)
    have hl := exec_lift le26 he₀ R₀ hr
    let R₁ := merge R₀ (TapeToStacks.regs (f (R 0)) [] [])
    have hB' : ∀ i, i ≤ u.length → (iterate f i (R₁ 0)).length ≤ B := by
      intro i hi
      have := hB (i + 1) (by simp; omega)
      exact this
    obtain ⟨t, R', ht, he, hout⟩ := ih R₁ rfl rfl (by show merge R₀ _ 3 = u; rw [merge_ge _ _ (by decide)]; simp [R₀]) hB'
    refine ⟨t₀ + t + 1, R', ?_, exec_whileCounter_next _ _ h3 hl he, hout⟩
    have hR0 : (R 0).length ≤ B := hB 0 (by omega)
    have hpb := powerBound_mono c k hR0
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at ht ⊢
    omega

/-- Unpack `pairWords x u`, move `u` to the counter register 3, then iterate. A word that is
not a pair gives `[]`. -/
def iterProg (S : Machine) :=
  cond StackPair.unpack (seq (StackWords.transfer (1 : Fin 7) 3) (iterLoop S))
    (StackWords.clear (0 : Fin 7))

/-- `f` iterated `|u|` times on `x`, for the input `pairWords x u`. -/
def iterW (f : Word → Word) (w : Word) : Word :=
  iterate f (pairSnd w).length (pairFst w)

/-- **Bounded iteration.** If `f` is polynomial-time and its first `|u|` iterates on `x` have
length at most `B (|pairWords x u|)` for a polynomial `B`, then
`pairWords x u ↦ f^[|u|] x` is polynomial-time. -/
theorem polyTime_iterW {f : Word → Word} (hf : PolyTime f) {B : Nat → Nat}
    (hB : PolynomialBound B)
    (hlen : ∀ x u i, i ≤ u.length → (iterate f i x).length ≤ B (pairWords x u).length) :
    PolyTime (iterW f) := by
  obtain ⟨S, c, k, hS⟩ := normal_of_polyTime hf
  let enc := StackPair.unpackEncoding.sum
    (((Encoding.fin 3).sum (Encoding.bool.sum (TapeToStacks.normalEncoding S))).sum
      Encoding.bool)
  refine StackCompile.polyTime_of_stack (compile (iterProg S) enc)
    (fun n => 9 * n + 18 + ((2 * n + 2) + (n * (18 * (B n + powerBound c k (B n) + 2) + 1) + 2)))
    ((((PolynomialBound.constant 9).mul PolynomialBound.identity).add
      (PolynomialBound.constant 18)).add
      ((((PolynomialBound.constant 2).mul PolynomialBound.identity).add
      (PolynomialBound.constant 2)).add ((PolynomialBound.identity.mul
      (((PolynomialBound.constant 18).mul (((hB.add ((PolynomialBound.power c k).comp hB)).add
      (PolynomialBound.constant 2)))).add (PolynomialBound.constant 1))).add
      (PolynomialBound.constant 2)))) ?_
  intro w
  cases hp : StackPair.decodePair w with
  | none =>
    obtain ⟨T, R, hT, he, hR⟩ := exec_unpack_clear
      (seq (StackWords.transfer (1 : Fin 7) 3) (iterLoop S)) w hp
    refine ⟨T, R, by omega, compile_exec _ he, hR.trans ?_⟩
    simp [iterW, pairFst, pairSnd, hp]
  | some xy =>
    obtain ⟨x, u⟩ := xy
    have hw := (StackPair.decodePair_eq_some_iff w x u).1 hp
    obtain ⟨t, out, ht, he, hout⟩ := StackPair.unpack_runs w
    rw [hp, hout x u hp] at he
    have htr := StackWords.exec_transfer (1 : Fin 7) 3 (by decide) (StackPair.unpacked x u)
    let R := StackMachine.set (StackMachine.set (StackPair.unpacked x u) 1 []) 3
      ((StackPair.unpacked x u 1).reverse ++ StackPair.unpacked x u 3)
    have hR0 : R 0 = x := rfl
    have hR3 : R 3 = u.reverse := by simp [R, StackPair.unpacked, StackPair.input,
      StackPair.certificate]
    obtain ⟨tl, R', htl, hel, hout'⟩ := exec_iterLoop hS (B w.length) u.reverse R rfl rfl hR3
      (fun i hi => by
        rw [hR0, hw]
        exact hlen x u i (by simpa using hi))
    have hseq := exec_seq _ _ htr hel
    have he' := exec_cond StackPair.unpack _ (StackWords.clear (0 : Fin 7)) he
      (fun _ => hseq) (fun h => by simp at h)
    refine ⟨_, _, ?_, compile_exec _ he', ?_⟩
    · have hu : (StackPair.unpacked x u 1).length = u.length := rfl
      have hwl : u.length ≤ w.length := by subst hw; simp [pairWords]; omega
      simp only [List.length_reverse] at htl
      rw [hu]
      have := Nat.mul_le_mul_right (18 * (B w.length + powerBound c k (B w.length) + 2) + 1) hwl
      omega
    · refine hout'.trans ?_
      rw [hR0, List.length_reverse]
      simp [iterW, pairFst, pairSnd, hp]

/-! ### Lengths of pairs -/


theorem length_pair_le (w : Word) :
    2 * (pairFst w).length + (pairSnd w).length ≤ w.length := by
  cases h : StackPair.decodePair w with
  | none => simp [pairFst, pairSnd, h]
  | some xy =>
    obtain ⟨x, y⟩ := xy
    have hw := (StackPair.decodePair_eq_some_iff w x y).1 h
    subst hw
    simp

theorem length_pair_lt {w : Word} (hw : w ≠ []) :
    2 * (pairFst w).length + (pairSnd w).length < w.length := by
  cases h : StackPair.decodePair w with
  | none =>
    simp only [pairFst, pairSnd, h, List.length_nil]
    cases w with
    | nil => exact absurd rfl hw
    | cons _ _ => simp
  | some xy =>
    obtain ⟨x, y⟩ := xy
    have hw := (StackPair.decodePair_eq_some_iff w x y).1 h
    subst hw
    simp

/-! ### Conditionals on a polynomial-time decidable language -/

/-- **Conditional.** If `L ∈ P` and `f`, `g` are polynomial-time, so is
`x ↦ if L x then f x else g x`. -/
theorem polyTime_ite {L : Language} {f g : Word → Word} (hL : InP L) (hf : PolyTime f)
    (hg : PolyTime g) :
    PolyTime (fun x => @ite _ (L x) (Classical.propDecidable _) (f x) (g x)) := by
  have h := polyTime_bitCase (p := fun x => [@decide (L x) (Classical.propDecidable _)])
    (f := fun b x => if b then f x else g x) (polyTime_indicator_of_inP hL)
    (fun b => by cases b <;> simpa)
  refine polyTime_congr (fun x => ?_) h
  by_cases hx : L x <;> simp [hx]

/-- `P` is closed under intersection. -/
theorem inP_and {A B : Language} (hA : InP A) (hB : InP B) : InP (fun x => A x ∧ B x) := by
  apply inP_of_polyTime_indicator
  have h := polyTime_ite hA (polyTime_indicator_of_inP hB) (polyTime_const [false])
  refine polyTime_congr (fun x => ?_) h
  by_cases ha : A x <;> by_cases hb : B x <;> simp [ha, hb]

/-! ### The move loop: transfer bits from the first to the second component -/

/-- The word written for one moved bit. -/
def code (c₀ c₁ : Word) (b : Bool) : Word := if b then c₁ else c₀

/-- Move the first bit `b` of the first component to the front of the second component,
written as `code c₀ c₁ b`. If the first component is empty, do nothing. -/
def moveStep (c₀ c₁ : Word) (s : Word) : Word :=
  headCase (pairFst s) s (pairWords (pairFst s).tail (c₀ ++ pairSnd s))
    (pairWords (pairFst s).tail (c₁ ++ pairSnd s))

theorem polyTime_prependConst (c : Word) : PolyTime (fun x => c ++ x) := by
  induction c with
  | nil => exact polyTime_id
  | cons b c ih =>
    show PolyTime (fun x => b :: (c ++ x))
    exact polyTime_comp (polyTime_cons b) ih

theorem polyTime_moveStep (c₀ c₁ : Word) : PolyTime (moveStep c₀ c₁) :=
  polyTime_branchOn polyTime_pairFst polyTime_id
    (polyTime_pair (polyTime_comp polyTime_tail polyTime_pairFst)
      (polyTime_comp (polyTime_prependConst c₀) polyTime_pairSnd))
    (polyTime_pair (polyTime_comp polyTime_tail polyTime_pairFst)
      (polyTime_comp (polyTime_prependConst c₁) polyTime_pairSnd))

theorem iterate_moveStep (c₀ c₁ : Word) :
    ∀ (n : Nat) (a b : Word), iterate (moveStep c₀ c₁) n (pairWords a b) =
      pairWords (a.drop n) (((a.take n).reverse.flatMap (code c₀ c₁)) ++ b)
  | 0, a, b => by simp
  | n + 1, [], b => by
    simp only [iterate]
    rw [show moveStep c₀ c₁ (pairWords [] b) = pairWords [] b by simp [moveStep, headCase]]
    rw [iterate_moveStep c₀ c₁ n]
    simp
  | n + 1, x :: a, b => by
    simp only [iterate]
    rw [show moveStep c₀ c₁ (pairWords (x :: a) b) = pairWords a (code c₀ c₁ x ++ b) by
      cases x <;> simp [moveStep, headCase, code]]
    rw [iterate_moveStep c₀ c₁ n]
    simp

theorem length_moveStep (c₀ c₁ : Word) (s : Word) :
    (moveStep c₀ c₁ s).length ≤ s.length + c₀.length + c₁.length := by
  have h := length_pair_le s
  unfold moveStep
  rcases hp : pairFst s with _ | ⟨_ | _, t⟩ <;> simp [headCase, pairWords] <;>
    rw [hp] at h <;> simp at h <;> omega

theorem length_iterate_moveStep (c₀ c₁ : Word) :
    ∀ (n : Nat) (s : Word),
      (iterate (moveStep c₀ c₁) n s).length ≤ s.length + n * (c₀.length + c₁.length)
  | 0, s => by simp
  | n + 1, s => by
    simp only [iterate]
    have h1 := iterate_moveStep c₀ c₁
    have h2 := length_iterate_moveStep c₀ c₁ n (moveStep c₀ c₁ s)
    have h3 := length_moveStep c₀ c₁ s
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- The move loop run `|u|` times on `pairWords a b`, as a polynomial-time map of
`pairWords (pairWords a b) u`. -/
theorem polyTime_iterMove (c₀ c₁ : Word) : PolyTime (iterW (moveStep c₀ c₁)) :=
  polyTime_iterW (polyTime_moveStep c₀ c₁)
    ((PolynomialBound.constant (1 + c₀.length + c₁.length)).mul PolynomialBound.identity)
    (fun x u i hi => by
      have h := length_iterate_moveStep c₀ c₁ i x
      simp only [pairWords_length]
      set N := 2 * x.length + 1 + u.length
      set C := c₀.length + c₁.length
      have h4 : i * C ≤ N * C := Nat.mul_le_mul_right _ (by omega)
      have h5 : (1 + c₀.length + c₁.length) * N = N + N * C := by simp only [C]; ring
      omega)

/-- `pairWords a b ↦ (a.flatMap (code c₀ c₁)) ++ b`. -/
theorem polyTime_flatMapAppend (c₀ c₁ : Word) :
    PolyTime (fun w => (pairFst w).flatMap (code c₀ c₁) ++ pairSnd w) := by
  have h := polyTime_comp polyTime_pairSnd (polyTime_comp (polyTime_iterMove c₀ c₁)
    (polyTime_pair (polyTime_pair (polyTime_comp polyTime_reverse polyTime_pairFst)
      polyTime_pairSnd) polyTime_pairFst))
  refine polyTime_congr (fun w => ?_) h
  simp [iterW, iterate_moveStep, List.take_of_length_le]

/-- **Concatenation**: `pairWords a b ↦ a ++ b`. -/
theorem polyTime_append : PolyTime (fun w => pairFst w ++ pairSnd w) :=
  polyTime_congr (fun w => by
    congr 1
    induction pairFst w with
    | nil => rfl
    | cons b l ih => cases b <;> simp [code, ih])
    (polyTime_flatMapAppend [false] [true])

/-- Concatenation of two polynomial-time maps. -/
theorem PolyTime.append {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => f x ++ g x) :=
  polyTime_congr (fun x => by simp) (polyTime_comp polyTime_append (polyTime_pair hf hg))

/-- **Truncation**: `pairWords n x ↦ x.take |n|`. -/
theorem polyTime_take : PolyTime (fun w => (pairSnd w).take (pairFst w).length) := by
  have h := polyTime_comp polyTime_reverse (polyTime_comp polyTime_pairSnd
    (polyTime_comp (polyTime_iterMove [false] [true])
      (polyTime_pair (polyTime_pair polyTime_pairSnd (polyTime_const [])) polyTime_pairFst)))
  refine polyTime_congr (fun w => ?_) h
  simp only [iterW, pairFst_pairWords, pairSnd_pairWords, iterate_moveStep, List.append_nil]
  generalize ((pairSnd w).take (pairFst w).length) = l
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [code] at ih ⊢ <;> exact ih

/-- **Unary length**: `x ↦ 1^{|x|}`. -/
theorem polyTime_unaryLength : PolyTime (fun x : Word => List.replicate x.length true) := by
  have h := polyTime_comp (polyTime_flatMapAppend [true] [true])
    (polyTime_pair polyTime_id (polyTime_const []))
  refine polyTime_congr (fun x => ?_) h
  simp only [pairFst_pairWords, pairSnd_pairWords, List.append_nil]
  induction x with
  | nil => rfl
  | cons b l ih => cases b <;> simp [code, ih, List.replicate_succ]

/-- `|A x| ≤ |B x|` is decidable in polynomial time for polynomial-time `A`, `B`. -/
theorem inP_length_le {A B : Word → Word} (hA : PolyTime A) (hB : PolyTime B) :
    InP (fun x => (A x).length ≤ (B x).length) := by
  have hA' : PolyTime (fun x => (List.replicate (B x).length true).take (A x).length) :=
    polyTime_congr (fun x => by simp)
      (polyTime_comp polyTime_take (polyTime_pair hA (polyTime_comp polyTime_unaryLength hB)))
  have h := inP_eq hA' (polyTime_comp polyTime_unaryLength hA)
  convert h using 2 with x
  simp only [List.take_replicate]
  constructor
  · intro hle; rw [Nat.min_eq_left hle]
  · intro he
    have := congrArg List.length he
    simp at this
    omega

/-- **Unary product**: `pairWords u v ↦ 1^{|u| |v|}`. -/
theorem polyTime_unaryMul :
    PolyTime (fun w => List.replicate ((pairFst w).length * (pairSnd w).length) true) := by
  -- the state `pairWords acc u`; one step appends `1^{|u|}` to `acc`
  let step := fun s : Word => pairWords (pairFst s ++ List.replicate (pairSnd s).length true)
    (pairSnd s)
  have hstep : PolyTime step := polyTime_pair
    (PolyTime.append polyTime_pairFst (polyTime_comp polyTime_unaryLength polyTime_pairSnd))
    polyTime_pairSnd
  have hit : ∀ n acc u, iterate step n (pairWords acc u) =
      pairWords (acc ++ List.replicate (n * u.length) true) u := by
    intro n
    induction n with
    | zero => intro acc u; simp
    | succ n ih =>
      intro acc u
      simp only [iterate, step, pairFst_pairWords, pairSnd_pairWords]
      rw [ih, List.append_assoc, ← List.replicate_add]
      congr 3
      ring
  have hany : ∀ i s, iterate step (i + 1) s =
      pairWords (pairFst s ++ List.replicate ((i + 1) * (pairSnd s).length) true) (pairSnd s) := by
    intro i s
    simp only [iterate]
    rw [hit, List.append_assoc, ← List.replicate_add]
    congr 3
    ring
  have hlen : ∀ x u i, i ≤ u.length →
      (iterate step i x).length ≤ 2 * (pairWords x u).length * (pairWords x u).length +
        (5 * (pairWords x u).length + 1) := by
    intro x u i hi
    set N := (pairWords x u).length
    have hN : x.length + u.length ≤ N := by simp [N]; omega
    rcases i with _ | i
    · simp only [iterate]; omega
    · rw [hany]
      have h1 := length_pair_le x
      simp only [pairWords_length, List.length_append, List.length_replicate]
      have h2 : (i + 1) * (pairSnd x).length ≤ (N + 1) * N :=
        Nat.mul_le_mul (by omega) (by omega)
      have h3 : (N + 1) * N = N * N + N := by ring
      have h4 : 2 * N * N = 2 * (N * N) := by ring
      omega
  have hiter := polyTime_iterW hstep
    ((((PolynomialBound.constant 2).mul PolynomialBound.identity).mul
      PolynomialBound.identity).add (((PolynomialBound.constant 5).mul
      PolynomialBound.identity).add (PolynomialBound.constant 1))) hlen
  have h := polyTime_comp polyTime_pairFst (polyTime_comp hiter
    (polyTime_pair (polyTime_pair (polyTime_const []) polyTime_pairFst) polyTime_pairSnd))
  refine polyTime_congr (fun w => ?_) h
  simp only [iterW, pairFst_pairWords, pairSnd_pairWords, hit, List.nil_append]
  rw [Nat.mul_comm]

end PNP.Machine.Arith
end

/-! ## Source file `CobhamLean/Machine/Loops.lean` (module `CobhamLean.Machine.Loops`). -/

section
/-!
# Accumulator loops

A loop on states `pairWords a c`, where one round replaces the *static part* `a` by `g a`
(never longer) and the *accumulator* `c` by `h (pairWords a c)` (longer by at most `q(|a|)`),
is polynomial-time when run `|u|` times (`polyTime_accLoop`). Also: `polyTime_drop`, and the
unary reader `readOnes` (leading `1`s of a word).
-/

namespace PNP.Machine.Loops

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith

/-- One round of an accumulator loop. -/
def accStep (g h : Word → Word) (s : Word) : Word := pairWords (g (pairFst s)) (h s)

theorem polyTime_accStep {g h : Word → Word} (hg : PolyTime g) (hh : PolyTime h) :
    PolyTime (accStep g h) :=
  polyTime_pair (polyTime_comp hg polyTime_pairFst) hh

theorem iterate_succ_apply' (f : Word → Word) : ∀ (n : ℕ) (x : Word),
    iterate f (n + 1) x = f (iterate f n x)
  | 0, x => rfl
  | n + 1, x => by
    show iterate f (n + 1) (f x) = f (iterate f n (f x))
    exact iterate_succ_apply' f n (f x)

section Bounds

variable {g h : Word → Word} {q : ℕ → ℕ}

theorem accStep_bounds (hgl : ∀ a, (g a).length ≤ a.length) (hqm : Monotone q)
    (hhl : ∀ s, (h s).length ≤ (pairSnd s).length + q (pairFst s).length) :
    ∀ (n : ℕ) (x : Word),
      (pairFst (iterate (accStep g h) n x)).length ≤ (pairFst x).length ∧
      (pairSnd (iterate (accStep g h) n x)).length ≤ (pairSnd x).length + n * q (pairFst x).length
  | 0, x => by simp
  | n + 1, x => by
    simp only [iterate]
    obtain ⟨h1, h2⟩ := accStep_bounds hgl hqm hhl n (accStep g h x)
    simp only [accStep, pairFst_pairWords, pairSnd_pairWords] at h1 h2 ⊢
    have hg := hgl (pairFst x)
    have hh := hhl x
    have hq := hqm hg
    refine ⟨le_trans h1 hg, ?_⟩
    have : n * q (g (pairFst x)).length ≤ n * q (pairFst x).length := Nat.mul_le_mul_left n hq
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem iterate_accStep_succ (n : ℕ) (x : Word) :
    iterate (accStep g h) (n + 1) x = pairWords (pairFst (iterate (accStep g h) (n + 1) x))
      (pairSnd (iterate (accStep g h) (n + 1) x)) := by
  rw [iterate_succ_apply']
  simp [accStep]

end Bounds

/-- **Accumulator loops are polynomial-time.** -/
theorem polyTime_accLoop {g h : Word → Word} {q : ℕ → ℕ} (hg : PolyTime g) (hh : PolyTime h)
    (hgl : ∀ a, (g a).length ≤ a.length) (hq : PolynomialBound q) (hqm : Monotone q)
    (hhl : ∀ s, (h s).length ≤ (pairSnd s).length + q (pairFst s).length) :
    PolyTime (iterW (accStep g h)) := by
  refine polyTime_iterW (polyTime_accStep hg hh)
    (B := fun n => n + 1 + n * q n)
    ((PolynomialBound.identity.add (PolynomialBound.constant 1)).add
      (PolynomialBound.identity.mul hq)) (fun x u i hi => ?_)
  have hx := length_pair_le x
  have hN : x.length + u.length ≤ (pairWords x u).length := by simp; omega
  set N := (pairWords x u).length
  have hqN : q (pairFst x).length ≤ q N := hqm (by omega)
  have hiq : i * q (pairFst x).length ≤ N * q N := Nat.mul_le_mul (by omega) hqN
  rcases i with _ | i
  · simp only [iterate]; omega
  · obtain ⟨h1, h2⟩ := accStep_bounds hgl hqm hhl (i + 1) x
    rw [iterate_accStep_succ]
    simp only [pairWords_length]
    omega

/-! ### Dropping a prefix -/

/-- `pairWords n x ↦ x.drop |n|`. -/
theorem polyTime_drop : PolyTime (fun w => (pairSnd w).drop (pairFst w).length) := by
  have h := polyTime_comp polyTime_pairFst (polyTime_comp (polyTime_iterMove [false] [true])
    (polyTime_pair (polyTime_pair polyTime_pairSnd (polyTime_const [])) polyTime_pairFst))
  refine polyTime_congr (fun w => ?_) h
  simp [iterW, iterate_moveStep]

theorem PolyTime.drop {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => (g x).drop (f x).length) :=
  polyTime_congr (fun x => by simp) (polyTime_comp polyTime_drop (polyTime_pair hf hg))

theorem PolyTime.take {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => (g x).take (f x).length) :=
  polyTime_congr (fun x => by simp) (polyTime_comp polyTime_take (polyTime_pair hf hg))

/-! ### Reading leading ones -/

/-- Static part: drop a leading `1`. -/
def onesG (a : Word) : Word := headCase a a a a.tail
/-- Accumulator: count a leading `1`. -/
def onesH (s : Word) : Word := headCase (pairFst s) (pairSnd s) (pairSnd s) (true :: pairSnd s)

theorem iterate_ones : ∀ (n : ℕ) (a c : Word),
    iterate (accStep onesG onesH) n (pairWords a c) =
      pairWords ((a.take n).dropWhile id ++ a.drop n)
        (List.replicate ((a.take n).takeWhile id).length true ++ c)
  | 0, a, c => by simp
  | n + 1, [], c => by
    simp only [iterate]
    rw [show accStep onesG onesH (pairWords [] c) = pairWords [] c by
      simp [accStep, onesG, onesH, headCase]]
    rw [iterate_ones n]; simp
  | n + 1, false :: a, c => by
    simp only [iterate]
    rw [show accStep onesG onesH (pairWords (false :: a) c) = pairWords (false :: a) c by
      simp [accStep, onesG, onesH, headCase]]
    rw [iterate_ones n]
    rcases n with _ | n <;> simp
  | n + 1, true :: a, c => by
    simp only [iterate]
    rw [show accStep onesG onesH (pairWords (true :: a) c) = pairWords a (true :: c) by
      simp [accStep, onesG, onesH, headCase]]
    rw [iterate_ones n]
    simp [List.replicate_succ']

/-- The leading ones of `x` (as a word of ones) and the rest after them. -/
theorem polyTime_ones :
    PolyTime (fun x : Word => pairWords (x.dropWhile id)
      (List.replicate (x.takeWhile id).length true)) := by
  have hl := polyTime_accLoop (q := fun _ => 1) (g := onesG) (h := onesH)
    (polyTime_branchHead polyTime_id polyTime_id polyTime_tail)
    (polyTime_branchOn polyTime_pairFst polyTime_pairSnd polyTime_pairSnd
      (polyTime_comp (polyTime_cons true) polyTime_pairSnd))
    (fun a => by rcases a with _ | ⟨_ | _, _⟩ <;> simp [onesG, headCase])
    (PolynomialBound.constant 1) (fun _ _ _ => le_rfl)
    (fun s => by rcases hs : pairFst s with _ | ⟨_ | _, _⟩ <;> simp [onesH, headCase, hs])
  refine polyTime_congr (fun x => ?_) (polyTime_comp hl
    (polyTime_pair (polyTime_pair polyTime_id (polyTime_const [])) polyTime_id))
  simp [iterW, iterate_ones]

/-! ### Bounded repetition -/

theorem polyTime_iterate_const {f : Word → Word} (hf : PolyTime f) :
    ∀ K : ℕ, PolyTime (iterate f K)
  | 0 => polyTime_congr (fun x => rfl) polyTime_id
  | K + 1 => by
    show PolyTime (fun x => iterate f K (f x))
    exact polyTime_comp (polyTime_iterate_const hf K) hf

/-- Run `f` at most `K` times: `min |c x| K` times, from `t x`. -/
theorem polyTime_iterateMin {f c t : Word → Word} (hf : PolyTime f) (hc : PolyTime c)
    (ht : PolyTime t) : ∀ K : ℕ, PolyTime (fun x => iterate f (min (c x).length K) (t x))
  | 0 => polyTime_congr (fun x => by simp) ht
  | K + 1 => by
    have h := polyTime_ite (L := fun x => (c x).length ≤ (List.replicate K true).length)
      (inP_length_le hc (polyTime_const _)) (polyTime_iterateMin hf hc ht K)
      (polyTime_comp (polyTime_iterate_const hf (K + 1)) ht)
    refine polyTime_congr (fun x => ?_) h
    simp only [List.length_replicate]
    split
    · rename_i h
      rw [Nat.min_eq_left h, Nat.min_eq_left (by omega)]
    · rename_i h
      rw [Nat.min_eq_right (by omega)]

/-! ### Guarded pair maps -/

/-- `f a`, except that `[]` stays `[]`. -/
def guard0 (f : Word → Word) (a : Word) : Word := headCase a [] (f a) (f a)

theorem polyTime_guard0 {f : Word → Word} (hf : PolyTime f) : PolyTime (guard0 f) :=
  polyTime_branchOn polyTime_id (polyTime_const []) hf hf

theorem guard0_of_ne {f : Word → Word} {a : Word} (h : a ≠ []) : guard0 f a = f a := by
  rcases a with _ | ⟨_ | _, _⟩
  · exact absurd rfl h
  · rfl
  · rfl

theorem guard0_pairWords (f : Word → Word) (x y : Word) :
    guard0 f (pairWords x y) = f (pairWords x y) :=
  guard0_of_ne (by simp [pairWords])

/-- Keep the first component, shrink the second. -/
theorem length_guard0_le {f : Word → Word} (hf : ∀ a, (pairSnd (f a)).length ≤ (pairSnd a).length)
    (hf' : ∀ a, pairFst (f a) = pairFst a) (hp : ∀ a, f a = pairWords (pairFst (f a)) (pairSnd (f a)))
    (a : Word) : (guard0 f a).length ≤ a.length := by
  rcases a with _ | ⟨b, a⟩
  · rfl
  · rw [guard0_of_ne (by simp), hp, pairWords_length, hf']
    have h1 := length_pair_lt (w := b :: a) (by simp)
    have h2 := hf (b :: a)
    omega

/-! ### Concatenation over a range -/

section FlatMapRange

variable {F c : Word → Word}

/-- Shrink the counter. -/
def frG (a : Word) : Word := guard0 (fun a => pairWords (pairFst a) (pairSnd a).tail) a

/-- The current index, as a unary word. -/
def frK (a : Word) : Word :=
  List.replicate ((pairSnd (pairFst a)).drop (pairSnd a).length).length true

/-- Append the entry of the current index. -/
def frH (F : Word → Word) (s : Word) : Word :=
  pairSnd s ++ F (pairWords (pairFst (pairFst (pairFst s))) (frK (pairFst s)))

theorem iterate_fr (x : Word) (N : ℕ) : ∀ (k j : ℕ) (acc : Word), j + k ≤ N →
    iterate (accStep frG (frH F)) k
        (pairWords (pairWords (pairWords x (List.replicate N true))
          (List.replicate (N - j) true)) acc) =
      pairWords (pairWords (pairWords x (List.replicate N true))
          (List.replicate (N - j - k) true))
        (acc ++ (List.range' j k).flatMap (fun i => F (pairWords x (List.replicate i true))))
  | 0, j, acc, _ => by simp
  | k + 1, j, acc, h => by
    simp only [iterate]
    have hs : accStep frG (frH F) (pairWords (pairWords (pairWords x (List.replicate N true))
          (List.replicate (N - j) true)) acc) =
        pairWords (pairWords (pairWords x (List.replicate N true))
          (List.replicate (N - (j + 1)) true))
          (acc ++ F (pairWords x (List.replicate j true))) := by
      have e1 : N - (N - j) = j := by omega
      have e2 : N - j - 1 = N - (j + 1) := by omega
      simp only [accStep, frG, frH, frK, guard0_pairWords, pairFst_pairWords, pairSnd_pairWords,
        List.tail_replicate, List.drop_replicate, List.length_replicate, e1, e2]
    rw [hs, iterate_fr x N k (j + 1) _ (by omega), List.range'_succ, List.flatMap_cons,
      List.append_assoc]
    rw [show N - (j + 1) - k = N - j - (k + 1) by omega]

/-- **Concatenating the entries `F (x, 1^k)` for `k < |c x|` is polynomial-time**, if every
entry has polynomial length. -/
theorem polyTime_flatMapRange (hF : PolyTime F) (hc : PolyTime c) {q : ℕ → ℕ}
    (hq : PolynomialBound q) (hqm : Monotone q)
    (hlen : ∀ x k, (F (pairWords x (List.replicate k true))).length ≤ q (x.length + k)) :
    PolyTime (fun x => (List.range (c x).length).flatMap
      (fun k => F (pairWords x (List.replicate k true)))) := by
  have hG : PolyTime frG :=
    polyTime_guard0 (polyTime_pair polyTime_pairFst (polyTime_comp polyTime_tail polyTime_pairSnd))
  have hK : PolyTime frK := by
    unfold frK
    exact polyTime_comp polyTime_unaryLength
      (PolyTime.drop polyTime_pairSnd (polyTime_comp polyTime_pairSnd polyTime_pairFst))
  have hH : PolyTime (frH F) := by
    unfold frH
    exact PolyTime.append polyTime_pairSnd (polyTime_comp hF (polyTime_pair
      (polyTime_comp polyTime_pairFst (polyTime_comp polyTime_pairFst polyTime_pairFst))
      (polyTime_comp hK polyTime_pairFst)))
  have hloop := polyTime_accLoop hG hH (q := fun n => q (n + n))
    (fun a => length_guard0_le (fun a => by simp) (fun a => by simp) (fun a => by simp) a)
    (hq.comp (PolynomialBound.identity.add PolynomialBound.identity))
    (fun m n hmn => hqm (by omega))
    (fun s => by
      set a := pairFst s
      set x := pairFst (pairFst a)
      set k := ((pairSnd (pairFst a)).drop (pairSnd a).length).length
      have h1 := hlen x k
      have l1 := length_pair_le a
      have l2 := length_pair_le (pairFst a)
      have l3 : k ≤ (pairSnd (pairFst a)).length := by simp [k]
      have hx : x.length = (pairFst (pairFst a)).length := rfl
      have h2 := hqm (show x.length + k ≤ a.length + a.length by omega)
      simp only [frH, frK, List.length_append]
      exact Nat.add_le_add_left (h1.trans h2) _)
  have hstart : PolyTime (fun x => pairWords (pairWords (pairWords (pairWords x
      (List.replicate (c x).length true)) (List.replicate (c x).length true)) [])
      (List.replicate (c x).length true)) :=
    polyTime_pair (polyTime_pair (polyTime_pair (polyTime_pair polyTime_id
      (polyTime_comp polyTime_unaryLength hc)) (polyTime_comp polyTime_unaryLength hc))
      (polyTime_const [])) (polyTime_comp polyTime_unaryLength hc)
  refine polyTime_congr (fun x => ?_) (polyTime_comp polyTime_pairSnd (polyTime_comp hloop hstart))
  have := iterate_fr (F := F) x (c x).length (c x).length 0 [] (by omega)
  simp only [Nat.sub_zero] at this
  simp only [iterW, pairFst_pairWords, pairSnd_pairWords, List.length_replicate, this,
    List.nil_append, List.range_eq_range']

end FlatMapRange

end PNP.Machine.Loops
end

/-! ## Source file `CobhamLean/Machine/Cobham.lean` (module `CobhamLean.Machine.Cobham`). -/

section
/-!
# Cobham's machine-free class, and its inclusion in `PolyTime`

Cobham's class of polynomial-time functions is the least class of functions containing a few
base functions and closed under composition and *limited recursion on notation*. This file
gives a unary presentation over binary words, where several arguments are packed with the
vendored pairing `pairWords` and unpacked with `pairFst`, `pairSnd`:

* base functions: the identity, the constant `[]`, the two successors `x ↦ b :: x`, the two
  projections `pairFst`, `pairSnd`, and the smash function `smash`
  (`pairWords x y ↦ 1^{|x| |y|}`);
* closure under composition and under pairing `x ↦ pairWords (f x) (g x)`;
* limited recursion on notation (`recNotation`): from `g`, `h₀`, `h₁` define
  `F y [] = g y` and `F y (b :: x) = h_b (pairWords x (pairWords y (F y x)))`, allowed when
  `|F y x| ≤ |k (pairWords x y)|` for some `k` in the class.

The main result is `polyTime_of_cobham : Cobham f → PolyTime f`. The recursion step is
compiled with the bounded-iteration combinator `Arith.polyTime_iterW`; to keep every iterate
short (on all inputs, not only on reachable states) each round truncates the accumulator to
the length of the bounding function `k`, which by the side condition changes nothing on the
reachable states.

The converse inclusion `PolyTime f → Cobham f` is `cobham_of_polyTime` in
`Machine/CobhamConverse.lean`, which also states Cobham's theorem `cobham_iff_polyTime`.
-/

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith PNP.Machine.Loops

/-! ### The class -/

/-- Limited recursion on notation, as a function of the parameter `y` and the recursion
argument `x`: `F y [] = g y` and `F y (b :: x) = h_b (pairWords x (pairWords y (F y x)))`. -/
def recNotation (g h₀ h₁ : Word → Word) (y : Word) : Word → Word
  | [] => g y
  | false :: x => h₀ (pairWords x (pairWords y (recNotation g h₀ h₁ y x)))
  | true :: x => h₁ (pairWords x (pairWords y (recNotation g h₀ h₁ y x)))

/-- The smash function, in unary: `pairWords x y ↦ 1^{|x| |y|}`. Only the length of the value
matters; Cobham's `x # y = 2^{|x| |y|}` has length `|x| |y| + 1`. -/
def smash (w : Word) : Word := List.replicate ((pairFst w).length * (pairSnd w).length) true

/-- **Cobham's class** (unary presentation with pairing): the least class of word functions
containing the identity, `[]`, the successors `b :: ·`, the projections `pairFst`, `pairSnd`
and `smash`, closed under composition, pairing, and limited recursion on notation bounded by
a member of the class. -/
inductive Cobham : (Word → Word) → Prop
  | id : Cobham fun x => x
  | nil : Cobham fun _ => []
  | cons (b : Bool) : Cobham fun x => b :: x
  | fst : Cobham pairFst
  | snd : Cobham pairSnd
  | smash : Cobham smash
  | comp {f g : Word → Word} : Cobham f → Cobham g → Cobham fun x => f (g x)
  | pair {f g : Word → Word} : Cobham f → Cobham g → Cobham fun x => pairWords (f x) (g x)
  | lrn {g h₀ h₁ k : Word → Word} : Cobham g → Cobham h₀ → Cobham h₁ → Cobham k →
      (∀ x y, (recNotation g h₀ h₁ y x).length ≤ (k (pairWords x y)).length) →
      Cobham fun w => recNotation g h₀ h₁ (pairSnd w) (pairFst w)

/-! ### Output lengths of polynomial-time maps -/

/-- A polynomial-time map has polynomially bounded output length. -/
theorem PolyTime.length_le {f : Word → Word} (hf : PolyTime f) :
    ∃ c e, ∀ x, (f x).length ≤ x.length + 2 * powerBound c e x.length := by
  obtain ⟨M, c, e, hM⟩ := hf
  refine ⟨c, e, fun x => ?_⟩
  obtain ⟨t, tape, ht, hr, ho⟩ := hM x
  have hl := runInput_output_length_le M t x (true, tape) hr
  simp only at hl
  rw [← ho]
  omega

/-! ### The recursion state -/

section State

/-- Remaining recursion bits (reversed), the processed suffix, the parameter, the value. -/
def sR (st : Word) : Word := pairFst st
def sS (st : Word) : Word := pairFst (pairSnd st)
def sY (st : Word) : Word := pairFst (pairSnd (pairSnd st))
def sA (st : Word) : Word := pairSnd (pairSnd (pairSnd st))

theorem polyTime_sR : PolyTime sR := polyTime_pairFst
theorem polyTime_sS : PolyTime sS :=
  polyTime_congr (f := fun w => pairFst (pairSnd w)) (fun _ => rfl)
    (polyTime_comp polyTime_pairFst polyTime_pairSnd)
theorem polyTime_sY : PolyTime sY :=
  polyTime_congr (f := fun w => pairFst (pairSnd (pairSnd w))) (fun _ => rfl)
  (polyTime_comp polyTime_pairFst (polyTime_comp polyTime_pairSnd polyTime_pairSnd))
theorem polyTime_sA : PolyTime sA :=
  polyTime_congr (f := fun w => pairSnd (pairSnd (pairSnd w))) (fun _ => rfl)
  (polyTime_comp polyTime_pairSnd (polyTime_comp polyTime_pairSnd polyTime_pairSnd))

variable (h₀ h₁ k : Word → Word)

/-- One recursion round with the bit `b`: move `b` from the remaining bits to the processed
suffix and apply `h_b`, truncated to the length of `k (pairWords (b :: s) y)`. -/
def stepWith (b : Bool) (st : Word) : Word :=
  pairWords (sR st).tail (pairWords (b :: sS st) (pairWords (sY st)
    ((cond b h₁ h₀ (pairWords (sS st) (pairWords (sY st) (sA st)))).take
      (k (pairWords (b :: sS st) (sY st))).length)))

/-- One recursion round, with the first remaining bit (`[]` read as `false`). -/
def recStep (st : Word) : Word := stepWith h₀ h₁ k ((sR st).headD false) st

variable {h₀ h₁ k}

theorem polyTime_stepWith (hh₀ : PolyTime h₀) (hh₁ : PolyTime h₁) (hk : PolyTime k)
    (b : Bool) : PolyTime (stepWith h₀ h₁ k b) := by
  have hS' : PolyTime (fun st => b :: sS st) := polyTime_comp (polyTime_cons b) polyTime_sS
  have hK : PolyTime (fun st => k (pairWords (b :: sS st) (sY st))) :=
    polyTime_comp hk (polyTime_pair hS' polyTime_sY)
  have hz : PolyTime (fun st => pairWords (sS st) (pairWords (sY st) (sA st))) :=
    polyTime_pair polyTime_sS (polyTime_pair polyTime_sY polyTime_sA)
  have hH : PolyTime (fun st => cond b h₁ h₀ (pairWords (sS st) (pairWords (sY st) (sA st)))) := by
    cases b
    · exact polyTime_comp hh₀ hz
    · exact polyTime_comp hh₁ hz
  exact polyTime_pair (polyTime_comp polyTime_tail polyTime_sR)
    (polyTime_pair hS' (polyTime_pair polyTime_sY (PolyTime.take hK hH)))

theorem polyTime_recStep (hh₀ : PolyTime h₀) (hh₁ : PolyTime h₁) (hk : PolyTime k) :
    PolyTime (recStep h₀ h₁ k) :=
  polyTime_bitCase polyTime_sR (polyTime_stepWith hh₀ hh₁ hk)

@[simp] theorem sR_stepWith (b : Bool) (st : Word) : sR (stepWith h₀ h₁ k b st) = (sR st).tail := by
  simp [stepWith, sR]

@[simp] theorem sS_stepWith (b : Bool) (st : Word) :
    sS (stepWith h₀ h₁ k b st) = b :: sS st := by
  simp [stepWith, sS]

@[simp] theorem sY_stepWith (b : Bool) (st : Word) : sY (stepWith h₀ h₁ k b st) = sY st := by
  simp [stepWith, sY]

theorem length_sA_stepWith (b : Bool) (st : Word) :
    (sA (stepWith h₀ h₁ k b st)).length ≤ (k (pairWords (b :: sS st) (sY st))).length := by
  simp only [stepWith, sA, pairSnd_pairWords, List.length_take]
  omega

theorem length_stepWith (b : Bool) (st : Word) :
    (stepWith h₀ h₁ k b st).length ≤ 2 * (sR st).length + 1 + (2 * ((sS st).length + 1) + 1 +
      (2 * (sY st).length + 1 + (k (pairWords (b :: sS st) (sY st))).length)) := by
  simp only [stepWith, pairWords_length, List.length_take, List.length_tail, List.length_cons]
  omega

/-- Iterates of `recStep` keep the parameter, never lengthen the remaining bits, and lengthen
the processed suffix by one per round. -/
theorem iterate_recStep_fields (st : Word) : ∀ i : ℕ,
    (sR (iterate (recStep h₀ h₁ k) i st)).length ≤ (sR st).length ∧
    (sS (iterate (recStep h₀ h₁ k) i st)).length = (sS st).length + i ∧
    sY (iterate (recStep h₀ h₁ k) i st) = sY st
  | 0 => by simp
  | i + 1 => by
    obtain ⟨h1, h2, h3⟩ := iterate_recStep_fields st i
    rw [Loops.iterate_succ_apply']
    simp only [recStep, sR_stepWith, sS_stepWith, sY_stepWith, List.length_tail,
      List.length_cons]
    exact ⟨by omega, by omega, h3⟩

end State

/-! ### Correctness of the iteration -/

section Correct

variable {g h₀ h₁ k : Word → Word}

theorem recStep_state (hb : ∀ x y, (recNotation g h₀ h₁ y x).length ≤ (k (pairWords x y)).length)
    (b : Bool) (r s y : Word) :
    recStep h₀ h₁ k (pairWords (b :: r) (pairWords s (pairWords y (recNotation g h₀ h₁ y s)))) =
      pairWords r (pairWords (b :: s) (pairWords y (recNotation g h₀ h₁ y (b :: s)))) := by
  have hb' := hb (b :: s) y
  cases b <;>
  · simp only [recStep, stepWith, sR, sS, sY, sA, pairFst_pairWords, pairSnd_pairWords,
      List.headD_cons, List.tail_cons, Bool.cond_false, Bool.cond_true]
    simp only [recNotation] at hb' ⊢
    rw [List.take_of_length_le hb']

theorem iterate_recStep_state
    (hb : ∀ x y, (recNotation g h₀ h₁ y x).length ≤ (k (pairWords x y)).length) (y : Word) :
    ∀ r s : Word, iterate (recStep h₀ h₁ k) r.length
      (pairWords r (pairWords s (pairWords y (recNotation g h₀ h₁ y s)))) =
      pairWords [] (pairWords (r.reverse ++ s) (pairWords y (recNotation g h₀ h₁ y (r.reverse ++ s))))
  | [], s => rfl
  | b :: r, s => by
    simp only [List.length_cons, iterate]
    rw [recStep_state hb, iterate_recStep_state hb y r (b :: s)]
    simp

end Correct

/-! ### Limited recursion on notation is polynomial-time -/

/-- **Limited recursion on notation preserves polynomial time.** -/
theorem polyTime_recNotation {g h₀ h₁ k : Word → Word} (hg : PolyTime g) (hh₀ : PolyTime h₀)
    (hh₁ : PolyTime h₁) (hk : PolyTime k)
    (hb : ∀ x y, (recNotation g h₀ h₁ y x).length ≤ (k (pairWords x y)).length) :
    PolyTime (fun w => recNotation g h₀ h₁ (pairSnd w) (pairFst w)) := by
  obtain ⟨c, e, hkl⟩ := PolyTime.length_le hk
  let KB : ℕ → ℕ := fun n => n + 2 * powerBound c e n
  have hKB : Monotone KB := fun a b hab => by
    have := powerBound_mono c e hab
    simp only [KB]
    omega
  have hlin : PolynomialBound (fun N => 3 * N + 1) :=
    ((PolynomialBound.constant 3).mul PolynomialBound.identity).add (PolynomialBound.constant 1)
  have hB : PolynomialBound (fun N => 7 * N + 3 + ((3 * N + 1) + 2 * powerBound c e (3 * N + 1))) :=
    (((PolynomialBound.constant 7).mul PolynomialBound.identity).add
      (PolynomialBound.constant 3)).add
      (hlin.add ((PolynomialBound.constant 2).mul ((PolynomialBound.power c e).comp hlin)))
  have hlen : ∀ X u i, i ≤ u.length → (iterate (recStep h₀ h₁ k) i X).length ≤
      7 * (pairWords X u).length + 3 +
        ((3 * (pairWords X u).length + 1) +
          2 * powerBound c e (3 * (pairWords X u).length + 1)) := by
    intro X u i hi
    set N := (pairWords X u).length
    have hN : X.length + u.length ≤ N := by simp [N]; omega
    have hX1 := length_pair_le X
    have hX2 := length_pair_le (pairSnd X)
    have hX3 := length_pair_le (pairSnd (pairSnd X))
    have hR : (sR X).length ≤ N := by simp only [sR]; omega
    have hS : (sS X).length ≤ X.length := by simp only [sS]; omega
    have hY : (sY X).length ≤ X.length := by simp only [sY]; omega
    rcases i with _ | i
    · simp only [iterate]; omega
    · rw [Loops.iterate_succ_apply']
      obtain ⟨h1, h2, h3⟩ := iterate_recStep_fields (h₀ := h₀) (h₁ := h₁) (k := k) X i
      set st := iterate (recStep h₀ h₁ k) i X
      have hst := length_stepWith (h₀ := h₀) (h₁ := h₁) (k := k) ((sR st).headD false) st
      have h3' := congrArg List.length h3
      have hk1 := hkl (pairWords ((sR st).headD false :: sS st) (sY st))
      have hzl : (pairWords ((sR st).headD false :: sS st) (sY st)).length ≤ 3 * N + 1 := by
        simp only [pairWords_length, List.length_cons]
        omega
      have hk2 := hKB hzl
      simp only [KB] at hk2
      simp only [recStep]
      omega
  have hiter := polyTime_iterW (polyTime_recStep hh₀ hh₁ hk) hB hlen
  have hinit : PolyTime (fun w => pairWords (pairWords (pairFst w).reverse
      (pairWords [] (pairWords (pairSnd w) (g (pairSnd w))))) (pairFst w)) :=
    polyTime_pair (polyTime_pair (polyTime_comp polyTime_reverse polyTime_pairFst)
      (polyTime_pair (polyTime_const []) (polyTime_pair polyTime_pairSnd
        (polyTime_comp hg polyTime_pairSnd)))) polyTime_pairFst
  refine polyTime_congr (fun w => ?_) (polyTime_comp polyTime_sA (polyTime_comp hiter hinit))
  have h := iterate_recStep_state (g := g) hb (pairSnd w) (pairFst w).reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h
  simp only [iterW, pairFst_pairWords, pairSnd_pairWords]
  rw [show g (pairSnd w) = recNotation g h₀ h₁ (pairSnd w) [] from rfl, h]
  simp [sA]

/-! ### Cobham's class is contained in `PolyTime` -/

/-- **Every function in Cobham's class is computable in polynomial time** by the vendored
single-tape machines. -/
theorem polyTime_of_cobham {f : Word → Word} (hf : Cobham f) : PolyTime f := by
  induction hf with
  | id => exact polyTime_id
  | nil => exact polyTime_nil
  | cons b => exact polyTime_cons b
  | fst => exact polyTime_pairFst
  | snd => exact polyTime_pairSnd
  | smash => exact polyTime_unaryMul
  | comp _ _ hf hg => exact polyTime_comp hf hg
  | pair _ _ hf hg => exact polyTime_pair hf hg
  | lrn _ _ _ _ hb hg hh₀ hh₁ hk => exact polyTime_recNotation hg hh₀ hh₁ hk hb

/-! ### A recursion instance: `tail` is in Cobham's class -/

theorem recNotation_tail (y x : Word) :
    recNotation (fun _ => []) pairFst pairFst y x = x.tail := by
  rcases x with _ | ⟨_ | _, x⟩ <;> simp [recNotation]

/-- `List.tail` is in Cobham's class, by limited recursion on notation bounded by `pairFst`. -/
theorem cobham_tail : Cobham List.tail := by
  have h := Cobham.lrn Cobham.nil Cobham.fst Cobham.fst Cobham.fst (fun x y => by
    rw [recNotation_tail, pairFst_pairWords, List.length_tail]
    omega)
  have h' := Cobham.comp h (Cobham.pair Cobham.id Cobham.nil)
  simpa [recNotation_tail] using h'

end PNP.Machine.CobhamFP
end

/-! ## Source file `CobhamLean/Machine/CobhamConverse.lean` (module `CobhamLean.Machine.CobhamConverse`). -/

section
/-!
# Every polynomial-time function is in Cobham's class

This file proves `cobham_of_polyTime : PolyTime f → Cobham f` and with it the equivalence
`cobham_iff_polyTime : Cobham f ↔ PolyTime f`.

The proof simulates the vendored single-tape machine inside Cobham's class.

* **Derived functions.** Case split on the first bit (`cobham_headCase`), constants, bounded
  prefixes, comparison with a constant word, finite case tables (`caseOn`), iteration of a
  function whose output is at most a constant longer than its input (`cobham_iterate`), and a
  counter of length `c (|x| + 1) ^ e` built from `smash`.
* **Configurations.** A symbol is two bits (`encSym`), a tape is `pairWords left right`, and a
  configuration is `pairWords (1^q) tape`.
* **One step** (`stepW`) is a finite case table over the instruction table, keyed by the
  state and the two bits under the head; a halting instruction leaves the configuration fixed.
  On every word, not only on encoded configurations, `stepW` adds at most a constant to the
  length, which gives the length bound that limited recursion on notation needs.
* **Output.** `decB` reads the encoded right half of the tape up to the first non-bit symbol.
-/

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith PNP.Machine.Loops

/-! ### Basic closure lemmas -/

theorem Cobham.congr {f g : Word → Word} (hf : Cobham f) (h : ∀ x, f x = g x) : Cobham g := by
  have : f = g := funext h
  exact this ▸ hf

theorem cobham_comp2 {F a b : Word → Word} (hF : Cobham F) (ha : Cobham a) (hb : Cobham b) :
    Cobham (fun x => F (pairWords (a x) (b x))) :=
  Cobham.comp hF (Cobham.pair ha hb)

/-- Constant functions are in Cobham's class. -/
theorem cobham_const : ∀ c : Word, Cobham (fun _ => c)
  | [] => Cobham.nil
  | b :: c => Cobham.comp (Cobham.cons b) (cobham_const c)

/-- Case split on the first bit of `p x`, by limited recursion on notation. -/
theorem cobham_headCase {p e z o : Word → Word} (hp : Cobham p) (he : Cobham e) (hz : Cobham z)
    (ho : Cobham o) : Cobham (fun x => headCase (p x) (e x) (z x) (o x)) := by
  have hY : Cobham (fun s : Word => pairFst (pairSnd s)) := Cobham.comp Cobham.fst Cobham.snd
  have h := Cobham.lrn (g := e) (h₀ := fun s => z (pairFst (pairSnd s)))
    (h₁ := fun s => o (pairFst (pairSnd s)))
    (k := fun s => pairWords (e (pairSnd s)) (pairWords (z (pairSnd s)) (o (pairSnd s))))
    he (Cobham.comp hz hY) (Cobham.comp ho hY)
    (Cobham.pair (Cobham.comp he Cobham.snd)
      (Cobham.pair (Cobham.comp hz Cobham.snd) (Cobham.comp ho Cobham.snd)))
    (fun x y => by rcases x with _ | ⟨_ | _, x⟩ <;> simp [recNotation] <;> omega)
  refine (Cobham.comp h (Cobham.pair hp Cobham.id)).congr fun x => ?_
  rcases p x with _ | ⟨_ | _, _⟩ <;> simp [recNotation, headCase]

/-- Prefixing a constant word. -/
theorem cobham_appendConst : ∀ (c : Word) {f : Word → Word}, Cobham f → Cobham (fun x => c ++ f x)
  | [], _, hf => hf.congr fun x => by simp
  | b :: c, _, hf => (Cobham.comp (Cobham.cons b) (cobham_appendConst c hf)).congr fun _ => rfl

/-- Dropping a fixed number of bits. -/
theorem cobham_drop : ∀ n : ℕ, Cobham (fun x : Word => x.drop n)
  | 0 => Cobham.id.congr fun x => by simp
  | n + 1 => (Cobham.comp (cobham_drop n) cobham_tail).congr fun x => by
      rcases x with _ | ⟨_, x⟩ <;> simp

/-- `⟨a, b⟩ ↦ a.take n ++ b`. -/
theorem cobham_takeAppend : ∀ n : ℕ, Cobham (fun w => (pairFst w).take n ++ pairSnd w)
  | 0 => Cobham.snd.congr fun w => by simp
  | n + 1 => by
    have hr := cobham_comp2 (cobham_takeAppend n) (Cobham.comp cobham_tail Cobham.fst) Cobham.snd
    refine (cobham_headCase Cobham.fst Cobham.snd (Cobham.comp (Cobham.cons false) hr)
      (Cobham.comp (Cobham.cons true) hr)).congr fun w => ?_
    rcases pairFst w with _ | ⟨_ | _, a⟩ <;> simp [headCase]

/-! ### Comparison with a constant and finite case tables -/

/-- `[true]` if `x = c`, else `[]`. -/
def eqBit (c x : Word) : Word := if x = c then [true] else []

theorem cobham_eqBit : ∀ c : Word, Cobham (eqBit c)
  | [] => (cobham_headCase Cobham.id (cobham_const [true]) Cobham.nil Cobham.nil).congr fun x => by
      rcases x with _ | ⟨_ | _, _⟩ <;> simp [eqBit, headCase]
  | false :: c => (cobham_headCase Cobham.id Cobham.nil (Cobham.comp (cobham_eqBit c) cobham_tail)
      Cobham.nil).congr fun x => by
      by_cases h : x.tail = c <;> rcases x with _ | ⟨_ | _, _⟩ <;> simp_all [eqBit, headCase]
  | true :: c => (cobham_headCase Cobham.id Cobham.nil Cobham.nil
      (Cobham.comp (cobham_eqBit c) cobham_tail)).congr fun x => by
      by_cases h : x.tail = c <;> rcases x with _ | ⟨_ | _, _⟩ <;> simp_all [eqBit, headCase]

theorem cobham_ite_eq (c : Word) {κ f g : Word → Word} (hκ : Cobham κ) (hf : Cobham f)
    (hg : Cobham g) : Cobham (fun x => if κ x = c then f x else g x) :=
  (cobham_headCase (Cobham.comp (cobham_eqBit c) hκ) hg hf hf).congr fun x => by
    by_cases h : κ x = c <;> simp [eqBit, headCase, h]

/-- A finite case table: the first entry whose key equals `κ x` decides; `d` otherwise. -/
def caseOn (κ d : Word → Word) : List (Word × (Word → Word)) → Word → Word
  | [] => d
  | e :: L => fun x => if κ x = e.1 then e.2 x else caseOn κ d L x

theorem cobham_caseOn {κ d : Word → Word} (hκ : Cobham κ) (hd : Cobham d) :
    ∀ L : List (Word × (Word → Word)), (∀ e ∈ L, Cobham e.2) → Cobham (caseOn κ d L)
  | [], _ => hd
  | e :: L, h => (cobham_ite_eq e.1 hκ (h e (by simp))
      (cobham_caseOn hκ hd L fun e' he' => h e' (by simp [he']))).congr fun _ => rfl

theorem caseOn_eq {κ d : Word → Word} {x v : Word} : ∀ L : List (Word × (Word → Word)),
    (∃ e ∈ L, e.1 = κ x) → (∀ e ∈ L, e.1 = κ x → e.2 x = v) → caseOn κ d L x = v
  | [], ⟨_, he, _⟩, _ => absurd he (by simp)
  | e :: L, hex, hall => by
    simp only [caseOn]
    split_ifs with h
    · exact hall e (by simp) h.symm
    · apply caseOn_eq L
      · obtain ⟨e', he', h'⟩ := hex
        rcases List.mem_cons.1 he' with rfl | he'
        · exact absurd h'.symm h
        · exact ⟨e', he', h'⟩
      · exact fun e' he' => hall e' (by simp [he'])

theorem length_caseOn_le {κ d : Word → Word} {B : Word → ℕ} (hd : ∀ x, (d x).length ≤ B x) :
    ∀ L : List (Word × (Word → Word)), (∀ e ∈ L, ∀ x, (e.2 x).length ≤ B x) →
      ∀ x, (caseOn κ d L x).length ≤ B x
  | [], _, x => hd x
  | e :: L, h, x => by
    simp only [caseOn]
    split_ifs
    · exact h e (by simp) x
    · exact length_caseOn_le hd L (fun e' he' => h e' (by simp [he'])) x

/-! ### Iteration -/

/-- `rep C ⟨u, y⟩ = ⟨u, ⟨u, … y⟩⟩` with `C` copies of `u`: length at least `C |u| + |y|`. -/
def rep : ℕ → Word → Word
  | 0, w => pairSnd w
  | C + 1, w => pairWords (pairFst w) (rep C w)

theorem cobham_rep : ∀ C, Cobham (rep C)
  | 0 => Cobham.snd
  | C + 1 => Cobham.pair Cobham.fst (cobham_rep C)

theorem length_rep (u y : Word) : ∀ C, C * u.length + y.length ≤ (rep C (pairWords u y)).length
  | 0 => by simp [rep]
  | C + 1 => by
    have := length_rep u y C
    simp only [rep, pairWords_length, pairFst_pairWords]
    rw [Nat.succ_mul]
    omega

theorem length_iterate_le {f : Word → Word} {C : ℕ} (hC : ∀ w, (f w).length ≤ w.length + C)
    (y : Word) : ∀ n, (iterate f n y).length ≤ y.length + C * n
  | 0 => by simp
  | n + 1 => by
    rw [Loops.iterate_succ_apply']
    have h1 := hC (iterate f n y)
    have h2 := length_iterate_le hC y n
    rw [Nat.mul_succ]
    omega

theorem recNotation_iterate (f : Word → Word) (y : Word) : ∀ u : Word,
    recNotation (fun y => y) (fun s => f (pairSnd (pairSnd s))) (fun s => f (pairSnd (pairSnd s)))
      y u = iterate f u.length y
  | [] => rfl
  | b :: u => by
    rw [List.length_cons, Loops.iterate_succ_apply', ← recNotation_iterate f y u]
    cases b <;> simp [recNotation]

/-- Iterating a Cobham function `|u|` times, when each application adds at most `C` bits. -/
theorem cobham_iterate {f : Word → Word} (hf : Cobham f) (C : ℕ)
    (hC : ∀ w, (f w).length ≤ w.length + C) :
    Cobham (fun w => iterate f (pairFst w).length (pairSnd w)) := by
  have hh : Cobham (fun s => f (pairSnd (pairSnd s))) :=
    Cobham.comp hf (Cobham.comp Cobham.snd Cobham.snd)
  have h := Cobham.lrn (k := rep C) Cobham.id hh hh (cobham_rep C) (fun x y => by
    rw [recNotation_iterate]
    have h1 := length_iterate_le hC y x.length
    have h2 := length_rep x y C
    omega)
  exact h.congr fun w => recNotation_iterate f _ _

/-! ### A polynomial-length counter -/

/-- `pw k x` has length `(|x| + 1) ^ k`. -/
def pw : ℕ → Word → Word
  | 0, _ => [true]
  | k + 1, x => smash (pairWords (pw k x) (true :: x))

theorem cobham_pw : ∀ k, Cobham (pw k)
  | 0 => cobham_const [true]
  | k + 1 => (Cobham.comp Cobham.smash (Cobham.pair (cobham_pw k) (Cobham.cons true))).congr
      fun _ => rfl

theorem length_pw (x : Word) : ∀ k, (pw k x).length = (x.length + 1) ^ k
  | 0 => by simp [pw]
  | k + 1 => by simp [pw, smash, length_pw x k, pow_succ]

/-! ### Encoding the machine -/

/-- Two bits per tape symbol. -/
def encSym : Symbol → Word
  | .blank => [false, false]
  | .bit b => [true, b]
  | .sep => [false, true]

def encList (l : List Symbol) : Word := l.flatMap encSym

def encTape (t : Tape) : Word := pairWords (encList t.left) (encList t.right)

def stateW {n : ℕ} (q : Fin n) : Word := List.replicate q.val true

def encConfig {M : Machine} (c : Config M) : Word := pairWords (stateW c.state) (encTape c.tape)

@[simp] theorem encList_nil : encList [] = [] := rfl

@[simp] theorem encList_cons (s : Symbol) (l : List Symbol) :
    encList (s :: l) = encSym s ++ encList l := by simp [encList]

@[simp] theorem length_encSym (s : Symbol) : (encSym s).length = 2 := by cases s <;> rfl

theorem encSym_injective {a b : Symbol} (h : encSym a = encSym b) : a = b := by
  cases a <;> cases b <;> simp_all [encSym]

/-- The two bits under the head; `[]` (the end of the stored cells) reads as a blank. -/
def readW (r : Word) : Word := headCase r [false, false] (r.take 2) (r.take 2)

theorem readW_append_encList (s : Symbol) (l : List Symbol) :
    readW (encSym s ++ encList l) = encSym s := by
  cases s <;> simp [readW, encSym, headCase]

theorem readW_encList (l : List Symbol) : readW (encList l) = encSym (l.headD .blank) := by
  cases l with
  | nil => rfl
  | cons s l => simpa using readW_append_encList s l

theorem drop_encList (s : Symbol) (l : List Symbol) : (encSym s ++ encList l).drop 2 = encList l := by
  cases s <;> simp [encSym]

theorem length_readW_le (r : Word) : (readW r).length ≤ 2 := by
  rcases r with _ | ⟨_ | _, r⟩ <;> simp [readW, headCase]

/-- Writing `a` on an encoded tape `pairWords left right`. -/
def writeW (a : Symbol) (T : Word) : Word := pairWords (pairFst T) (encSym a ++ (pairSnd T).drop 2)

/-- Moving the head of an encoded tape. -/
def moveW : Move → Word → Word
  | .stay, T => T
  | .left, T => pairWords ((pairFst T).drop 2) (readW (pairFst T) ++ pairSnd T)
  | .right, T => pairWords (readW (pairSnd T) ++ pairFst T) ((pairSnd T).drop 2)

theorem writeW_encTape (a : Symbol) (t : Tape) : writeW a (encTape t) = encTape (t.write a) := by
  obtain ⟨l, r⟩ := t
  cases r with
  | nil => simp [writeW, encTape, Tape.write]
  | cons s r => simp [writeW, encTape, Tape.write]

theorem moveW_encTape (d : Move) (t : Tape) : moveW d (encTape t) = encTape (t.move d) := by
  obtain ⟨l, r⟩ := t
  cases d with
  | stay => rfl
  | left =>
    cases l with
    | nil => simp [moveW, encTape, Tape.move, readW, headCase, encSym]
    | cons s l => simp [moveW, encTape, Tape.move, readW_append_encList]
  | right =>
    cases r with
    | nil => simp [moveW, encTape, Tape.move, readW, headCase, encSym]
    | cons s r => simp [moveW, encTape, Tape.move, readW_append_encList]

/-- The word action of one instruction on an encoded configuration. -/
def actW {n : ℕ} : Instruction n → Word → Word
  | .halt _ => fun w => w
  | .step a d q => fun w => pairWords (stateW q) (moveW d (writeW a (pairSnd w)))

/-- The case key: state block and the two bits under the head. -/
def keyW (w : Word) : Word := pairWords (pairFst w) (readW (pairSnd (pairSnd w)))

def allSyms : List Symbol := [.blank, .bit false, .bit true, .sep]

theorem mem_allSyms (a : Symbol) : a ∈ allSyms := by
  rcases a with _ | ⟨_ | _⟩ | _ <;> simp [allSyms]

variable (M : Machine)

/-- The instruction table of `M` as a list of (key, action) entries. -/
def table : List (Word × (Word → Word)) :=
  (List.finRange (M.states + 1)).flatMap fun q =>
    allSyms.map fun a => (pairWords (stateW q) (encSym a), actW (M.code q a))

/-- One step of `M` on encoded configurations. -/
def stepW : Word → Word := caseOn keyW (fun w => w) (table M)

/-- One step of `M`, frozen at halting instructions. -/
def stepC (c : Config M) : Config M :=
  match M.code c.state c.tape.read with
  | .halt _ => c
  | .step a d q => ⟨q, (c.tape.write a).move d⟩

variable {M}

theorem stepW_encConfig (c : Config M) : stepW M (encConfig c) = encConfig (stepC M c) := by
  have hkey : keyW (encConfig c) = pairWords (stateW c.state) (encSym c.tape.read) := by
    simp [keyW, encConfig, encTape, readW_encList, Tape.read]
  apply caseOn_eq
  · refine ⟨(pairWords (stateW c.state) (encSym c.tape.read), actW (M.code c.state c.tape.read)),
      ?_, hkey.symm⟩
    simp only [table, List.mem_flatMap, List.mem_map]
    exact ⟨c.state, List.mem_finRange _, c.tape.read, mem_allSyms _, rfl⟩
  · intro e he hek
    simp only [table, List.mem_flatMap, List.mem_map] at he
    obtain ⟨q, -, a, -, rfl⟩ := he
    rw [hkey] at hek
    have hq : q = c.state := by
      have h := congrArg (fun w => (pairFst w).length) hek
      simp only [pairFst_pairWords, stateW, List.length_replicate] at h
      exact Fin.ext h
    have ha : a = c.tape.read := encSym_injective (by simpa using congrArg pairSnd hek)
    subst hq ha
    simp only [stepC]
    rcases hcode : M.code c.state c.tape.read with b | ⟨a', d, q'⟩ <;>
      simp [actW, encConfig, writeW_encTape, moveW_encTape]

/-! ### Length bounds for the step on all words -/

theorem length_writeW_le (a : Symbol) (T : Word) : (writeW a T).length ≤ T.length + 3 := by
  have h := length_pair_le T
  simp only [writeW, pairWords_length, List.length_append, length_encSym, List.length_drop]
  omega

theorem length_moveW_le (d : Move) (T : Word) : (moveW d T).length ≤ T.length + 5 := by
  have h := length_pair_le T
  cases d with
  | stay => simp [moveW]
  | left =>
    have := length_readW_le (pairFst T)
    simp only [moveW, pairWords_length, List.length_append, List.length_drop]
    omega
  | right =>
    have := length_readW_le (pairSnd T)
    simp only [moveW, pairWords_length, List.length_append, List.length_drop]
    omega

theorem length_actW_le {n : ℕ} (i : Instruction n) (w : Word) :
    (actW i w).length ≤ w.length + (2 * n + 9) := by
  cases i with
  | halt b => simp [actW]
  | step a d q =>
    have h1 := length_pair_le w
    have h2 := length_writeW_le a (pairSnd w)
    have h3 := length_moveW_le d (writeW a (pairSnd w))
    have hq := q.isLt
    simp only [actW, pairWords_length, stateW, List.length_replicate]
    omega

theorem length_stepW_le (w : Word) : (stepW M w).length ≤ w.length + (2 * (M.states + 1) + 9) :=
  length_caseOn_le (B := fun w => w.length + (2 * (M.states + 1) + 9)) (fun x => by simp)
    (table M) (fun e he x => by
      simp only [table, List.mem_flatMap, List.mem_map] at he
      obtain ⟨q, -, a, -, rfl⟩ := he
      exact length_actW_le _ x) w

/-! ### The step is in Cobham's class -/

/-- `x ↦ readW (a x) ++ b x`. -/
theorem cobham_readApp {a b : Word → Word} (ha : Cobham a) (hb : Cobham b) :
    Cobham (fun x => readW (a x) ++ b x) := by
  have ht := cobham_comp2 (cobham_takeAppend 2) ha hb
  refine (cobham_headCase ha (cobham_appendConst [false, false] hb) ht ht).congr fun x => ?_
  rcases a x with _ | ⟨_ | _, _⟩ <;> simp [readW, headCase]

theorem cobham_writeW (a : Symbol) : Cobham (writeW a) :=
  Cobham.pair Cobham.fst (cobham_appendConst (encSym a) (Cobham.comp (cobham_drop 2) Cobham.snd))

theorem cobham_moveW : ∀ d : Move, Cobham (moveW d)
  | .stay => Cobham.id
  | .left => Cobham.pair (Cobham.comp (cobham_drop 2) Cobham.fst) (cobham_readApp Cobham.fst Cobham.snd)
  | .right => Cobham.pair (cobham_readApp Cobham.snd Cobham.fst) (Cobham.comp (cobham_drop 2) Cobham.snd)

theorem cobham_actW {n : ℕ} : ∀ i : Instruction n, Cobham (actW i)
  | .halt _ => Cobham.id
  | .step a d _ => Cobham.pair (cobham_const _)
      (Cobham.comp (cobham_moveW d) (Cobham.comp (cobham_writeW a) Cobham.snd))

theorem cobham_keyW : Cobham keyW :=
  Cobham.pair Cobham.fst ((cobham_readApp (Cobham.comp Cobham.snd Cobham.snd) Cobham.nil).congr
    fun x => by simp)

theorem cobham_stepW : Cobham (stepW M) :=
  cobham_caseOn cobham_keyW Cobham.id (table M) fun e he => by
    simp only [table, List.mem_flatMap, List.mem_map] at he
    obtain ⟨q, -, a, -, rfl⟩ := he
    exact cobham_actW _

/-! ### Running the machine -/

theorem stepC_of_halt {c : Config M} {b : Bool} (h : M.code c.state c.tape.read = .halt b) :
    stepC M c = c := by
  simp [stepC, h]

/-- If `M` halts from `c` within `fuel` steps with tape `t`, then `n ≥ fuel` iterations of
`stepW` from the encoding of `c` end with the encoding of `t.right` as right half. -/
theorem run_iterate_stepW : ∀ (fuel : ℕ) (c : Config M) (b : Bool) (t : Tape),
    run M fuel c = some (b, t) → ∀ n, fuel ≤ n →
      pairSnd (pairSnd (iterate (stepW M) n (encConfig c))) = encList t.right
  | 0, c, b, t, h, _, _ => by simp [run] at h
  | fuel + 1, c, b, t, h, n, hn => by
    cases hc : M.code c.state c.tape.read with
    | halt b' =>
      simp only [run, hc, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have hfix : stepW M (encConfig c) = encConfig c := by
        rw [stepW_encConfig, stepC_of_halt hc]
      rw [iterate_fixed hfix]
      simp [encConfig, encTape]
    | step a d q =>
      simp only [run, hc] at h
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hs : stepW M (encConfig c) = encConfig (⟨q, (c.tape.write a).move d⟩ : Config M) := by
        rw [stepW_encConfig]
        simp [stepC, hc]
      show pairSnd (pairSnd (iterate (stepW M) m (stepW M (encConfig c)))) = _
      rw [hs]
      exact run_iterate_stepW fuel _ b t h m (by omega)

/-! ### Input encoding and output decoding -/

/-- The encoding of an input word: each bit `b` becomes `true, b`. -/
def encIn : Word → Word
  | [] => []
  | b :: x => true :: b :: encIn x

theorem encIn_eq (x : Word) : encIn x = encList (x.map Symbol.bit) := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [encIn, ih, encSym]

theorem length_encIn (x : Word) : (encIn x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [encIn, ih]; omega

theorem recNotation_encIn (y : Word) : ∀ x : Word,
    recNotation (fun _ => []) (fun s => true :: false :: pairSnd (pairSnd s))
      (fun s => true :: true :: pairSnd (pairSnd s)) y x = encIn x
  | [] => rfl
  | false :: x => by simp [recNotation, encIn, recNotation_encIn y x]
  | true :: x => by simp [recNotation, encIn, recNotation_encIn y x]

theorem cobham_encIn : Cobham encIn := by
  have hv : Cobham (fun s : Word => pairSnd (pairSnd s)) := Cobham.comp Cobham.snd Cobham.snd
  have h := Cobham.lrn (k := fun s => pairWords (pairFst s) []) Cobham.nil
    (Cobham.comp (Cobham.cons true) (Cobham.comp (Cobham.cons false) hv))
    (Cobham.comp (Cobham.cons true) (Cobham.comp (Cobham.cons true) hv))
    (Cobham.pair Cobham.fst Cobham.nil) (fun x y => by
      rw [recNotation_encIn, length_encIn]
      simp)
  refine (Cobham.comp h (Cobham.pair Cobham.id Cobham.nil)).congr fun x => ?_
  simp only [pairFst_pairWords, pairSnd_pairWords]
  exact recNotation_encIn [] x

/-- Decoding: read `true, b` pairs, emitting `b`, until the first pair not starting with `true`. -/
def decB : Word → Word
  | true :: b :: r => b :: decB r
  | _ => []

theorem decB_encList : ∀ l : List Symbol, decB (encList l) = Tape.bits l
  | [] => rfl
  | .blank :: _ => by simp [encSym, decB, Tape.bits]
  | .sep :: _ => by simp [encSym, decB, Tape.bits]
  | .bit b :: l => by simp [encSym, decB, Tape.bits, decB_encList l]

theorem length_decB_le : ∀ x : Word, (decB x).length ≤ x.length
  | [] => by simp [decB]
  | [true] => by simp [decB]
  | false :: _ => by simp [decB]
  | true :: b :: r => by
    have := length_decB_le r
    simp only [decB, List.length_cons]
    omega

/-- The recursion for `decB`: the value at `x` is `⟨decB x, decB x.tail⟩`. -/
def decH₀ (s : Word) : Word := pairWords [] (pairFst (pairSnd (pairSnd s)))

def decH₁ (s : Word) : Word :=
  pairWords (headCase (pairFst s) [] (false :: pairSnd (pairSnd (pairSnd s)))
    (true :: pairSnd (pairSnd (pairSnd s)))) (pairFst (pairSnd (pairSnd s)))

theorem recNotation_decB (y : Word) : ∀ x : Word,
    recNotation (fun _ => pairWords [] []) decH₀ decH₁ y x = pairWords (decB x) (decB x.tail)
  | [] => by simp [recNotation, decB]
  | false :: x => by simp [recNotation, decH₀, recNotation_decB y x, decB]
  | true :: x => by
    simp only [recNotation, decH₁, recNotation_decB y x, pairFst_pairWords, pairSnd_pairWords,
      List.tail_cons]
    rcases x with _ | ⟨_ | _, x⟩ <;> simp [headCase, decB]

theorem cobham_decB : Cobham decB := by
  have hP : Cobham (fun s : Word => pairSnd (pairSnd s)) := Cobham.comp Cobham.snd Cobham.snd
  have hh₀ : Cobham decH₀ := Cobham.pair Cobham.nil (Cobham.comp Cobham.fst hP)
  have hh₁ : Cobham decH₁ := Cobham.pair
    (cobham_headCase Cobham.fst Cobham.nil (Cobham.comp (Cobham.cons false) (Cobham.comp Cobham.snd hP))
      (Cobham.comp (Cobham.cons true) (Cobham.comp Cobham.snd hP)))
    (Cobham.comp Cobham.fst hP)
  have h := Cobham.lrn (k := fun s => pairWords (pairFst s) (pairFst s))
    (cobham_const (pairWords [] [])) hh₀ hh₁ (Cobham.pair Cobham.fst Cobham.fst) (fun x y => by
      rw [recNotation_decB]
      have h1 := length_decB_le x
      have h2 := length_decB_le x.tail
      have h3 : x.tail.length ≤ x.length := by simp
      simp only [pairWords_length, pairFst_pairWords]
      omega)
  refine (Cobham.comp Cobham.fst (Cobham.comp h (Cobham.pair Cobham.id Cobham.nil))).congr
    fun x => ?_
  simp only [pairFst_pairWords, pairSnd_pairWords]
  rw [recNotation_decB]
  simp

/-! ### The converse inclusion and the equivalence -/

/-- **Every polynomial-time function is in Cobham's class.** -/
theorem cobham_of_polyTime {f : Word → Word} (hf : PolyTime f) : Cobham f := by
  obtain ⟨M, c, e, hM⟩ := hf
  have hcnt : Cobham (fun x => smash (pairWords (List.replicate c true) (pw e x))) :=
    Cobham.comp Cobham.smash (Cobham.pair (cobham_const _) (cobham_pw e))
  have hini : Cobham (fun x => pairWords (stateW M.start) (pairWords [] (encIn x))) :=
    Cobham.pair (cobham_const _) (Cobham.pair Cobham.nil cobham_encIn)
  have hit := Cobham.comp (cobham_iterate (cobham_stepW (M := M)) _ length_stepW_le)
    (Cobham.pair hcnt hini)
  have hout := Cobham.comp cobham_decB (Cobham.comp (Cobham.comp Cobham.snd Cobham.snd) hit)
  refine hout.congr fun x => ?_
  obtain ⟨t, tape, ht, hr, ho⟩ := hM x
  have hlen : (smash (pairWords (List.replicate c true) (pw e x))).length =
      powerBound c e x.length := by
    simp [smash, length_pw, powerBound_eq]
  have hinit : pairWords (stateW M.start) (pairWords [] (encIn x)) = encConfig (initial M x) := by
    simp [encConfig, encTape, initial, Tape.ofInput, encIn_eq]
  simp only [pairFst_pairWords, pairSnd_pairWords]
  rw [hinit, hlen, run_iterate_stepW t (initial M x) true tape hr _ ht, decB_encList, ← ho]
  rfl

/-- **Cobham's theorem** for the vendored machine model: a word function is in Cobham's class
if and only if it is computable in polynomial time. -/
theorem cobham_iff_polyTime {f : Word → Word} : Cobham f ↔ PolyTime f :=
  ⟨polyTime_of_cobham, cobham_of_polyTime⟩

end PNP.Machine.CobhamFP
end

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

end
