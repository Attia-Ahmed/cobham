/-
Copyright (c) 2026 Attia Ahmed.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import CobhamLean.Core.Part01

/-!
# Generated library, core part 2 of 4

Source files CobhamLean/Vendor/Complexity/OneHotEmitter.lean to CobhamLean/Vendor/Complexity/StackThreeSATSemantics.lean of the core of the generated library (see `CobhamLean.Core` for the core and `CobhamLean.Library` for the bundle notes, licences and the full list), in dependency order; this part imports the previous one, so every source file sees all earlier ones.
-/

@[expose] public section

/-! ## Source file `CobhamLean/Vendor/Complexity/OneHotEmitter.lean` (module `CobhamLean.Vendor.Complexity.OneHotEmitter`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/OneHotEmitter.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# A first-order emitter for one-hot cell variables

Each cell has the fixed finite value domain `Fin (d + 1)`.  The descending
outer loop changes only the order of emitted cell constraints; within a cell
the emitter produces exactly the established `Constraints.exactlyOne` formula.
-/

@[expose] public section

namespace Complexity.OneHotEmitter

open StackTableauEmitter

/-- In the loop body variable zero denotes the current cell number. -/
def rowExpressions {n : Nat} (d : Nat) : List (NumExpr (n + 1)) :=
  (List.finRange (d + 1)).map (fun value =>
    .add (.mul (.var 0) (.const (d + 1))) (.const value.val))

/-- Explicit nested arithmetic and clause syntax; the finite domain is fixed. -/
def program {n : Nat} (d : Nat) (cells : NumExpr n) : ClauseProgram n :=
  .forDown cells (exactlyOne (rowExpressions d))

theorem eval_rowExpressions {n m : Nat} (d : Nat) (cell : Fin m) (env : Env n) :
    (rowExpressions (n := n) d).map (fun expr => expr.eval (extend cell.val env)) =
      CSPSAT.rowVariables d cell := by
  simp [rowExpressions, CSPSAT.rowVariables, CSPSAT.atomIndex, List.map_map, NumExpr.eval]

/-- Every loop body emits exactly the intended one-hot constraints for its cell. -/
theorem emit_row {n m : Nat} (d : Nat) (cell : Fin m) (input : SAT.Word) (env : Env n) :
    (exactlyOne (rowExpressions d)).emit input (extend cell.val env) =
      Constraints.exactlyOne (CSPSAT.rowVariables d cell) := by
  rw [emit_exactlyOne, eval_rowExpressions]

/-- Descending cell order is semantically equivalent to the canonical ascending order. -/
theorem program_correct {n : Nat} (d : Nat) (cells : NumExpr n) (input : SAT.Word) (env : Env n) :
    Equivalent ((program d cells).emit input env) (CSPSAT.oneHotCNF (cells.eval env) d) := by
  simp only [program, ClauseProgram.emit_forDown, CSPSAT.oneHotCNF]
  apply equivalent_flatMap_finRange
  intro cell
  rw [emit_row]
  exact Equivalent.refl _

theorem program_satisfiable_iff {n : Nat} (d : Nat) (cells : NumExpr n)
    (input : SAT.Word) (env : Env n) :
    SAT.Satisfiable ((program d cells).emit input env) ↔
      SAT.Satisfiable (CSPSAT.oneHotCNF (cells.eval env) d) :=
  (program_correct d cells input env).satisfiable_iff

end Complexity.OneHotEmitter
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Execution.lean` (module `CobhamLean.Vendor.Complexity.Execution`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Execution.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
An execution status includes both running and halted configurations. Its total
one-instruction transition stutters after halting, which allows a computation to
be represented by a rectangular tableau with a predetermined number of rows.
-/

@[expose] public section

namespace Complexity

/-- A running configuration, or a halted decision together with its final tape. -/
inductive Status (M : Machine) where
  | running (config : Config M)
  | halted (decision : Bool) (tape : Tape)

/-- The tape in either kind of execution status. -/
def Status.tape {M : Machine} : Status M → Tape
  | .running c => c.tape
  | .halted _ t => t

/-- Acceptance is an actual halt with decision `true`. -/
def Status.Accepted {M : Machine} : Status M → Prop
  | .running _ => False
  | .halted b _ => b = true

/-- Execute one instruction, with halted statuses remaining unchanged. -/
def tick (M : Machine) : Status M → Status M
  | .halted b t => .halted b t
  | .running c =>
    match step M c with
    | .inl (b, t) => .halted b t
    | .inr next => .running next

/-- Iterate the concrete instruction transition exactly the given number of
times. Later ticks stutter if the machine has already halted. -/
def evolve (M : Machine) : Nat → Status M → Status M
  | 0, s => s
  | n + 1, s => evolve M n (tick M s)

@[simp] theorem evolve_halted (M : Machine) (n : Nat) (b : Bool) (t : Tape) :
    evolve M n (.halted b t) = .halted b t := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- Either recurrence order describes the same consecutive instruction ticks. -/
theorem evolve_succ_eq_tick (M : Machine) (n : Nat) (s : Status M) :
    evolve M (n + 1) s = tick M (evolve M n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (tick M s)

theorem evolve_add (M : Machine) (m n : Nat) (s : Status M) :
    evolve M (m + n) s = evolve M n (evolve M m s) := by
  induction m generalizing s with
  | zero => simp [evolve]
  | succ m ih => simpa only [Nat.succ_add, evolve] using ih (tick M s)

/-- The status transition and the fuel interpreter are two presentations of
the same bounded computation, including its entire final tape. -/
theorem evolve_running_halted_iff (M : Machine) (n : Nat) (c : Config M)
    (b : Bool) (t : Tape) :
    evolve M n (.running c) = .halted b t ↔ run M n c = some (b, t) := by
  induction n generalizing c with
  | zero => simp [evolve, run]
  | succ n ih =>
    cases hcode : M.code c.state c.tape.read with
    | halt decision =>
      simp [evolve, tick, step, run, hcode]
    | step a d q =>
      simpa only [evolve, tick, step, run, hcode] using
        ih ⟨q, (c.tape.write a).move d⟩

theorem accepted_iff_halted_true (M : Machine) (s : Status M) :
    s.Accepted ↔ ∃ t, s = .halted true t := by
  cases s with
  | running c => simp [Status.Accepted]
  | halted b t =>
    cases b <;> simp [Status.Accepted]

/-- Acceptance at the last row is equivalent to acceptance by the fuel bound. -/
theorem evolve_accepted_iff (M : Machine) (n : Nat) (c : Config M) :
    (evolve M n (.running c)).Accepted ↔
      ∃ t, run M n c = some (true, t) := by
  rw [accepted_iff_halted_true]
  exact exists_congr fun t => evolve_running_halted_iff M n c true t

/-- At most two previously implicit cells are materialized by one instruction. -/
theorem tick_size_le (M : Machine) (s : Status M) :
    (tick M s).tape.size ≤ s.tape.size + 2 := by
  cases s with
  | halted b t => simp [tick, Status.tape]
  | running c =>
    cases hcode : M.code c.state c.tape.read with
    | halt b => simp [tick, step, hcode, Status.tape]
    | step a d q =>
      simpa only [tick, step, hcode, Status.tape] using c.tape.move_write_size_le a d

/-- All rows, including rows of a computation that has not halted, have a
linear bound on the amount of explicitly represented tape. -/
theorem evolve_size_le (M : Machine) (n : Nat) (s : Status M) :
    (evolve M n s).tape.size ≤ s.tape.size + 2 * n := by
  induction n generalizing s with
  | zero => simp [evolve]
  | succ n ih =>
    have hs := tick_size_le M s
    have ht := ih (tick M s)
    change (evolve M n (tick M s)).tape.size ≤ s.tape.size + 2 * (n + 1)
    omega

theorem evolve_initial_size_le (M : Machine) (n : Nat) (input : List Bool) :
    (evolve M n (.running (initial M input))).tape.size ≤ input.length + 2 * n := by
  simpa only [Status.tape, initial, Tape.size_ofInput] using
    evolve_size_le M n (.running (initial M input))

/-- Equal finite control and blank-padded tapes describe the same status. -/
def Status.Equivalent {M : Machine} : Status M → Status M → Prop
  | .running c, .running c' => c.state = c'.state ∧ c.tape.Equivalent c'.tape
  | .halted b t, .halted b' t' => b = b' ∧ t.Equivalent t'
  | _, _ => False

namespace Status.Equivalent

theorem refl (M : Machine) (s : Status M) : s.Equivalent s := by
  cases s <;> exact ⟨rfl, Tape.Equivalent.refl _⟩

theorem symm {M : Machine} {s s' : Status M} (h : s.Equivalent s') :
    s'.Equivalent s := by
  cases s <;> cases s' <;>
    simp only [Status.Equivalent] at * <;> exact ⟨h.1.symm, h.2.symm⟩

theorem tape {M : Machine} {s s' : Status M} (h : s.Equivalent s') :
    s.tape.Equivalent s'.tape := by
  cases s <;> cases s' <;>
    simp only [Status.Equivalent, Status.tape] at * <;> exact h.2

theorem accepted {M : Machine} {s s' : Status M} (h : s.Equivalent s') :
    s.Accepted ↔ s'.Accepted := by
  cases s <;> cases s' <;>
    simp only [Status.Equivalent, Status.Accepted] at *
  rw [h.1]

end Status.Equivalent

/-- The instruction transition is independent of redundant stored blanks. -/
theorem tick_equivalent (M : Machine) (s s' : Status M) (h : s.Equivalent s') :
    (tick M s).Equivalent (tick M s') := by
  cases s with
  | halted b t =>
    cases s' with
    | halted b' t' => exact h
    | running c' => exact False.elim h
  | running c =>
    cases s' with
    | halted b' t' => exact False.elim h
    | running c' =>
      obtain ⟨q, t⟩ := c
      obtain ⟨q', t'⟩ := c'
      obtain ⟨rfl, ht⟩ := h
      simp only [tick, step]
      rw [← ht.read]
      cases hcode : M.code q t.read with
      | halt b => exact ⟨rfl, ht⟩
      | step a d q' => exact ⟨rfl, (ht.write a).move d⟩

theorem evolve_equivalent (M : Machine) (n : Nat) (s s' : Status M)
    (h : s.Equivalent s') : (evolve M n s).Equivalent (evolve M n s') := by
  induction n generalizing s s' with
  | zero => exact h
  | succ n ih => exact ih _ _ (tick_equivalent M s s' h)

end Complexity
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/BoundedExecution.lean` (module `CobhamLean.Vendor.Complexity.BoundedExecution`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/BoundedExecution.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Finite tape windows for bounded computations. Every tape half has exactly the
chosen width. The finite transition pads with blanks and discards cells outside
the window; the simulation theorem proves that the discarded cells cannot affect
the computation within the stated horizon.
-/

@[expose] public section

namespace Complexity

/-- A list window padded with blanks to exactly `width` symbols. -/
def symbolWindow (xs : List Symbol) (width : Nat) : List Symbol :=
  (xs ++ List.replicate width Symbol.blank).take width

@[simp] theorem symbolWindow_length (xs : List Symbol) (width : Nat) :
    (symbolWindow xs width).length = width := by
  simp only [symbolWindow, List.length_take, List.length_append, List.length_replicate]
  apply Nat.min_eq_left
  omega

theorem symbolWindow_getD_lt (xs : List Symbol) (width i : Nat) (hi : i < width) :
    (symbolWindow xs width).getD i .blank = xs.getD i .blank := by
  simp only [symbolWindow, List.getD, List.getElem?_take, ite_eq_left hi]
  exact BlankEq.append_blanks xs width i

theorem symbolWindow_getD_ge (xs : List Symbol) (width i : Nat) (hi : width ≤ i) :
    (symbolWindow xs width).getD i .blank = .blank := by
  simp [symbolWindow, List.getD, show ¬ i < width by omega]

namespace BlankEq

/-- Truncating an equivalent representation is safe when the reference list
has no stored cells beyond the truncation point. -/
theorem take_of_length_le {xs ys : List Symbol} (h : BlankEq xs ys)
    (width : Nat) (hy : ys.length ≤ width) : BlankEq (xs.take width) ys := by
  intro n
  simp only [List.getD, List.getElem?_take]
  by_cases hn : n < width
  · rw [ite_eq_left hn]
    exact h n
  · rw [ite_eq_right hn, List.getElem?_eq_none (show ys.length ≤ n by omega)]

theorem window {xs ys : List Symbol} (h : BlankEq xs ys)
    (width : Nat) (hy : ys.length ≤ width) : BlankEq (symbolWindow xs width) ys :=
  ((append_blanks xs width).trans h).take_of_length_le width hy

end BlankEq

namespace Tape

theorem read_eq_getD (t : Tape) : t.read = t.right.getD 0 .blank := by
  exact List.headD_eq_getD

theorem write_left_getD (t : Tape) (a : Symbol) (i : Nat) :
    (t.write a).left.getD i .blank = t.left.getD i .blank := rfl

theorem write_right_getD_zero (t : Tape) (a : Symbol) :
    (t.write a).right.getD 0 .blank = a := rfl

theorem write_right_getD_succ (t : Tape) (a : Symbol) (i : Nat) :
    (t.write a).right.getD (i + 1) .blank = t.right.getD (i + 1) .blank := by
  cases t with
  | mk left right => cases right <;> simp [write]

theorem getD_drop_one (xs : List Symbol) (i : Nat) :
    (xs.drop 1).getD i .blank = xs.getD (i + 1) .blank := by
  cases xs <;> simp

theorem move_left_left_getD (t : Tape) (i : Nat) :
    (t.move .left).left.getD i .blank = t.left.getD (i + 1) .blank := by
  rw [move_left_eq]
  exact getD_drop_one _ _

theorem move_left_right_getD_zero (t : Tape) :
    (t.move .left).right.getD 0 .blank = t.left.getD 0 .blank := by
  rw [move_left_eq]
  exact List.headD_eq_getD

theorem move_left_right_getD_succ (t : Tape) (i : Nat) :
    (t.move .left).right.getD (i + 1) .blank = t.right.getD i .blank := by
  rw [move_left_eq]
  exact List.getD_cons_succ

theorem move_right_left_getD_zero (t : Tape) :
    (t.move .right).left.getD 0 .blank = t.right.getD 0 .blank := by
  rw [move_right_eq]
  exact List.headD_eq_getD

theorem move_right_left_getD_succ (t : Tape) (i : Nat) :
    (t.move .right).left.getD (i + 1) .blank = t.left.getD i .blank := by
  rw [move_right_eq]
  exact List.getD_cons_succ

theorem move_right_right_getD (t : Tape) (i : Nat) :
    (t.move .right).right.getD i .blank = t.right.getD (i + 1) .blank := by
  rw [move_right_eq]
  exact getD_drop_one _ _

/-- Store exactly `width` cells on each side of the head, including the cell
under the head on the right side. -/
def window (t : Tape) (width : Nat) : Tape :=
  ⟨symbolWindow t.left width, symbolWindow t.right width⟩

@[simp] theorem window_left_length (t : Tape) (width : Nat) :
    (t.window width).left.length = width := symbolWindow_length _ _

@[simp] theorem window_right_length (t : Tape) (width : Nat) :
    (t.window width).right.length = width := symbolWindow_length _ _

theorem window_left_getD_lt (t : Tape) (width i : Nat) (hi : i < width) :
    (t.window width).left.getD i .blank = t.left.getD i .blank :=
  symbolWindow_getD_lt _ _ _ hi

theorem window_right_getD_lt (t : Tape) (width i : Nat) (hi : i < width) :
    (t.window width).right.getD i .blank = t.right.getD i .blank :=
  symbolWindow_getD_lt _ _ _ hi

/-- Windowing a representation is sound whenever the reference tape fits. -/
theorem Equivalent.window {t u : Tape} (h : t.Equivalent u)
    (width : Nat) (hu : u.size ≤ width) : (t.window width).Equivalent u := by
  have hl : u.left.length ≤ width := by simp only [size] at hu; omega
  have hr : u.right.length ≤ width := by simp only [size] at hu; omega
  exact ⟨h.1.window width hl, h.2.window width hr⟩

theorem window_equivalent (t : Tape) (width : Nat) (h : t.size ≤ width) :
    (t.window width).Equivalent t := (Equivalent.refl t).window width h

end Tape

/-- Window the tape, preserving finite control and the halting decision. -/
def Status.window {M : Machine} (s : Status M) (width : Nat) : Status M :=
  match s with
  | .running c => .running ⟨c.state, c.tape.window width⟩
  | .halted b t => .halted b (t.window width)

@[simp] theorem Status.window_tape {M : Machine} (s : Status M) (width : Nat) :
    (s.window width).tape = s.tape.window width := by cases s <;> rfl

theorem Status.Equivalent.window {M : Machine} {s s' : Status M}
    (h : s.Equivalent s') (width : Nat) (hsize : s'.tape.size ≤ width) :
    (s.window width).Equivalent s' := by
  cases s <;> cases s' <;>
    simp only [Status.Equivalent, Status.window, Status.tape] at * <;>
    exact ⟨h.1, h.2.window width hsize⟩

/-- The finite-row transition: execute one local instruction, then maintain
exactly the prescribed number of cells on each side of the head. -/
def tickWindow (M : Machine) (width : Nat) (s : Status M) : Status M :=
  (tick M s).window width

/-- Iteration of the finite-row transition. -/
def evolveWindow (M : Machine) (width : Nat) : Nat → Status M → Status M
  | 0, s => s
  | n + 1, s => evolveWindow M width n (tickWindow M width s)

theorem evolveWindow_succ_eq_tickWindow (M : Machine) (width n : Nat) (s : Status M) :
    evolveWindow M width (n + 1) s = tickWindow M width (evolveWindow M width n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (tickWindow M width s)

/-- Finite windows preserve the full execution semantics through the requested
horizon. The bound is on the actual reference computation, not its padding. -/
theorem evolveWindow_equivalent (M : Machine) (width n : Nat) (s s' : Status M)
    (h : s.Equivalent s') (hsize : s'.tape.size + 2 * n ≤ width) :
    (evolveWindow M width n s).Equivalent (evolve M n s') := by
  induction n generalizing s s' with
  | zero => exact h
  | succ n ih =>
    have hs := tick_size_le M s'
    have hnext : (tickWindow M width s).Equivalent (tick M s') :=
      (tick_equivalent M s s' h).window width (by omega)
    have hbound : (tick M s').tape.size + 2 * n ≤ width := by omega
    exact ih _ _ hnext hbound

theorem evolveWindow_start_equivalent (M : Machine) (width n : Nat) (s : Status M)
    (hsize : s.tape.size + 2 * n ≤ width) :
    (evolveWindow M width n (s.window width)).Equivalent (evolve M n s) := by
  apply evolveWindow_equivalent
  · exact (Status.Equivalent.refl M s).window width (by omega)
  · exact hsize

/-- Start the finite computation with a padded binary input. -/
def boundedRun (M : Machine) (width n : Nat) (input : List Bool) : Status M :=
  evolveWindow M width n ((Status.running (initial M input)).window width)

/-- A finite-width tableau reaches an accepting status exactly when the
original infinite-tape machine accepts within the same instruction bound. -/
theorem boundedRun_accepted_iff (M : Machine) (width n : Nat) (input : List Bool)
    (hsize : input.length + 2 * n ≤ width) :
    (boundedRun M width n input).Accepted ↔
      ∃ t, runInput M n input = some (true, t) := by
  have h := evolveWindow_start_equivalent M width n (.running (initial M input))
    (by simpa only [Status.tape, initial, Tape.size_ofInput] using hsize)
  exact h.accepted.trans (evolve_accepted_iff M n (initial M input))

theorem evolveWindow_lengths (M : Machine) (width n : Nat) (s : Status M)
    (h : s.tape.left.length = width ∧ s.tape.right.length = width) :
    (evolveWindow M width n s).tape.left.length = width ∧
    (evolveWindow M width n s).tape.right.length = width := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    apply ih
    simp [tickWindow]

theorem boundedRun_lengths (M : Machine) (width n : Nat) (input : List Bool) :
    (boundedRun M width n input).tape.left.length = width ∧
    (boundedRun M width n input).tape.right.length = width := by
  apply evolveWindow_lengths
  simp

end Complexity
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/FiniteRows.lean` (module `CobhamLean.Vendor.Complexity.FiniteRows`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/FiniteRows.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Finite encodings of computation rows and explicit local transition trees. A row
has one finite-control value and two head-relative tape windows. Each output
cell consults at most the control, scanned symbol, and one neighboring cell.
-/

@[expose] public section

namespace Complexity.FiniteRows

open LocalConstraint

abbrev Value (M : Machine) := Fin (M.states + 4)
abbrev Slot (width : Nat) := Fin (2 * width + 1)
abbrev Row (M : Machine) (width : Nat) := Slot width → Value M

def stateSlot (width : Nat) : Slot width := ⟨0, by omega⟩
def leftSlot (width : Nat) (i : Fin width) : Slot width := ⟨i.val + 1, by omega⟩
def rightSlot (width : Nat) (i : Fin width) : Slot width := ⟨width + i.val + 1, by omega⟩

inductive Cell (width : Nat) where
  | state
  | left (i : Fin width)
  | right (i : Fin width)

def Cell.slot {width : Nat} : Cell width → Slot width
  | .state => stateSlot width
  | .left i => leftSlot width i
  | .right i => rightSlot width i

def coordinate (width : Nat) (slot : Slot width) : Cell width :=
  if h0 : slot.val = 0 then .state
  else if hl : slot.val ≤ width then .left ⟨slot.val - 1, by omega⟩
  else .right ⟨slot.val - width - 1, by omega⟩

@[simp] theorem coordinate_slot {width : Nat} (c : Cell width) :
    coordinate width c.slot = c := by
  cases c with
  | state => simp [Cell.slot, stateSlot, coordinate]
  | left i =>
    have hl : i.val + 1 ≤ width := by omega
    simp [Cell.slot, leftSlot, coordinate, hl]
  | right i =>
    have hl : ¬ width + i.val + 1 ≤ width := by omega
    simp only [Cell.slot, rightSlot, coordinate, Nat.add_eq_zero_iff,
      Nat.one_ne_zero, and_false, ↓reduceDIte, hl, Cell.right.injEq]
    apply Fin.ext
    change width + i.val + 1 - width - 1 = i.val
    omega

@[simp] theorem slot_coordinate {width : Nat} (i : Slot width) :
    (coordinate width i).slot = i := by
  simp only [coordinate]
  split
  · apply Fin.ext
    simp only [Cell.slot, stateSlot]
    omega
  · split <;> apply Fin.ext <;> simp only [Cell.slot, leftSlot, rightSlot] <;> omega

theorem slot_cases {width : Nat} (i : Slot width) :
    i = stateSlot width ∨ (∃ j, i = leftSlot width j) ∨ ∃ j, i = rightSlot width j := by
  have h := slot_coordinate i
  cases hc : coordinate width i with
  | state => exact Or.inl (by simpa only [hc, Cell.slot] using h.symm)
  | left j => exact Or.inr (Or.inl ⟨j, by simpa only [hc, Cell.slot] using h.symm⟩)
  | right j => exact Or.inr (Or.inr ⟨j, by simpa only [hc, Cell.slot] using h.symm⟩)

/-- Symbol codes are blank=0, false=1, true=2, separator=3. -/
def symbolValue (M : Machine) : Symbol → Value M
  | .blank => ⟨0, by omega⟩
  | .bit false => ⟨1, by omega⟩
  | .bit true => ⟨2, by omega⟩
  | .sep => ⟨3, by omega⟩

def decodeSymbol (M : Machine) (v : Value M) : Symbol :=
  match v.val with
  | 1 => .bit false
  | 2 => .bit true
  | 3 => .sep
  | _ => .blank

@[simp] theorem decodeSymbol_symbolValue (M : Machine) (s : Symbol) :
    decodeSymbol M (symbolValue M s) = s := by
  cases s with
  | blank => rfl
  | sep => rfl
  | bit b => cases b <;> rfl

theorem symbolValue_injective (M : Machine) {s t : Symbol}
    (h : symbolValue M s = symbolValue M t) : s = t := by
  have hh := congrArg (decodeSymbol M) h
  simpa using hh

inductive Control (M : Machine) where
  | halted (decision : Bool)
  | running (state : Fin (M.states + 1))

def decisionValue (M : Machine) (b : Bool) : Value M :=
  ⟨if b then 1 else 0, by cases b <;> simp⟩

def stateValue (M : Machine) (q : Fin (M.states + 1)) : Value M :=
  ⟨q.val + 2, by omega⟩

def controlValue (M : Machine) : Control M → Value M
  | .halted b => decisionValue M b
  | .running q => stateValue M q

def decodeControl (M : Machine) (v : Value M) : Control M :=
  if v.val < 2 then .halted (v.val == 1)
  else if h : v.val - 2 < M.states + 1 then .running ⟨v.val - 2, h⟩
  else .halted false

@[simp] theorem decodeControl_controlValue (M : Machine) (c : Control M) :
    decodeControl M (controlValue M c) = c := by
  cases c with
  | halted b => cases b <;> simp [controlValue, decisionValue, decodeControl]
  | running q =>
    have hl : ¬ q.val + 2 < 2 := by omega
    simp [controlValue, stateValue, decodeControl, hl, q.isLt]

theorem controlValue_injective (M : Machine) {c c' : Control M}
    (h : controlValue M c = controlValue M c') : c = c' := by
  have hh := congrArg (decodeControl M) h
  simpa using hh

def control {M : Machine} : Status M → Control M
  | .running c => .running c.state
  | .halted b _ => .halted b

def encodeCell (M : Machine) {width : Nat} (s : Status M) : Cell width → Value M
  | .state => controlValue M (control s)
  | .left i => symbolValue M (s.tape.left.getD i.val .blank)
  | .right i => symbolValue M (s.tape.right.getD i.val .blank)

def encode (M : Machine) (width : Nat) (s : Status M) : Row M width :=
  fun i => encodeCell M s (coordinate width i)

@[simp] theorem encode_slot (M : Machine) {width : Nat} (s : Status M) (c : Cell width) :
    encode M width s c.slot = encodeCell M s c := by simp [encode]

@[simp] theorem encode_state (M : Machine) (width : Nat) (s : Status M) :
    encode M width s (stateSlot width) = controlValue M (control s) :=
  encode_slot M s .state

@[simp] theorem encode_left (M : Machine) (width : Nat) (s : Status M) (i : Fin width) :
    encode M width s (leftSlot width i) = symbolValue M (s.tape.left.getD i.val .blank) :=
  encode_slot M s (.left i)

@[simp] theorem encode_right (M : Machine) (width : Nat) (s : Status M) (i : Fin width) :
    encode M width s (rightSlot width i) = symbolValue M (s.tape.right.getD i.val .blank) :=
  encode_slot M s (.right i)

theorem encode_accepted_iff (M : Machine) (width : Nat) (s : Status M) :
    encode M width s (stateSlot width) = decisionValue M true ↔ s.Accepted := by
  cases s with
  | halted b t => cases b <;> simp [control, controlValue, decisionValue, Status.Accepted]
  | running c =>
    simp only [encode_state, control, controlValue, stateValue, decisionValue,
      ↓reduceIte, Fin.mk.injEq, Status.Accepted, iff_false]
    omega

/-- One symbol may be a constant or a cell from either side of the old head. -/
inductive Source where
  | value (s : Symbol)
  | left (index : Nat)
  | right (index : Nat)

def Source.read (t : Tape) : Source → Symbol
  | .value a => a
  | .left i => t.left.getD i .blank
  | .right i => t.right.getD i .blank

/-- A single neighbor query, using an implicit blank outside the finite window. -/
def sourceTree (M : Machine) (width : Nat) : Source → Tree (2 * width + 1) (M.states + 3)
  | .value a => .value (symbolValue M a)
  | .left i =>
    if hi : i < width then .query (leftSlot width ⟨i, hi⟩) Tree.value
    else .value (symbolValue M .blank)
  | .right i =>
    if hi : i < width then .query (rightSlot width ⟨i, hi⟩) Tree.value
    else .value (symbolValue M .blank)

theorem sourceTree_eval (M : Machine) (width : Nat) (s : Status M) (src : Source)
    (hl : s.tape.left.length ≤ width) (hr : s.tape.right.length ≤ width) :
    (sourceTree M width src).eval (encode M width s) = symbolValue M (src.read s.tape) := by
  cases src with
  | value a => rfl
  | left i =>
    by_cases hi : i < width
    · simp [sourceTree, hi, Tree.eval, Source.read]
    · have hn : s.tape.left.length ≤ i := by omega
      simp [sourceTree, hi, Tree.eval, Source.read, List.getD, List.getElem?_eq_none hn]
  | right i =>
    by_cases hi : i < width
    · simp [sourceTree, hi, Tree.eval, Source.read]
    · have hn : s.tape.right.length ≤ i := by omega
      simp [sourceTree, hi, Tree.eval, Source.read, List.getD, List.getElem?_eq_none hn]

def leftSource (a : Symbol) (d : Move) (i : Nat) : Source :=
  match d with
  | .left => .left (i + 1)
  | .stay => .left i
  | .right => match i with
    | 0 => .value a
    | i + 1 => .left i

def rightSource (a : Symbol) (d : Move) (i : Nat) : Source :=
  match d with
  | .left => match i with
    | 0 => .left 0
    | 1 => .value a
    | i + 2 => .right (i + 1)
  | .stay => match i with
    | 0 => .value a
    | i + 1 => .right (i + 1)
  | .right => .right (i + 1)

theorem leftSource_read (t : Tape) (a : Symbol) (d : Move) (i : Nat) :
    (leftSource a d i).read t = ((t.write a).move d).left.getD i .blank := by
  cases d with
  | stay => rfl
  | left => rw [Tape.move_left_left_getD, Tape.write_left_getD]; rfl
  | right =>
    cases i with
    | zero => rw [Tape.move_right_left_getD_zero, Tape.write_right_getD_zero]; rfl
    | succ i => rw [Tape.move_right_left_getD_succ, Tape.write_left_getD]; rfl

theorem rightSource_read (t : Tape) (a : Symbol) (d : Move) (i : Nat) :
    (rightSource a d i).read t = ((t.write a).move d).right.getD i .blank := by
  cases d with
  | right => rw [Tape.move_right_right_getD, Tape.write_right_getD_succ]; rfl
  | stay =>
    cases i with
    | zero => rfl
    | succ i =>
      change t.right.getD (i + 1) .blank = (t.write a).right.getD (i + 1) .blank
      exact (Tape.write_right_getD_succ t a i).symm
  | left =>
    cases i with
    | zero => rw [Tape.move_left_right_getD_zero, Tape.write_left_getD]; rfl
    | succ i =>
      cases i with
      | zero => rw [Tape.move_left_right_getD_succ, Tape.write_right_getD_zero]; rfl
      | succ i => rw [Tape.move_left_right_getD_succ, Tape.write_right_getD_succ]; rfl

def haltTree (M : Machine) (width : Nat) (b : Bool) :
    Cell width → Tree (2 * width + 1) (M.states + 3)
  | .state => .value (decisionValue M b)
  | .left i => sourceTree M width (.left i.val)
  | .right i => sourceTree M width (.right i.val)

/-- A finite tree for one output cell of one decoded machine instruction. -/
def instructionTree (M : Machine) (width : Nat) :
    Instruction (M.states + 1) → Cell width → Tree (2 * width + 1) (M.states + 3)
  | .halt b, c => haltTree M width b c
  | .step _ _ q, .state => .value (stateValue M q)
  | .step a d _, .left i => sourceTree M width (leftSource a d i.val)
  | .step a d _, .right i => sourceTree M width (rightSource a d i.val)

/-- The status obtained by executing a specified single local instruction. -/
def instructionStatus (M : Machine) (t : Tape) : Instruction (M.states + 1) → Status M
  | .halt b => .halted b t
  | .step a d q => .running ⟨q, (t.write a).move d⟩

theorem haltTree_eval (M : Machine) (width : Nat) (s : Status M) (b : Bool)
    (c : Cell width) (hl : s.tape.left.length ≤ width) (hr : s.tape.right.length ≤ width) :
    (haltTree M width b c).eval (encode M width s) =
      encodeCell M (.halted b s.tape) c := by
  cases c with
  | state => rfl
  | left i => exact sourceTree_eval M width s (.left i.val) hl hr
  | right i => exact sourceTree_eval M width s (.right i.val) hl hr

theorem instructionTree_eval (M : Machine) (width : Nat) (s : Status M)
    (instruction : Instruction (M.states + 1)) (c : Cell width)
    (hl : s.tape.left.length ≤ width) (hr : s.tape.right.length ≤ width) :
    (instructionTree M width instruction c).eval (encode M width s) =
      encodeCell M (instructionStatus M s.tape instruction) c := by
  cases instruction with
  | halt b => exact haltTree_eval M width s b c hl hr
  | step a d q =>
    cases c with
    | state => rfl
    | left i =>
      rw [instructionTree, sourceTree_eval M width s _ hl hr]
      exact congrArg (symbolValue M) (leftSource_read s.tape a d i.val)
    | right i =>
      rw [instructionTree, sourceTree_eval M width s _ hl hr]
      exact congrArg (symbolValue M) (rightSource_read s.tape a d i.val)

@[simp] theorem control_window (M : Machine) (width : Nat) (s : Status M) :
    control (s.window width) = control s := by cases s <;> rfl

@[simp] theorem encodeCell_window (M : Machine) (width : Nat) (s : Status M)
    (c : Cell width) : encodeCell M (s.window width) c = encodeCell M s c := by
  cases c with
  | state => simp [encodeCell]
  | left i =>
    simp only [encodeCell, Status.window_tape, Tape.window_left_getD_lt _ _ _ i.isLt]
  | right i =>
    simp only [encodeCell, Status.window_tape, Tape.window_right_getD_lt _ _ _ i.isLt]

@[simp] theorem encode_window (M : Machine) (width : Nat) (s : Status M) :
    encode M width (s.window width) = encode M width s := by
  funext i
  exact encodeCell_window M width s (coordinate width i)

/-- Read finite control, then the scanned symbol if running, then at most one
neighbor. Every branch is a concrete finite tree of depth at most three. -/
def transitionTreeCell (M : Machine) (width : Nat) (hwidth : 0 < width)
    (c : Cell width) : Tree (2 * width + 1) (M.states + 3) :=
  .query (stateSlot width) fun v =>
    match decodeControl M v with
    | .halted b => haltTree M width b c
    | .running q => .query (rightSlot width ⟨0, hwidth⟩) fun scanned =>
      instructionTree M width (M.code q (decodeSymbol M scanned)) c

def transitionTree (M : Machine) (width : Nat) (hwidth : 0 < width)
    (i : Slot width) : Tree (2 * width + 1) (M.states + 3) :=
  transitionTreeCell M width hwidth (coordinate width i)

theorem eval_transitionTreeCell (M : Machine) (width : Nat) (hwidth : 0 < width)
    (s : Status M) (c : Cell width)
    (hl : s.tape.left.length ≤ width) (hr : s.tape.right.length ≤ width) :
    (transitionTreeCell M width hwidth c).eval (encode M width s) =
      encodeCell M (tickWindow M width s) c := by
  simp only [tickWindow, encodeCell_window]
  cases s with
  | halted b t =>
    simpa only [transitionTreeCell, Tree.eval, encode_state, control,
      decodeControl_controlValue, tick, Status.tape] using
        haltTree_eval M width (.halted b t) b c hl hr
  | running cfg =>
    simp only [transitionTreeCell, Tree.eval, encode_state, control,
      decodeControl_controlValue, encode_right, Status.tape, decodeSymbol_symbolValue]
    rw [← Tape.read_eq_getD]
    have h := instructionTree_eval M width (.running cfg)
      (M.code cfg.state cfg.tape.read) c hl hr
    cases hcode : M.code cfg.state cfg.tape.read <;>
      simpa only [hcode, instructionStatus, tick, step, Status.tape] using h

/-- Each cell of the finite successor row is exactly the result of its local
finite decision tree, on every well-sized encoded computation status. -/
theorem eval_transitionTree (M : Machine) (width : Nat) (hwidth : 0 < width)
    (s : Status M) (i : Slot width)
    (hl : s.tape.left.length ≤ width) (hr : s.tape.right.length ≤ width) :
    (transitionTree M width hwidth i).eval (encode M width s) =
      encode M width (tickWindow M width s) i :=
  eval_transitionTreeCell M width hwidth s (coordinate width i) hl hr

/-- A syntactic upper bound on the number of queries along every tree branch. -/
def QueriesAtMost {m d : Nat} : Nat → Tree m d → Prop
  | _, .value _ => True
  | 0, .query _ _ => False
  | n + 1, .query _ branches => ∀ v, QueriesAtMost n (branches v)

theorem sourceTree_queries (M : Machine) (width n : Nat) (src : Source) :
    QueriesAtMost (n + 1) (sourceTree M width src) := by
  cases src with
  | value a => trivial
  | left i => by_cases hi : i < width <;> simp [sourceTree, hi, QueriesAtMost]
  | right i => by_cases hi : i < width <;> simp [sourceTree, hi, QueriesAtMost]

theorem haltTree_queries (M : Machine) (width n : Nat) (b : Bool) (c : Cell width) :
    QueriesAtMost (n + 1) (haltTree M width b c) := by
  cases c with
  | state => trivial
  | left i => exact sourceTree_queries M width n (.left i.val)
  | right i => exact sourceTree_queries M width n (.right i.val)

theorem instructionTree_queries (M : Machine) (width n : Nat)
    (instruction : Instruction (M.states + 1)) (c : Cell width) :
    QueriesAtMost (n + 1) (instructionTree M width instruction c) := by
  cases instruction with
  | halt b => exact haltTree_queries M width n b c
  | step a d q =>
    cases c with
    | state => trivial
    | left i => exact sourceTree_queries M width n _
    | right i => exact sourceTree_queries M width n _

theorem transitionTree_queries (M : Machine) (width : Nat) (hwidth : 0 < width)
    (i : Slot width) : QueriesAtMost 3 (transitionTree M width hwidth i) := by
  intro v
  cases hc : decodeControl M v with
  | halted b => simpa only [hc] using haltTree_queries M width 1 b (coordinate width i)
  | running q =>
    simp only [hc, QueriesAtMost]
    intro scanned
    exact instructionTree_queries M width 0 _ _

theorem sum_map_le_constant {α : Type} (xs : List α) (f : α → Nat) (bound : Nat)
    (h : ∀ x ∈ xs, f x ≤ bound) : (xs.map f).sum ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x List.mem_cons_self
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem leaves_le_of_queries {m d : Nat} (n : Nat) (tree : Tree m d)
    (h : QueriesAtMost n tree) : tree.leaves ≤ (d + 1) ^ n := by
  induction n generalizing tree with
  | zero =>
    cases tree with
    | value v => simp [Tree.leaves]
    | query slot branches => exact False.elim h
  | succ n ih =>
    cases tree with
    | value v =>
      simp only [Tree.leaves]
      exact Nat.one_le_pow _ _ (by omega)
    | query slot branches =>
      have hs := sum_map_le_constant (List.finRange (d + 1))
        (fun v => (branches v).leaves) ((d + 1) ^ n) (fun v _ => ih _ (h v))
      simpa only [Tree.leaves, List.length_finRange, Nat.pow_succ, Nat.mul_comm] using hs

theorem transitionTree_leaves_le (M : Machine) (width : Nat) (hwidth : 0 < width)
    (i : Slot width) : (transitionTree M width hwidth i).leaves ≤ (M.states + 4) ^ 3 :=
  leaves_le_of_queries 3 _ (transitionTree_queries M width hwidth i)

/-- Each successor-cell constraint contains at most `D^4` forbidden tuples,
where `D` is the fixed finite-control/symbol domain of this machine. -/
theorem transitionTree_encode_length_le (M : Machine) (width : Nat) (hwidth : 0 < width)
    (i target : Slot width) :
    ((transitionTree M width hwidth i).encode target).length ≤ (M.states + 4) ^ 4 := by
  have he := LocalConstraint.encode_length_le (transitionTree M width hwidth i) target
  have hl := Nat.mul_le_mul_left (M.states + 4) (transitionTree_leaves_le M width hwidth i)
  have hp : (M.states + 4) * (M.states + 4) ^ 3 = (M.states + 4) ^ 4 := by
    calc
      (M.states + 4) * (M.states + 4) ^ 3 = (M.states + 4) ^ 3 * (M.states + 4) :=
        Nat.mul_comm _ _
      _ = (M.states + 4) ^ 4 := (Nat.pow_succ _ 3).symm
  rw [hp] at hl
  exact Nat.le_trans he hl

end Complexity.FiniteRows
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/WordShape.lean` (module `CobhamLean.Vendor.Complexity.WordShape`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/WordShape.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Local conditions describing a variable-length binary word followed by blanks.
These conditions allow certificates of every length up to a bound, rather than
silently replacing the NP verifier by one expecting fixed-length witnesses.
-/

@[expose] public section

namespace Complexity

def WordShaped (xs : List Symbol) : Prop :=
  (∀ i, xs.getD i .blank ≠ .sep) ∧
  (∀ i, xs.getD i .blank = .blank → xs.getD (i + 1) .blank = .blank)

theorem wordShaped_tail {a : Symbol} {xs : List Symbol}
    (h : WordShaped (a :: xs)) : WordShaped xs := by
  constructor
  · intro i
    simpa only [List.getD_cons_succ] using h.1 (i + 1)
  · intro i hi
    have hh := h.2 (i + 1)
    simpa only [List.getD_cons_succ] using hh hi

theorem wordShaped_blank {xs : List Symbol} (h : WordShaped xs)
    (hzero : xs.getD 0 .blank = .blank) : BlankEq xs [] := by
  intro i
  change xs.getD i .blank = .blank
  induction i with
  | zero => exact hzero
  | succ i ih => exact h.2 i ih

/-- The local shape rules exclude nonblank symbols after the first blank. -/
theorem wordShaped_bits {xs : List Symbol} (h : WordShaped xs) :
    BlankEq xs ((Tape.bits xs).map Symbol.bit) := by
  induction xs with
  | nil => exact BlankEq.refl []
  | cons a xs ih =>
    cases a with
    | blank => exact wordShaped_blank h rfl
    | bit b => exact (ih (wordShaped_tail h)).cons (.bit b)
    | sep => exact False.elim (h.1 0 rfl)

theorem wordShaped_bits_length {xs : List Symbol} (h : WordShaped xs) :
    ∃ word : List Bool, word.length ≤ xs.length ∧ BlankEq xs (word.map Symbol.bit) :=
  ⟨Tape.bits xs, Tape.bits_length_le xs, wordShaped_bits h⟩

theorem wordShaped_map_bits (word : List Bool) : WordShaped (word.map Symbol.bit) := by
  induction word with
  | nil => simp [WordShaped]
  | cons b word ih =>
    constructor
    · intro i
      cases i with
      | zero => simp
      | succ i => simpa only [List.map_cons, List.getD_cons_succ] using ih.1 i
    · intro i hi
      cases i with
      | zero => simp at hi
      | succ i =>
        simpa only [List.map_cons, List.getD_cons_succ] using ih.2 i hi

theorem wordShaped_of_blankEq {xs ys : List Symbol} (h : BlankEq xs ys)
    (hy : WordShaped ys) : WordShaped xs := by
  constructor
  · intro i
    simpa only [h i] using hy.1 i
  · intro i hi
    rw [h i] at hi
    rw [h (i + 1)]
    exact hy.2 i hi

theorem wordShaped_iff {xs : List Symbol} :
    WordShaped xs ↔ ∃ word : List Bool, BlankEq xs (word.map Symbol.bit) := by
  constructor
  · intro h
    exact ⟨Tape.bits xs, wordShaped_bits h⟩
  · intro ⟨word, h⟩
    exact wordShaped_of_blankEq h (wordShaped_map_bits word)

/-- Shape only needs to be checked inside the represented list: the infinite
implicit suffix is already entirely blank. -/
theorem wordShaped_of_local (xs : List Symbol)
    (hsym : ∀ i, i < xs.length → xs.getD i .blank ≠ .sep)
    (hblank : ∀ i, i + 1 < xs.length →
      xs.getD i .blank = .blank → xs.getD (i + 1) .blank = .blank) :
    WordShaped xs := by
  constructor
  · intro i
    by_cases hi : i < xs.length
    · exact hsym i hi
    · simp [List.getD, List.getElem?_eq_none (by omega : xs.length ≤ i)]
  · intro i hi
    by_cases hnext : i + 1 < xs.length
    · exact hblank i hnext hi
    · simp [List.getD, List.getElem?_eq_none (by omega : xs.length ≤ i + 1)]

end Complexity
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/InitialWord.lean` (module `CobhamLean.Vendor.Complexity.InitialWord`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/InitialWord.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Initial-row constraints for a fixed binary pfx followed by an arbitrary
certificate of length at most a bound. The certificate may end early; local
blank-propagation constraints require the rest of the window to be blank.
-/

@[expose] public section

namespace Complexity.InitialWord

open CSPSAT LocalConstraint FiniteRows

def pin {m d : Nat} (slot : Fin m) (value : Fin (d + 1)) : Instance m d :=
  (Tree.value value).encode slot

@[simp] theorem pin_correct {m d : Nat} (r : Valuation m d)
    (slot : Fin m) (value : Fin (d + 1)) :
    Satisfied r (pin slot value) ↔ r slot = value := value_encode_correct r slot value

def allow {m d : Nat} (slot : Fin m) (values : List (Fin (d + 1))) : Instance m d :=
  ((List.finRange (d + 1)).filter (fun v => !values.contains v)).map
    (fun v => [(slot, v)])

theorem allow_correct {m d : Nat} (r : Valuation m d)
    (slot : Fin m) (values : List (Fin (d + 1))) :
    Satisfied r (allow slot values) ↔ r slot ∈ values := by
  constructor
  · intro h
    by_cases hm : r slot ∈ values
    · exact hm
    have hb : r slot ∈ (List.finRange (d + 1)).filter (fun v => !values.contains v) := by
      simp [hm]
    have hx := h [(slot, r slot)] (List.mem_map.mpr ⟨r slot, hb, rfl⟩)
    obtain ⟨atom, ha, hn⟩ := hx
    simp only [List.mem_singleton] at ha
    subst atom
    exact False.elim (hn rfl)
  · intro h tuple ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    have hn : v ∉ values := by simpa using (List.mem_filter.mp hv).2
    refine ⟨(slot, v), by simp, ?_⟩
    intro heq
    change r slot = v at heq
    exact hn (heq ▸ h)

theorem satisfied_append {m d : Nat} (r : Valuation m d) (a b : Instance m d) :
    Satisfied r (a ++ b) ↔ Satisfied r a ∧ Satisfied r b := by
  simp only [Satisfied, List.mem_append, or_imp, forall_and]

def witnessValues (M : Machine) : List (Value M) :=
  [symbolValue M .blank, symbolValue M (.bit false), symbolValue M (.bit true)]

def rightCell (M : Machine) (width : Nat) (pfx : List Bool) (bound : Nat)
    (i : Fin width) : Instance (2 * width + 1) (M.states + 3) :=
  if i.val < pfx.length then
    pin (rightSlot width i) (symbolValue M ((pfx.map Symbol.bit).getD i.val .blank))
  else if i.val < pfx.length + bound then
    allow (rightSlot width i) (witnessValues M)
  else pin (rightSlot width i) (symbolValue M .blank)

def blankCell (M : Machine) (width : Nat) (pfx : List Bool) (bound : Nat)
    (fit : pfx.length + bound ≤ width) (i : Fin width) :
    Instance (2 * width + 1) (M.states + 3) :=
  if h : pfx.length ≤ i.val ∧ i.val + 1 < pfx.length + bound then
    guard (rightSlot width i, symbolValue M .blank)
      (pin (rightSlot width ⟨i.val + 1, by omega⟩) (symbolValue M .blank))
  else []

def problem (M : Machine) (width : Nat) (pfx : List Bool) (bound : Nat)
    (fit : pfx.length + bound ≤ width) : Instance (2 * width + 1) (M.states + 3) :=
  pin (stateSlot width) (stateValue M M.start) ++
  (List.finRange width).flatMap (fun i => pin (leftSlot width i) (symbolValue M .blank)) ++
  (List.finRange width).flatMap (rightCell M width pfx bound) ++
  (List.finRange width).flatMap (blankCell M width pfx bound fit)

def Conditions (M : Machine) (width : Nat) (pfx : List Bool) (bound : Nat)
    (fit : pfx.length + bound ≤ width) (r : Row M width) : Prop :=
  r (stateSlot width) = stateValue M M.start ∧
  (∀ i, r (leftSlot width i) = symbolValue M .blank) ∧
  (∀ i, if i.val < pfx.length then
      r (rightSlot width i) = symbolValue M ((pfx.map Symbol.bit).getD i.val .blank)
    else if i.val < pfx.length + bound then
      r (rightSlot width i) ∈ witnessValues M
    else r (rightSlot width i) = symbolValue M .blank) ∧
  (∀ i : Fin width, ∀ h : pfx.length ≤ i.val ∧ i.val + 1 < pfx.length + bound,
    r (rightSlot width i) = symbolValue M .blank →
      r (rightSlot width ⟨i.val + 1, by omega⟩) = symbolValue M .blank)

theorem problem_correct (M : Machine) (width : Nat) (pfx : List Bool) (bound : Nat)
    (fit : pfx.length + bound ≤ width) (r : Row M width) :
    Satisfied r (problem M width pfx bound fit) ↔ Conditions M width pfx bound fit r := by
  have hr (i : Fin width) : Satisfied r (rightCell M width pfx bound i) ↔
      (if i.val < pfx.length then
        r (rightSlot width i) = symbolValue M ((pfx.map Symbol.bit).getD i.val .blank)
      else if i.val < pfx.length + bound then r (rightSlot width i) ∈ witnessValues M
      else r (rightSlot width i) = symbolValue M .blank) := by
    simp only [rightCell]
    split
    · exact pin_correct _ _ _
    · split
      · exact allow_correct _ _ _
      · exact pin_correct _ _ _
  have hb (i : Fin width) : Satisfied r (blankCell M width pfx bound fit i) ↔
      (∀ h : pfx.length ≤ i.val ∧ i.val + 1 < pfx.length + bound,
        r (rightSlot width i) = symbolValue M .blank →
          r (rightSlot width ⟨i.val + 1, by omega⟩) = symbolValue M .blank) := by
    by_cases hc : pfx.length ≤ i.val ∧ i.val + 1 < pfx.length + bound
    · simp [blankCell, hc, satisfied_guard_iff]
    · simp [blankCell, hc, Satisfied]
  simp only [problem, satisfied_append, pin_correct, satisfied_flatMap_iff,
    List.mem_finRange, true_implies, hr, hb, Conditions]
  simp only [and_assoc]

def witnessSymbols (M : Machine) (width : Nat) (pfx : List Bool) (bound : Nat)
    (fit : pfx.length + bound ≤ width) (r : Row M width) : List Symbol :=
  List.ofFn (fun i : Fin bound =>
    decodeSymbol M (r (rightSlot width ⟨pfx.length + i.val, by omega⟩)))

@[simp] theorem witnessSymbols_length (M : Machine) (width : Nat) (pfx : List Bool)
    (bound : Nat) (fit : pfx.length + bound ≤ width) (r : Row M width) :
    (witnessSymbols M width pfx bound fit r).length = bound := by
  simp [witnessSymbols]

theorem witnessSymbols_getD (M : Machine) (width : Nat) (pfx : List Bool)
    (bound : Nat) (fit : pfx.length + bound ≤ width) (r : Row M width)
    (i : Fin bound) :
    (witnessSymbols M width pfx bound fit r).getD i.val .blank =
      decodeSymbol M (r (rightSlot width ⟨pfx.length + i.val, by omega⟩)) := by
  simp [witnessSymbols, List.getD, i.isLt]

theorem symbolValue_decode_of_mem (M : Machine) (value : Value M)
    (h : value ∈ witnessValues M) : symbolValue M (decodeSymbol M value) = value := by
  simp only [witnessValues, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp

theorem decode_ne_sep_of_mem (M : Machine) (value : Value M)
    (h : value ∈ witnessValues M) : decodeSymbol M value ≠ .sep := by
  simp only [witnessValues, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp

theorem witnessSymbols_shaped (M : Machine) (width : Nat) (pfx : List Bool)
    (bound : Nat) (fit : pfx.length + bound ≤ width) (r : Row M width)
    (h : Conditions M width pfx bound fit r) :
    WordShaped (witnessSymbols M width pfx bound fit r) := by
  have hm (i : Fin bound) :
      r (rightSlot width ⟨pfx.length + i.val, by omega⟩) ∈ witnessValues M := by
    have hi := h.2.2.1 (⟨pfx.length + i.val, by omega⟩ : Fin width)
    simpa [show ¬ pfx.length + i.val < pfx.length by omega,
      show pfx.length + i.val < pfx.length + bound by omega] using hi
  apply wordShaped_of_local
  · intro i hi
    have hib : i < bound := by simpa using hi
    rw [witnessSymbols_getD M width pfx bound fit r ⟨i, hib⟩]
    exact decode_ne_sep_of_mem M _ (hm ⟨i, hib⟩)
  · intro i hi hblank
    have hib : i < bound := by simpa using Nat.lt_trans (Nat.lt_succ_self i) hi
    have hinext : i + 1 < bound := by simpa using hi
    rw [witnessSymbols_getD M width pfx bound fit r ⟨i, hib⟩] at hblank
    rw [witnessSymbols_getD M width pfx bound fit r ⟨i + 1, hinext⟩]
    have hraw : r (rightSlot width ⟨pfx.length + i, by omega⟩) = symbolValue M .blank := by
      rw [← symbolValue_decode_of_mem M _ (hm ⟨i, hib⟩), hblank]
    have hnext := h.2.2.2 (⟨pfx.length + i, by omega⟩ : Fin width) (by constructor <;> dsimp <;> omega) hraw
    have hidx : pfx.length + (i + 1) = (pfx.length + i) + 1 := by omega
    simp [hidx, hnext]


theorem getD_append_left {xs ys : List Symbol} {i : Nat} (hi : i < xs.length) :
    (xs ++ ys).getD i .blank = xs.getD i .blank := by
  simp only [List.getD, List.getElem?_append_left hi]

theorem getD_append_right {xs ys : List Symbol} {i : Nat} (hi : xs.length ≤ i) :
    (xs ++ ys).getD i .blank = ys.getD (i - xs.length) .blank := by
  simp only [List.getD, List.getElem?_append_right hi]

theorem getD_map_bit_cases (word : List Bool) (i : Nat) :
    (word.map Symbol.bit).getD i .blank = .blank ∨
      (word.map Symbol.bit).getD i .blank = .bit false ∨
      (word.map Symbol.bit).getD i .blank = .bit true := by
  simp only [List.getD, List.getElem?_map]
  cases word[i]? with
  | none => simp
  | some b => cases b <;> simp

theorem encode_window (M : Machine) (width : Nat) (s : Status M) :
    FiniteRows.encode M width (s.window width) = FiniteRows.encode M width s := by
  funext slot
  rcases slot_cases slot with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · cases s <;> rfl
  · simp only [encode_left, Status.window_tape, Tape.window_left_getD_lt _ _ _ i.isLt]
  · simp only [encode_right, Status.window_tape, Tape.window_right_getD_lt _ _ _ i.isLt]

theorem initial_conditions (M : Machine) (width : Nat) (pfx word : List Bool)
    (bound : Nat) (fit : pfx.length + bound ≤ width) (hw : word.length ≤ bound) :
    Conditions M width pfx bound fit
      (FiniteRows.encode M width (.running (initial M (pfx ++ word)))) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i
    simp [Status.tape, initial, Tape.ofInput]
  · intro i
    simp only [encode_right, Status.tape, initial, Tape.ofInput, List.map_append]
    by_cases hp : i.val < pfx.length
    · simp only [hp, ↓reduceIte]
      rw [getD_append_left (by simpa using hp)]
    · simp only [hp, ↓reduceIte]
      rw [getD_append_right (by simpa using (by omega : pfx.length ≤ i.val))]
      simp only [List.length_map]
      by_cases hb : i.val < pfx.length + bound
      · simp only [hb, ↓reduceIte]
        rcases getD_map_bit_cases word (i.val - pfx.length) with h | h | h <;>
          simp only [h, witnessValues, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true, eq_self]
      · simp only [hb, ↓reduceIte]
        have hlen : (word.map Symbol.bit).length ≤ i.val - pfx.length := by
          simp only [List.length_map]; omega
        simp [List.getD, List.getElem?_eq_none hlen]
  · intro i hi hblank
    simp only [encode_right, Status.tape, initial, Tape.ofInput] at hblank ⊢
    apply congrArg (symbolValue M)
    exact (wordShaped_map_bits (pfx ++ word)).2 i.val
      (symbolValue_injective M hblank)

theorem conditions_initial (M : Machine) (width : Nat) (pfx : List Bool)
    (bound : Nat) (fit : pfx.length + bound ≤ width) (r : Row M width)
    (h : Conditions M width pfx bound fit r) :
    ∃ word : List Bool, word.length ≤ bound ∧
      r = FiniteRows.encode M width (.running (initial M (pfx ++ word))) := by
  obtain ⟨word, hlen, heq⟩ := wordShaped_bits_length
    (witnessSymbols_shaped M width pfx bound fit r h)
  have hw : word.length ≤ bound := by simpa using hlen
  refine ⟨word, hw, ?_⟩
  funext slot
  rcases slot_cases slot with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact h.1
  · simpa [Status.tape, initial, Tape.ofInput] using h.2.1 i
  · simp only [encode_right, Status.tape, initial, Tape.ofInput, List.map_append]
    have hc := h.2.2.1 i
    by_cases hp : i.val < pfx.length
    · simp only [hp, ↓reduceIte] at hc
      rw [getD_append_left (by simpa using hp)]
      exact hc
    · simp only [hp, ↓reduceIte] at hc
      rw [getD_append_right (by simpa using (by omega : pfx.length ≤ i.val))]
      simp only [List.length_map]
      by_cases hb : i.val < pfx.length + bound
      · simp only [hb, ↓reduceIte] at hc
        have hj : i.val - pfx.length < bound := by omega
        have hval := heq (i.val - pfx.length)
        rw [witnessSymbols_getD M width pfx bound fit r ⟨i.val - pfx.length, hj⟩] at hval
        have hi : (⟨pfx.length + (i.val - pfx.length), by omega⟩ : Fin width) = i := by
          apply Fin.ext; dsimp; omega
        rw [hi] at hval
        rw [← hval]
        exact (symbolValue_decode_of_mem M _ hc).symm
      · simp only [hb, ↓reduceIte] at hc
        have hout : (word.map Symbol.bit).length ≤ i.val - pfx.length := by
          simp only [List.length_map]; omega
        simpa only [List.getD, List.getElem?_eq_none hout, Option.getD_none] using hc

/-- Every satisfying initial row is precisely a fixed input prefix followed by
one binary certificate of permitted length, with blank cells elsewhere. -/
theorem problem_iff (M : Machine) (width : Nat) (pfx : List Bool)
    (bound : Nat) (fit : pfx.length + bound ≤ width) (r : Row M width) :
    Satisfied r (problem M width pfx bound fit) ↔
      ∃ word : List Bool, word.length ≤ bound ∧
        r = FiniteRows.encode M width
          ((Status.running (initial M (pfx ++ word))).window width) := by
  rw [problem_correct]
  constructor
  · intro h
    obtain ⟨word, hw, heq⟩ := conditions_initial M width pfx bound fit r h
    exact ⟨word, hw, (encode_window M width _).symm ▸ heq⟩
  · rintro ⟨word, hw, rfl⟩
    rw [encode_window]
    exact initial_conditions M width pfx word bound fit hw

end Complexity.InitialWord
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/CookLevin.lean` (module `CobhamLean.Vendor.Complexity.CookLevin`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/CookLevin.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Machine computation tableaux, using explicit finite transition trees and the
proved finite-domain CSP-to-CNF translation. These theorems connect generated
CNF satisfiability to actual bounded runs of the concrete Turing machine.
Polynomial-time implementation of the generator is a separate obligation.
-/

@[expose] public section

namespace Complexity.CookLevin

open CSPSAT LocalConstraint

def transitionSystem (M : Machine) (width : Nat) (hwidth : 0 < width) :
    Tableau.System (2 * width) (M.states + 3) :=
  FiniteRows.transitionTree M width hwidth

theorem next_encode (M : Machine) (width : Nat) (hwidth : 0 < width) (s : Status M)
    (hl : s.tape.left.length ≤ width) (hr : s.tape.right.length ≤ width) :
    Tableau.next (transitionSystem M width hwidth) (FiniteRows.encode M width s) =
      FiniteRows.encode M width (tickWindow M width s) := by
  funext i
  exact FiniteRows.eval_transitionTree M width hwidth s i hl hr

/-- The concrete finite transition trees simulate every step of the windowed
machine, not an abstract or assumed transition relation. -/
theorem iterate_encode (M : Machine) (width : Nat) (hwidth : 0 < width)
    (steps : Nat) (s : Status M)
    (hl : s.tape.left.length = width) (hr : s.tape.right.length = width) :
    Tableau.iterate (transitionSystem M width hwidth) steps (FiniteRows.encode M width s) =
      FiniteRows.encode M width (evolveWindow M width steps s) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [Tableau.iterate, ih, evolveWindow_succ_eq_tickWindow]
      have hlen := evolveWindow_lengths M width steps s ⟨hl, hr⟩
      exact next_encode M width hwidth _ (Nat.le_of_eq hlen.1) (Nat.le_of_eq hlen.2)

def initialRow (M : Machine) (width : Nat) (input : List Bool) :
    FiniteRows.Row M width :=
  FiniteRows.encode M width ((Status.running (initial M input)).window width)

theorem iterate_initialRow (M : Machine) (width : Nat) (hwidth : 0 < width)
    (steps : Nat) (input : List Bool) :
    Tableau.iterate (transitionSystem M width hwidth) steps (initialRow M width input) =
      FiniteRows.encode M width (boundedRun M width steps input) := by
  exact iterate_encode M width hwidth steps _ (by simp) (by simp)

def accepting (M : Machine) (width : Nat) : Instance (2 * width + 1) (M.states + 3) :=
  InitialWord.pin (FiniteRows.stateSlot width) (FiniteRows.decisionValue M true)

theorem accepting_correct (M : Machine) (width : Nat) (s : Status M) :
    Satisfied (FiniteRows.encode M width s) (accepting M width) ↔ s.Accepted := by
  rw [accepting, InitialWord.pin_correct, FiniteRows.encode_accepted_iff]

theorem iterate_initialRow_accepted_iff (M : Machine) (width : Nat) (hwidth : 0 < width)
    (steps : Nat) (input : List Bool) (hsize : input.length + 2 * steps ≤ width) :
    Satisfied (Tableau.iterate (transitionSystem M width hwidth) steps
      (initialRow M width input)) (accepting M width) ↔
      ∃ tape, runInput M steps input = some (true, tape) := by
  rw [iterate_initialRow, accepting_correct]
  exact boundedRun_accepted_iff M width steps input hsize

/-- Constrain an entire finite row to a specified value. -/
def pinRow {m d : Nat} (row : Valuation m d) : Instance m d :=
  (List.finRange m).flatMap (fun slot => InitialWord.pin slot (row slot))

theorem pinRow_correct {m d : Nat} (row value : Valuation m d) :
    Satisfied value (pinRow row) ↔ value = row := by
  simp only [pinRow, satisfied_flatMap_iff, List.mem_finRange, true_implies,
    InitialWord.pin_correct]
  constructor
  · exact fun h => funext h
  · intro h i
    exact congrFun h i

/-- The CNF for one fully specified binary input and an instruction horizon. -/
def fixedInputFormula (M : Machine) (width steps : Nat) (hwidth : 0 < width)
    (input : List Bool) : SAT.CNF :=
  CSPSAT.encode (Tableau.problem (transitionSystem M width hwidth) steps
    (pinRow (initialRow M width input)) (accepting M width))

theorem fixedInputFormula_correct (M : Machine) (width steps : Nat) (hwidth : 0 < width)
    (input : List Bool) (hsize : input.length + 2 * steps ≤ width) :
    SAT.Satisfiable (fixedInputFormula M width steps hwidth input) ↔
      ∃ tape, runInput M steps input = some (true, tape) := by
  rw [fixedInputFormula, Tableau.satisfiable_encode_iff]
  constructor
  · rintro ⟨row, hi, hf⟩
    have heq := (pinRow_correct _ _).mp hi
    subst row
    exact (iterate_initialRow_accepted_iff M width hwidth steps input hsize).mp hf
  · intro h
    exact ⟨initialRow M width input, (pinRow_correct _ _).mpr rfl,
      (iterate_initialRow_accepted_iff M width hwidth steps input hsize).mpr h⟩

/-- The actual verifier tableau allows an arbitrary bounded binary certificate
after a fixed prefix; its validity is enforced by explicit initial-row clauses. -/
def formula (M : Machine) (width steps : Nat) (hwidth : 0 < width)
    (pfx : List Bool) (bound : Nat) (fit : pfx.length + bound ≤ width) : SAT.CNF :=
  CSPSAT.encode (Tableau.problem (transitionSystem M width hwidth) steps
    (InitialWord.problem M width pfx bound fit) (accepting M width))

/-- Correctness of the certificate-guessing tableau, with an explicit tape
window large enough for every permitted certificate and every counted step. -/
theorem formula_correct (M : Machine) (width steps : Nat) (hwidth : 0 < width)
    (pfx : List Bool) (bound : Nat) (fit : pfx.length + bound ≤ width)
    (hsize : pfx.length + bound + 2 * steps ≤ width) :
    SAT.Satisfiable (formula M width steps hwidth pfx bound fit) ↔
      ∃ witness : List Bool, witness.length ≤ bound ∧
        ∃ tape, runInput M steps (pfx ++ witness) = some (true, tape) := by
  rw [formula, Tableau.satisfiable_encode_iff]
  constructor
  · rintro ⟨row, hi, hf⟩
    obtain ⟨witness, hw, hrow⟩ := (InitialWord.problem_iff M width pfx bound fit row).mp hi
    change row = initialRow M width (pfx ++ witness) at hrow
    subst row
    have hinput : (pfx ++ witness).length + 2 * steps ≤ width := by
      simp only [List.length_append]
      omega
    exact ⟨witness, hw,
      (iterate_initialRow_accepted_iff M width hwidth steps _ hinput).mp hf⟩
  · rintro ⟨witness, hw, tape, hrun⟩
    have hinput : (pfx ++ witness).length + 2 * steps ≤ width := by
      simp only [List.length_append]
      omega
    refine ⟨initialRow M width (pfx ++ witness), ?_, ?_⟩
    · exact (InitialWord.problem_iff M width pfx bound fit _).mpr ⟨witness, hw, rfl⟩
    · exact (iterate_initialRow_accepted_iff M width hwidth steps _ hinput).mpr ⟨tape, hrun⟩

def windowWidth (steps : Nat) (pfx : List Bool) (bound : Nat) : Nat :=
  pfx.length + bound + 2 * steps + 1

/-- A total, concrete CNF generator for bounded certificate verification. -/
def compile (M : Machine) (steps : Nat) (pfx : List Bool) (bound : Nat) : SAT.CNF :=
  formula M (windowWidth steps pfx bound) steps (by unfold windowWidth; omega)
    pfx bound (by unfold windowWidth; omega)

theorem compile_correct (M : Machine) (steps : Nat) (pfx : List Bool) (bound : Nat) :
    SAT.Satisfiable (compile M steps pfx bound) ↔
      ∃ witness : List Bool, witness.length ≤ bound ∧
        ∃ tape, runInput M steps (pfx ++ witness) = some (true, tape) := by
  apply formula_correct
  unfold windowWidth
  omega

def reduceToSAT (M : Machine) (steps : Nat) (pfx : List Bool) (bound : Nat) : SAT.Word :=
  SAT.encode (compile M steps pfx bound)

theorem reduceToSAT_correct (M : Machine) (steps : Nat) (pfx : List Bool) (bound : Nat) :
    SAT.SAT (reduceToSAT M steps pfx bound) ↔
      ∃ witness : List Bool, witness.length ≤ bound ∧
        ∃ tape, runInput M steps (pfx ++ witness) = some (true, tape) := by
  rw [reduceToSAT, SAT.SAT_encode_iff, compile_correct]

def reduceToThreeSAT (M : Machine) (steps : Nat) (pfx : List Bool) (bound : Nat) : SAT.Word :=
  SAT.encode (ThreeSAT.toThreeCNF (compile M steps pfx bound))

theorem reduceToThreeSAT_correct (M : Machine) (steps : Nat) (pfx : List Bool) (bound : Nat) :
    SAT.ThreeSAT (reduceToThreeSAT M steps pfx bound) ↔
      ∃ witness : List Bool, witness.length ≤ bound ∧
        ∃ tape, runInput M steps (pfx ++ witness) = some (true, tape) := by
  simp only [reduceToThreeSAT, SAT.ThreeSAT_encode_iff, ThreeSAT.toThreeCNF_three,
    true_and, ThreeSAT.toThreeCNF_equisatisfiable, compile_correct]

/-- The portion of the standard pair encoding that precedes its certificate. -/
def verifierPrefix (input : Word) : Word :=
  List.replicate input.length true ++ false :: input

theorem verifierPrefix_append (input witness : Word) :
    verifierPrefix input ++ witness = pairWords input witness := by
  simp [verifierPrefix, pairWords, List.append_assoc]

@[simp] theorem verifierPrefix_length (input : Word) :
    (verifierPrefix input).length = 2 * input.length + 1 := by
  simp [verifierPrefix]
  omega

def verifierSAT (M : Machine) (wc wk rc rk : Nat) (input : Word) : Word :=
  reduceToSAT M (powerBound rc rk input.length) (verifierPrefix input)
    (powerBound wc wk input.length)

def verifierThreeSAT (M : Machine) (wc wk rc rk : Nat) (input : Word) : Word :=
  reduceToThreeSAT M (powerBound rc rk input.length) (verifierPrefix input)
    (powerBound wc wk input.length)

theorem verifierSAT_correct (M : Machine) (wc wk rc rk : Nat) (input : Word) :
    SAT.SAT (verifierSAT M wc wk rc rk input) ↔
      ∃ witness : Word, witness.length ≤ powerBound wc wk input.length ∧
        ∃ tape, runInput M (powerBound rc rk input.length)
          (pairWords input witness) = some (true, tape) := by
  simp only [verifierSAT, reduceToSAT_correct, verifierPrefix_append]

theorem verifierThreeSAT_correct (M : Machine) (wc wk rc rk : Nat) (input : Word) :
    SAT.ThreeSAT (verifierThreeSAT M wc wk rc rk input) ↔
      ∃ witness : Word, witness.length ≤ powerBound wc wk input.length ∧
        ∃ tape, runInput M (powerBound rc rk input.length)
          (pairWords input witness) = some (true, tape) := by
  simp only [verifierThreeSAT, reduceToThreeSAT_correct, verifierPrefix_append]

/-- Every machine-based NP language has the correct SAT and 3-SAT instances
under these explicit tableau generators. This is a semantic result; it does not
claim polynomial-time reducibility before generator runtimes are proved. -/
theorem inNP_semantic_reductions {L : Language} (hL : InNP L) :
    ∃ M : Machine, ∃ wc wk rc rk,
      (∀ input, L input ↔ SAT.SAT (verifierSAT M wc wk rc rk input)) ∧
      (∀ input, L input ↔ SAT.ThreeSAT (verifierThreeSAT M wc wk rc rk input)) := by
  obtain ⟨M, wc, wk, tc, tk, hclock⟩ := inNP_clocked hL
  refine ⟨M, wc, wk, tc * (wc + 4) ^ tk, (wk + 1) * tk, ?_, ?_⟩
  · intro input
    exact (hclock input).trans (verifierSAT_correct M wc wk _ _ input).symm
  · intro input
    exact (hclock input).trans (verifierThreeSAT_correct M wc wk _ _ input).symm

theorem transitionSystem_leaves_le (M : Machine) (width : Nat) (hwidth : 0 < width) :
    Tableau.systemLeaves (transitionSystem M width hwidth) ≤
      (2 * width + 1) * (M.states + 4) ^ 3 := by
  have h := FiniteRows.sum_map_le_constant (List.finRange (2 * width + 1))
    (fun i => (FiniteRows.transitionTree M width hwidth i).leaves) ((M.states + 4) ^ 3)
    (fun i _ => FiniteRows.transitionTree_leaves_le M width hwidth i)
  simpa [Tableau.systemLeaves, transitionSystem] using h

end Complexity.CookLevin
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/InitialEmitter.lean` (module `CobhamLean.Vendor.Complexity.InitialEmitter`). Core-only source: compatibility preamble. 1 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/InitialEmitter.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
First-order clause generation for the standard verifier input prefix and its
bounded certificate. Input bits are inspected individually by `ifInput`.
-/

@[expose] public section

namespace Complexity.InitialEmitter

open StackTableauEmitter

set_option backward.isDefEq.respectTransparency false

local instance {n : Nat} : Add (NumExpr n) := ⟨NumExpr.add⟩
local instance {n : Nat} : Mul (NumExpr n) := ⟨NumExpr.mul⟩
local instance {n : Nat} : Sub (NumExpr n) := ⟨NumExpr.sub⟩
local instance {n k : Nat} : OfNat (NumExpr n) k := ⟨NumExpr.const k⟩

def rightIndex {n : Nat} (width i : NumExpr n) : NumExpr n := width + i + 1

def pin {n : Nat} (M : Machine) (slot : NumExpr n) (value : FiniteRows.Value M) :
    ClauseProgram n := (ConstraintEmitter.Tree.value value).program slot

def allow {n : Nat} (M : Machine) (slot : NumExpr n) : ClauseProgram n :=
  ConstraintEmitter.sequence
    (((List.finRange (M.states + 4)).filter (fun v => !(InitialWord.witnessValues M).contains v)).map
      (fun v => .clause [ConstraintEmitter.negative (M.states + 3) slot v.val]))

def rightCell {n : Nat} (M : Machine) (width inputLength bound i : NumExpr n) : ClauseProgram n :=
  let slot := rightIndex width i
  let blank := pin M slot (FiniteRows.symbolValue M .blank)
  let zero := pin M slot (FiniteRows.symbolValue M (.bit false))
  let one := pin M slot (FiniteRows.symbolValue M (.bit true))
  .ifLe (i + 1) inputLength one
    (.ifLe i inputLength zero
      (.ifLe (i + 1) (2 * inputLength + 1)
        (.ifInput (i - (inputLength + 1)) blank zero one)
        (.ifLe (i + 1) (2 * inputLength + 1 + bound) (allow M slot) blank)))

def blankCell {n : Nat} (M : Machine) (width inputLength bound i : NumExpr n) : ClauseProgram n :=
  .ifLe (2 * inputLength + 1) i
    (.ifLe (i + 2) (2 * inputLength + 1 + bound)
      ((ConstraintEmitter.Tree.value (FiniteRows.symbolValue M .blank)).programWith
        (rightIndex width (i + 1))
        [ConstraintEmitter.negative (M.states + 3) (rightIndex width i)
          (FiniteRows.symbolValue M .blank).val])
      .skip)
    .skip

def program {n : Nat} (M : Machine) (width inputLength bound : NumExpr n) : ClauseProgram n :=
  .seq (.seq (.seq (pin M 0 (FiniteRows.stateValue M M.start))
    (.forDown width (pin M (.var 0 + 1) (FiniteRows.symbolValue M .blank))))
    (.forDown width (rightCell M width.lift inputLength.lift bound.lift (.var 0))))
    (.forDown width (blankCell M width.lift inputLength.lift bound.lift (.var 0)))

theorem emit_pin {n m : Nat} (M : Machine) (slot : NumExpr n) (value : FiniteRows.Value M)
    (input : Word) (env : Env n) (finiteSlot : Fin m) (hslot : slot.eval env = finiteSlot.val) :
    (pin M slot value).emit input env =
      (InitialWord.pin finiteSlot value).map CSPSAT.forbiddenClause := by
  rw [pin, ConstraintEmitter.Tree.emit_program]
  change (RawConstraint.Tree.value value).encode (slot.eval env) = _
  rw [hslot]
  exact RawConstraint.encode_ofTree_val (.value value) finiteSlot

theorem emit_allow {n m : Nat} (M : Machine) (slot : NumExpr n)
    (input : Word) (env : Env n) (finiteSlot : Fin m) (hslot : slot.eval env = finiteSlot.val) :
    (allow M slot).emit input env =
      (InitialWord.allow finiteSlot (InitialWord.witnessValues M)).map CSPSAT.forbiddenClause := by
  simp [allow, ConstraintEmitter.emit_sequence, List.flatMap_map, ← List.map_eq_flatMap,
    InitialWord.allow, List.map_map, CSPSAT.forbiddenClause, ConstraintEmitter.eval_negative,
    hslot, RawConstraint.literal, CSPSAT.atomIndex]

theorem prefix_before (input : Word) (i : Nat) (hi : i < input.length) :
    ((CookLevin.verifierPrefix input).map Symbol.bit).getD i .blank = .bit true := by
  simp only [CookLevin.verifierPrefix, List.map_append, List.map_replicate, List.map_cons]
  rw [InitialWord.getD_append_left (by simpa using hi)]
  simp [List.getD, hi]

theorem prefix_separator (input : Word) :
    ((CookLevin.verifierPrefix input).map Symbol.bit).getD input.length .blank = .bit false := by
  simp only [CookLevin.verifierPrefix, List.map_append, List.map_replicate, List.map_cons]
  rw [InitialWord.getD_append_right (by simp)]
  simp

theorem prefix_after (input : Word) (i : Nat) (hi : input.length < i) :
    ((CookLevin.verifierPrefix input).map Symbol.bit).getD i .blank =
      (input[i - (input.length + 1)]?.map Symbol.bit).getD .blank := by
  simp only [CookLevin.verifierPrefix, List.map_append, List.map_replicate, List.map_cons]
  rw [InitialWord.getD_append_right (by simp <;> omega)]
  have heq : i - input.length = (i - (input.length + 1)) + 1 := by omega
  simp only [List.length_replicate, heq, List.getD, List.getElem?_cons_succ, List.getElem?_map]

theorem emit_input_pin {n : Nat} (M : Machine) (slot index : NumExpr n)
    (input : Word) (env : Env n) :
    (ClauseProgram.ifInput index (pin M slot (FiniteRows.symbolValue M .blank))
      (pin M slot (FiniteRows.symbolValue M (.bit false)))
      (pin M slot (FiniteRows.symbolValue M (.bit true)))).emit input env =
      (pin M slot (FiniteRows.symbolValue M
        ((input[index.eval env]?.map Symbol.bit).getD .blank))).emit input env := by
  cases h : input[index.eval env]? with
  | none => simp [ClauseProgram.emit, h]
  | some b => cases b <;> simp [ClauseProgram.emit, h]

theorem emit_rightCell {n W : Nat} (M : Machine) (width inputLength bound i : NumExpr n)
    (input : Word) (env : Env n) (j : Fin W)
    (hW : width.eval env = W) (hN : inputLength.eval env = input.length) (hi : i.eval env = j.val) :
    (rightCell M width inputLength bound i).emit input env =
      (InitialWord.rightCell M W (CookLevin.verifierPrefix input) (bound.eval env) j).map
        CSPSAT.forbiddenClause := by
  have hslot : (rightIndex width i).eval env = (FiniteRows.rightSlot W j).val := by
    simp [rightIndex, NumExpr.eval, hW, hi, FiniteRows.rightSlot]
  have hp (a : Symbol) := emit_pin M (rightIndex width i) (FiniteRows.symbolValue M a)
    input env (FiniteRows.rightSlot W j) hslot
  by_cases hfirst : j.val < input.length
  · have ha : j.val + 1 ≤ input.length := by omega
    have hb : j.val < 2 * input.length + 1 := by omega
    simpa only [rightCell, ClauseProgram.emit, NumExpr.eval, hN, hi, ha,
      InitialWord.rightCell, CookLevin.verifierPrefix_length, hb, ↓reduceIte, prefix_before input j.val hfirst]
      using hp (.bit true)
  · by_cases heq : j.val = input.length
    · have ha : ¬ j.val + 1 ≤ input.length := by omega
      have hb : j.val ≤ input.length := by omega
      have hc : j.val < 2 * input.length + 1 := by omega
      have hsep := prefix_separator input
      have hsep' : ((CookLevin.verifierPrefix input).map Symbol.bit).getD j.val .blank = .bit false := by
        simpa only [heq] using hsep
      simpa only [rightCell, ClauseProgram.emit, NumExpr.eval, hN, hi, ha, hb, ↓reduceIte,
        InitialWord.rightCell, CookLevin.verifierPrefix_length, hc, hsep']
        using hp (.bit false)
    · have ha : ¬ j.val + 1 ≤ input.length := by omega
      have hb : ¬ j.val ≤ input.length := by omega
      have hn : input.length < j.val := by omega
      by_cases hprefix : j.val < 2 * input.length + 1
      · have hc : j.val + 1 ≤ 2 * input.length + 1 := by omega
        simp only [rightCell, ClauseProgram.emit, NumExpr.eval, hN, hi, ha, hb, hc,
          ↓reduceIte, InitialWord.rightCell, CookLevin.verifierPrefix_length, hprefix,
          prefix_after input j.val hn]
        have hip := emit_input_pin M (rightIndex width i) (i - (inputLength + 1)) input env
        have hx : (i - (inputLength + 1)).eval env = j.val - (input.length + 1) := by
          change i.eval env - (inputLength.eval env + 1) = _
          rw [hN, hi]
        rw [hx] at hip
        exact hip.trans (hp _)
      · have hc : ¬ j.val + 1 ≤ 2 * input.length + 1 := by omega
        by_cases hwitness : j.val < 2 * input.length + 1 + bound.eval env
        · have hd : j.val + 1 ≤ 2 * input.length + 1 + bound.eval env := by omega
          simpa only [rightCell, ClauseProgram.emit, NumExpr.eval, hN, hi, ha, hb, hc, hd,
            InitialWord.rightCell, CookLevin.verifierPrefix_length, hprefix, hwitness, ↓reduceIte]
            using emit_allow M (rightIndex width i) input env (FiniteRows.rightSlot W j) hslot
        · have hd : ¬ j.val + 1 ≤ 2 * input.length + 1 + bound.eval env := by omega
          simpa only [rightCell, ClauseProgram.emit, NumExpr.eval, hN, hi, ha, hb, hc, hd,
            InitialWord.rightCell, CookLevin.verifierPrefix_length, hprefix, hwitness, ↓reduceIte]
            using hp .blank

theorem emit_guardPin {n m : Nat} (M : Machine) (slot target : NumExpr n)
    (guardValue value : FiniteRows.Value M) (input : Word) (env : Env n)
    (finiteSlot finiteTarget : Fin m)
    (hslot : slot.eval env = finiteSlot.val) (htarget : target.eval env = finiteTarget.val) :
    ((ConstraintEmitter.Tree.value value).programWith target
      [ConstraintEmitter.negative (M.states + 3) slot guardValue.val]).emit input env =
      (LocalConstraint.guard (finiteSlot, guardValue)
        (InitialWord.pin finiteTarget value)).map CSPSAT.forbiddenClause := by
  rw [ConstraintEmitter.Tree.emit_programWith]
  have hg := RawConstraint.map_guard Fin.val (finiteSlot, guardValue)
    (InitialWord.pin finiteTarget value)
  change (LocalConstraint.guard (finiteSlot, guardValue) (InitialWord.pin finiteTarget value)).map
      CSPSAT.forbiddenClause =
    ((InitialWord.pin finiteTarget value).map CSPSAT.forbiddenClause).map
      (List.cons (RawConstraint.literal (M.states + 3) finiteSlot.val guardValue.val)) at hg
  rw [hg]
  have hp := RawConstraint.encode_ofTree_val (LocalConstraint.Tree.value value) finiteTarget
  change (RawConstraint.Tree.value value).encode finiteTarget.val =
    (InitialWord.pin finiteTarget value).map CSPSAT.forbiddenClause at hp
  rw [← hp]
  simp [ConstraintEmitter.Tree.eval, htarget, hslot, RawConstraint.literal]

theorem emit_blankCell {n W : Nat} (M : Machine) (width inputLength bound i : NumExpr n)
    (input : Word) (env : Env n) (j : Fin W)
    (hW : width.eval env = W) (hN : inputLength.eval env = input.length) (hi : i.eval env = j.val)
    (fit : (CookLevin.verifierPrefix input).length + bound.eval env ≤ W) :
    (blankCell M width inputLength bound i).emit input env =
      (InitialWord.blankCell M W (CookLevin.verifierPrefix input) (bound.eval env) fit j).map
        CSPSAT.forbiddenClause := by
  by_cases hc : (CookLevin.verifierPrefix input).length ≤ j.val ∧
      j.val + 1 < (CookLevin.verifierPrefix input).length + bound.eval env
  · rw [InitialWord.blankCell, dite_eq_left hc]
    have ha : 2 * input.length + 1 ≤ j.val := by simpa using hc.1
    have hb : j.val + 2 ≤ 2 * input.length + 1 + bound.eval env := by
      have h := hc.2
      rw [CookLevin.verifierPrefix_length] at h
      omega
    have hj : j.val + 1 < W := by omega
    have hs : (rightIndex width i).eval env = (FiniteRows.rightSlot W j).val := by
      simp [rightIndex, NumExpr.eval, hW, hi, FiniteRows.rightSlot]
    have ht : (rightIndex width (i + 1)).eval env =
        (FiniteRows.rightSlot W ⟨j.val + 1, hj⟩).val := by
      simp [rightIndex, NumExpr.eval, hW, hi, FiniteRows.rightSlot]
    simpa only [blankCell, ClauseProgram.emit, NumExpr.eval, hN, hi, ha, hb, ↓reduceIte,
      ] using
      emit_guardPin M (rightIndex width i) (rightIndex width (i + 1))
        (FiniteRows.symbolValue M .blank) (FiniteRows.symbolValue M .blank)
        input env (FiniteRows.rightSlot W j) (FiniteRows.rightSlot W ⟨j.val + 1, hj⟩) hs ht
  · rw [InitialWord.blankCell, dite_eq_right hc]
    have hn : ¬ (2 * input.length + 1 ≤ j.val ∧
        j.val + 2 ≤ 2 * input.length + 1 + bound.eval env) := by
      simp only [CookLevin.verifierPrefix_length] at hc
      omega
    by_cases ha : 2 * input.length + 1 ≤ j.val
    · have hb : ¬ j.val + 2 ≤ 2 * input.length + 1 + bound.eval env := by omega
      simp [blankCell, ClauseProgram.emit, NumExpr.eval, hN, hi, ha, hb,
        ClauseProgram.skip]
    · simp [blankCell, ClauseProgram.emit, NumExpr.eval, hN, hi, ha,
        ClauseProgram.skip]

/-- The executable initial-row emitter gives precisely the verified initial
constraints, up to the harmless reversal of the clauses from counted loops. -/
theorem program_correct {n : Nat} (M : Machine) (width inputLength bound : NumExpr n)
    (input : Word) (env : Env n) (hN : inputLength.eval env = input.length)
    (fit : (CookLevin.verifierPrefix input).length + bound.eval env ≤ width.eval env) :
    Equivalent ((program M width inputLength bound).emit input env)
      ((InitialWord.problem M (width.eval env) (CookLevin.verifierPrefix input)
        (bound.eval env) fit).map CSPSAT.forbiddenClause) := by
  simp only [program, ClauseProgram.emit, InitialWord.problem, List.map_append,
    List.map_flatMap]
  apply Equivalent.append
  · apply Equivalent.append
    · apply Equivalent.append
      · rw [emit_pin M 0 (FiniteRows.stateValue M M.start) input env
          (FiniteRows.stateSlot (width.eval env)) rfl]
        exact Equivalent.refl _
      · apply equivalent_flatMap_finRange
        intro j
        have h := emit_pin M ((NumExpr.var 0 : NumExpr (n + 1)) + 1)
          (FiniteRows.symbolValue M .blank) input (extend j.val env)
          (FiniteRows.leftSlot (width.eval env) j) rfl
        rw [h]
        exact Equivalent.refl _
    · apply equivalent_flatMap_finRange
      intro j
      have h := emit_rightCell M width.lift inputLength.lift bound.lift (.var 0)
        input (extend j.val env) j
        (NumExpr.eval_lift width j.val env)
        ((NumExpr.eval_lift inputLength j.val env).trans hN) rfl
      simp only [NumExpr.eval_lift] at h
      rw [h]
      exact Equivalent.refl _
  · apply equivalent_flatMap_finRange
    intro j
    have fit' : (CookLevin.verifierPrefix input).length +
        bound.lift.eval (extend j.val env) ≤ width.eval env := by simpa using fit
    have h := emit_blankCell M width.lift inputLength.lift bound.lift (.var 0)
      input (extend j.val env) j
      (NumExpr.eval_lift width j.val env)
      ((NumExpr.eval_lift inputLength j.val env).trans hN) rfl fit'
    simp only [NumExpr.eval_lift] at h
    rw [h]
    exact Equivalent.refl _

end Complexity.InitialEmitter
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/MachineEmitter.lean` (module `CobhamLean.Vendor.Complexity.MachineEmitter`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/MachineEmitter.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Uniform, first-order arithmetic templates for the concrete machine's local
transition trees. The finite machine transition table is fixed at compile time;
only width, time and cell indices vary with the input.
-/

@[expose] public section

namespace Complexity.MachineEmitter

open StackTableauEmitter

abbrev Expr := NumExpr
abbrev CTree := ConstraintEmitter.Tree

instance {n : Nat} : Add (Expr n) := ⟨NumExpr.add⟩
instance {n : Nat} : Mul (Expr n) := ⟨NumExpr.mul⟩
instance {n : Nat} : Sub (Expr n) := ⟨NumExpr.sub⟩
instance {n k : Nat} : OfNat (Expr n) k := ⟨NumExpr.const k⟩

def rowIndex {n : Nat} (width time slot : Expr n) : Expr n :=
  time * (2 * width + 1) + slot

def leftIndex {n : Nat} (width time i : Expr n) : Expr n :=
  rowIndex width time (i + 1)

def rightIndex {n : Nat} (width time i : Expr n) : Expr n :=
  rowIndex width time (width + i + 1)

def constant {n : Nat} (M : Machine) (a : Symbol) : CTree n (M.states + 3) :=
  .value (FiniteRows.symbolValue M a)

def leftTree {n : Nat} (M : Machine) (width time i : Expr n) : CTree n (M.states + 3) :=
  .ifLe (i + 1) width (.query (leftIndex width time i) ConstraintEmitter.Tree.value) (constant M .blank)

def rightTree {n : Nat} (M : Machine) (width time i : Expr n) : CTree n (M.states + 3) :=
  .ifLe (i + 1) width (.query (rightIndex width time i) ConstraintEmitter.Tree.value) (constant M .blank)

def leftAfter {n : Nat} (M : Machine) (width time i : Expr n) (a : Symbol) :
    Move → CTree n (M.states + 3)
  | .left => leftTree M width time (i + 1)
  | .stay => leftTree M width time i
  | .right => .ifLe i 0 (constant M a) (leftTree M width time (.pred i))

def rightAfter {n : Nat} (M : Machine) (width time i : Expr n) (a : Symbol) :
    Move → CTree n (M.states + 3)
  | .left => .ifLe i 0 (leftTree M width time 0)
      (.ifLe i 1 (constant M a) (rightTree M width time (.pred i)))
  | .stay => .ifLe i 0 (constant M a) (rightTree M width time i)
  | .right => rightTree M width time (i + 1)

inductive Cell (n : Nat) where
  | state
  | left (index : Expr n)
  | right (index : Expr n)

def haltTree {n : Nat} (M : Machine) (width time : Expr n) (b : Bool) :
    Cell n → CTree n (M.states + 3)
  | .state => .value (FiniteRows.decisionValue M b)
  | .left i => leftTree M width time i
  | .right i => rightTree M width time i

def instructionTree {n : Nat} (M : Machine) (width time : Expr n) :
    Instruction (M.states + 1) → Cell n → CTree n (M.states + 3)
  | .halt b, c => haltTree M width time b c
  | .step _ _ q, .state => .value (FiniteRows.stateValue M q)
  | .step a d _, .left i => leftAfter M width time i a d
  | .step a d _, .right i => rightAfter M width time i a d

def transitionTree {n : Nat} (M : Machine) (width time : Expr n) (c : Cell n) :
    CTree n (M.states + 3) :=
  .query (rowIndex width time 0) fun v =>
    match FiniteRows.decodeControl M v with
    | .halted b => haltTree M width time b c
    | .running q => .query (rightIndex width time 0) fun scanned =>
      instructionTree M width time (M.code q (FiniteRows.decodeSymbol M scanned)) c

def Cell.Realizes {n width : Nat} (env : Env n) : Cell n → FiniteRows.Cell width → Prop
  | .state, .state => True
  | .left e, .left i => e.eval env = i.val
  | .right e, .right i => e.eval env = i.val
  | _, _ => False

def rowMap (width time : Nat) (slot : FiniteRows.Slot width) : Nat :=
  time * (2 * width + 1) + slot.val

@[simp] theorem eval_rowIndex {n : Nat} (width time slot : Expr n) (env : Env n) :
    (rowIndex width time slot).eval env =
      time.eval env * (2 * width.eval env + 1) + slot.eval env := rfl

@[simp] theorem eval_leftIndex {n : Nat} (width time i : Expr n) (env : Env n) :
    (leftIndex width time i).eval env =
      time.eval env * (2 * width.eval env + 1) + (i.eval env + 1) := rfl

@[simp] theorem eval_rightIndex {n : Nat} (width time i : Expr n) (env : Env n) :
    (rightIndex width time i).eval env =
      time.eval env * (2 * width.eval env + 1) + (width.eval env + i.eval env + 1) := rfl

theorem eval_leftTree {n : Nat} (M : Machine) (width time i : Expr n) (env : Env n) :
    (leftTree M width time i).eval env =
      RawConstraint.ofTree (rowMap (width.eval env) (time.eval env))
        (FiniteRows.sourceTree M (width.eval env) (.left (i.eval env))) := by
  by_cases hi : i.eval env < width.eval env
  · have hle : i.eval env + 1 ≤ width.eval env := by omega
    simp [leftTree, ConstraintEmitter.Tree.eval, NumExpr.eval, hle, FiniteRows.sourceTree,
      hi, RawConstraint.ofTree, rowMap, FiniteRows.leftSlot]
  · have hle : ¬ i.eval env + 1 ≤ width.eval env := by omega
    simp [leftTree, ConstraintEmitter.Tree.eval, NumExpr.eval, hle, FiniteRows.sourceTree,
      hi, RawConstraint.ofTree, constant]

theorem eval_rightTree {n : Nat} (M : Machine) (width time i : Expr n) (env : Env n) :
    (rightTree M width time i).eval env =
      RawConstraint.ofTree (rowMap (width.eval env) (time.eval env))
        (FiniteRows.sourceTree M (width.eval env) (.right (i.eval env))) := by
  by_cases hi : i.eval env < width.eval env
  · have hle : i.eval env + 1 ≤ width.eval env := by omega
    simp [rightTree, ConstraintEmitter.Tree.eval, NumExpr.eval, hle, FiniteRows.sourceTree,
      hi, RawConstraint.ofTree, rowMap, FiniteRows.rightSlot]
  · have hle : ¬ i.eval env + 1 ≤ width.eval env := by omega
    simp [rightTree, ConstraintEmitter.Tree.eval, NumExpr.eval, hle, FiniteRows.sourceTree,
      hi, RawConstraint.ofTree, constant]

theorem eval_leftAfter {n : Nat} (M : Machine) (width time i : Expr n)
    (a : Symbol) (d : Move) (env : Env n) :
    (leftAfter M width time i a d).eval env =
      RawConstraint.ofTree (rowMap (width.eval env) (time.eval env))
        (FiniteRows.sourceTree M (width.eval env) (FiniteRows.leftSource a d (i.eval env))) := by
  cases d with
  | stay => exact eval_leftTree M width time i env
  | left => simpa only [leftAfter, NumExpr.eval, FiniteRows.leftSource] using
      eval_leftTree M width time (i + 1) env
  | right =>
    cases he : i.eval env with
    | zero => simp [leftAfter, ConstraintEmitter.Tree.eval, NumExpr.eval, he,
        FiniteRows.leftSource, FiniteRows.sourceTree, constant, RawConstraint.ofTree]
    | succ j =>
      simp only [leftAfter, ConstraintEmitter.Tree.eval, NumExpr.eval, he]
      simpa [NumExpr.eval, he, FiniteRows.leftSource] using
        eval_leftTree M width time (.pred i) env

theorem eval_rightAfter {n : Nat} (M : Machine) (width time i : Expr n)
    (a : Symbol) (d : Move) (env : Env n) :
    (rightAfter M width time i a d).eval env =
      RawConstraint.ofTree (rowMap (width.eval env) (time.eval env))
        (FiniteRows.sourceTree M (width.eval env) (FiniteRows.rightSource a d (i.eval env))) := by
  cases d with
  | right => simpa only [rightAfter, NumExpr.eval, FiniteRows.rightSource] using
      eval_rightTree M width time (i + 1) env
  | stay =>
    cases he : i.eval env with
    | zero => simp [rightAfter, ConstraintEmitter.Tree.eval, NumExpr.eval, he,
        FiniteRows.rightSource, FiniteRows.sourceTree, constant, RawConstraint.ofTree]
    | succ j =>
      simp only [rightAfter, ConstraintEmitter.Tree.eval, NumExpr.eval, he]
      simpa [he, FiniteRows.rightSource] using eval_rightTree M width time i env
  | left =>
    cases he : i.eval env with
    | zero =>
      simp only [rightAfter, ConstraintEmitter.Tree.eval, NumExpr.eval, he,
        Nat.le_refl, ↓reduceIte, FiniteRows.rightSource]
      exact eval_leftTree M width time 0 env
    | succ j =>
      cases j with
      | zero => simp [rightAfter, ConstraintEmitter.Tree.eval, NumExpr.eval, he,
          FiniteRows.rightSource, FiniteRows.sourceTree, constant, RawConstraint.ofTree]
      | succ j =>
        have hn : ¬ j + 1 + 1 ≤ 1 := by omega
        simp only [rightAfter, ConstraintEmitter.Tree.eval, NumExpr.eval, he,
          hn, ↓reduceIte]
        simpa [NumExpr.eval, he, FiniteRows.rightSource] using
          eval_rightTree M width time (.pred i) env

theorem eval_haltTree {n : Nat} (M : Machine) (width time : Expr n) (env : Env n)
    (b : Bool) (cell : Cell n) (actual : FiniteRows.Cell (width.eval env))
    (h : cell.Realizes env actual) :
    (haltTree M width time b cell).eval env =
      RawConstraint.ofTree (rowMap (width.eval env) (time.eval env))
        (FiniteRows.haltTree M (width.eval env) b actual) := by
  cases cell <;> cases actual <;> simp only [Cell.Realizes] at h
  all_goals try contradiction
  · rfl
  · rename_i e i
    simpa only [haltTree, FiniteRows.haltTree, h] using eval_leftTree M width time e env
  · rename_i e i
    simpa only [haltTree, FiniteRows.haltTree, h] using eval_rightTree M width time e env

theorem eval_instructionTree {n : Nat} (M : Machine) (width time : Expr n)
    (env : Env n) (instruction : Instruction (M.states + 1))
    (cell : Cell n) (actual : FiniteRows.Cell (width.eval env))
    (h : cell.Realizes env actual) :
    (instructionTree M width time instruction cell).eval env =
      RawConstraint.ofTree (rowMap (width.eval env) (time.eval env))
        (FiniteRows.instructionTree M (width.eval env) instruction actual) := by
  cases instruction with
  | halt b => exact eval_haltTree M width time env b cell actual h
  | step a d q =>
    cases cell <;> cases actual <;> simp only [Cell.Realizes] at h
    all_goals try contradiction
    · rfl
    · rename_i e i
      simpa only [instructionTree, FiniteRows.instructionTree, h] using
        eval_leftAfter M width time e a d env
    · rename_i e i
      simpa only [instructionTree, FiniteRows.instructionTree, h] using
        eval_rightAfter M width time e a d env

theorem eval_transitionTree {n : Nat} (M : Machine) (width time : Expr n)
    (env : Env n) (hw : 0 < width.eval env)
    (cell : Cell n) (actual : FiniteRows.Cell (width.eval env))
    (h : cell.Realizes env actual) :
    (transitionTree M width time cell).eval env =
      RawConstraint.ofTree (rowMap (width.eval env) (time.eval env))
        (FiniteRows.transitionTreeCell M (width.eval env) hw actual) := by
  simp only [transitionTree, ConstraintEmitter.Tree.eval, FiniteRows.transitionTreeCell,
    RawConstraint.ofTree]
  congr 1
  funext v
  cases FiniteRows.decodeControl M v with
  | halted b => exact eval_haltTree M width time env b cell actual h
  | running q =>
    simp only [ConstraintEmitter.Tree.eval, RawConstraint.ofTree]
    congr 1
    funext scanned
    exact eval_instructionTree M width time env _ cell actual h

def Cell.index {n : Nat} (width : Expr n) : Cell n → Expr n
  | .state => 0
  | .left i => i + 1
  | .right i => width + i + 1

theorem Cell.eval_index {n W : Nat} (width : Expr n) (env : Env n)
    (hwidth : width.eval env = W) (cell : Cell n) (actual : FiniteRows.Cell W)
    (h : cell.Realizes env actual) :
    (cell.index width).eval env = actual.slot.val := by
  cases cell <;> cases actual <;> simp only [Cell.Realizes] at h
  all_goals try contradiction
  · rfl
  · simp [Cell.index, NumExpr.eval, FiniteRows.Cell.slot, FiniteRows.leftSlot, h]
  · simp [Cell.index, NumExpr.eval, FiniteRows.Cell.slot, FiniteRows.rightSlot, h, hwidth]

def transitionProgram {n : Nat} (M : Machine) (width time : Expr n) (cell : Cell n) :
    ClauseProgram n :=
  (transitionTree M width time cell).program
    (rowIndex width (time + 1) (cell.index width))

theorem emit_transitionProgram_raw {n : Nat} (M : Machine) (width time : Expr n)
    (input : SAT.Word) (env : Env n) (hw : 0 < width.eval env)
    (cell : Cell n) (actual : FiniteRows.Cell (width.eval env))
    (h : cell.Realizes env actual) :
    (transitionProgram M width time cell).emit input env =
      (RawConstraint.ofTree (rowMap (width.eval env) (time.eval env))
        (FiniteRows.transitionTreeCell M (width.eval env) hw actual)).encode
          ((time.eval env + 1) * (2 * width.eval env + 1) + actual.slot.val) := by
  rw [transitionProgram, ConstraintEmitter.Tree.emit_program,
    eval_transitionTree M width time env hw cell actual h, eval_rowIndex,
    Cell.eval_index width env rfl cell actual h]
  rfl

/-- Exact CNF emitted for one cell of one unrolled machine transition. -/
theorem emit_transitionProgram {n T W : Nat} (M : Machine) (width time : Expr n)
    (input : SAT.Word) (env : Env n) (hw : 0 < W) (hwidth : width.eval env = W)
    (t : Fin T) (htime : time.eval env = t.val)
    (cell : Cell n) (actual : FiniteRows.Cell W) (h : cell.Realizes env actual) :
    (transitionProgram M width time cell).emit input env =
      (((FiniteRows.transitionTreeCell M W hw actual).mapVars
          (Tableau.cell t.castSucc)).encode (Tableau.cell t.succ actual.slot)).map
        CSPSAT.forbiddenClause := by
  subst W
  rw [emit_transitionProgram_raw M width time input env hw cell actual h, htime]
  change (RawConstraint.ofTree
      (fun slot => (Tableau.cell t.castSucc slot).val)
      (FiniteRows.transitionTreeCell M (width.eval env) hw actual)).encode
        (Tableau.cell t.succ actual.slot).val = _
  rw [← RawConstraint.ofTree_mapVars]
  exact RawConstraint.encode_ofTree_val _ _

end Complexity.MachineEmitter
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/EmitterTableauTools.lean` (module `CobhamLean.Vendor.Complexity.EmitterTableauTools`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/EmitterTableauTools.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Clause-order and reindexing lemmas for streaming computation-tableau generators.
-/

@[expose] public section

namespace Complexity.StackTableauEmitter

open FiniteRows

theorem equivalent_flatMap {α : Type} (xs : List α) (f g : α → SAT.CNF)
    (h : ∀ x ∈ xs, Equivalent (f x) (g x)) :
    Equivalent (xs.flatMap f) (xs.flatMap g) := by
  intro a
  simp only [CSPSAT.evalCNF_flatMap_iff]
  constructor
  · intro hf x hx
    exact (h x hx a).mp (hf x hx)
  · intro hg x hx
    exact (h x hx a).mpr (hg x hx)

theorem equivalent_cell_partition (width : Nat) (f : Slot width → SAT.CNF) :
    Equivalent (f (stateSlot width) ++
      (List.finRange width).flatMap (fun i => f (leftSlot width i)) ++
      (List.finRange width).flatMap (fun i => f (rightSlot width i)))
      ((List.finRange (2 * width + 1)).flatMap f) := by
  apply equivalent_of_membership
  intro clause
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ((h | ⟨i, hi⟩) | ⟨i, hi⟩)
    · exact ⟨stateSlot width, h⟩
    · exact ⟨leftSlot width i, hi⟩
    · exact ⟨rightSlot width i, hi⟩
  · rintro ⟨slot, h⟩
    rcases slot_cases slot with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨i, h⟩)
    · exact Or.inr ⟨i, h⟩

theorem forbiddenClause_mapTuple {m n d : Nat} (f : Fin m → Fin n)
    (tuple : CSPSAT.ForbiddenTuple m d) :
    CSPSAT.forbiddenClause (Tableau.mapTuple f tuple) =
      RawConstraint.clause (fun i => (f i).val) tuple := by
  simp [CSPSAT.forbiddenClause, Tableau.mapTuple, RawConstraint.clause,
    RawConstraint.literal, CSPSAT.atomIndex, List.map_map]

theorem forbiddenClauses_mapInstance {m n d : Nat} (f : Fin m → Fin n)
    (I : CSPSAT.Instance m d) :
    (Tableau.mapInstance f I).map CSPSAT.forbiddenClause =
      I.map (RawConstraint.clause (fun i => (f i).val)) := by
  simp [Tableau.mapInstance, List.map_map, forbiddenClause_mapTuple]

theorem forbiddenClauses_mapInstance_zero {w d : Nat} (T : Nat)
    (I : CSPSAT.Instance (w + 1) d) :
    (Tableau.mapInstance (Tableau.cell (T := T) (0 : Fin (T + 1))) I).map
      CSPSAT.forbiddenClause = I.map CSPSAT.forbiddenClause := by
  rw [forbiddenClauses_mapInstance]
  simp only [Tableau.cell, Fin.val_zero, Nat.zero_mul, Nat.zero_add]
  rfl

theorem mapInstance_pin {m n d : Nat} (f : Fin m → Fin n)
    (slot : Fin m) (value : Fin (d + 1)) :
    Tableau.mapInstance f (InitialWord.pin slot value) = InitialWord.pin (f slot) value := by
  simp [Tableau.mapInstance, Tableau.mapTuple, InitialWord.pin,
    LocalConstraint.Tree.encode, List.map_map]

end Complexity.StackTableauEmitter
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/TransitionEmitter.lean` (module `CobhamLean.Vendor.Complexity.TransitionEmitter`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/TransitionEmitter.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
First-order programs emitting every local transition constraint of a bounded
computation tableau. Descending loops only change clause order.
-/

@[expose] public section

namespace Complexity.TransitionEmitter

open StackTableauEmitter

def rowProgram {n : Nat} (M : Machine) (width time : NumExpr n) : ClauseProgram n :=
  .seq (MachineEmitter.transitionProgram M width time .state)
    (.seq
      (.forDown width
        (MachineEmitter.transitionProgram M width.lift time.lift (.left (.var 0))))
      (.forDown width
        (MachineEmitter.transitionProgram M width.lift time.lift (.right (.var 0)))))

def program {n : Nat} (M : Machine) (width steps : NumExpr n) : ClauseProgram n :=
  .forDown steps (rowProgram M width.lift (.var 0))

theorem emit_rowProgram {n W T : Nat} (M : Machine) (width time : NumExpr n)
    (input : SAT.Word) (env : Env n) (hw : 0 < W) (hwidth : width.eval env = W)
    (t : Fin T) (htime : time.eval env = t.val) :
    Equivalent ((rowProgram M width time).emit input env)
      ((Tableau.transitionRow (FiniteRows.transitionTree M W hw) T t).map
        CSPSAT.forbiddenClause) := by
  let f : FiniteRows.Slot W → SAT.CNF := fun slot =>
    (((FiniteRows.transitionTree M W hw slot).mapVars (Tableau.cell t.castSucc)).encode
      (Tableau.cell t.succ slot)).map CSPSAT.forbiddenClause
  have hcell {m : Nat} (width time : NumExpr m) (env : Env m)
      (hwidth : width.eval env = W) (htime : time.eval env = t.val)
      (cell : MachineEmitter.Cell m) (actual : FiniteRows.Cell W)
      (h : cell.Realizes env actual) :
      (MachineEmitter.transitionProgram M width time cell).emit input env =
        f actual.slot := by
    simpa only [f, FiniteRows.transitionTree, FiniteRows.coordinate_slot] using
      MachineEmitter.emit_transitionProgram M width time input env hw hwidth t htime
        cell actual h
  have hstate : Equivalent
      ((MachineEmitter.transitionProgram M width time .state).emit input env)
      (f (FiniteRows.stateSlot W)) := by
    rw [hcell width time env hwidth htime .state .state trivial]
    exact Equivalent.refl _
  have hleft : Equivalent
      ((ClauseProgram.forDown width
        (MachineEmitter.transitionProgram M width.lift time.lift (.left (.var 0)))).emit
          input env)
      ((List.finRange W).flatMap (fun i => f (FiniteRows.leftSlot W i))) := by
    rw [ClauseProgram.emit_forDown, hwidth]
    apply equivalent_flatMap_finRange
    intro i
    rw [hcell width.lift time.lift (extend i.val env)
      ((NumExpr.eval_lift width i.val env).trans hwidth)
      ((NumExpr.eval_lift time i.val env).trans htime) (.left (.var 0)) (.left i) rfl]
    exact Equivalent.refl _
  have hright : Equivalent
      ((ClauseProgram.forDown width
        (MachineEmitter.transitionProgram M width.lift time.lift (.right (.var 0)))).emit
          input env)
      ((List.finRange W).flatMap (fun i => f (FiniteRows.rightSlot W i))) := by
    rw [ClauseProgram.emit_forDown, hwidth]
    apply equivalent_flatMap_finRange
    intro i
    rw [hcell width.lift time.lift (extend i.val env)
      ((NumExpr.eval_lift width i.val env).trans hwidth)
      ((NumExpr.eval_lift time i.val env).trans htime) (.right (.var 0)) (.right i) rfl]
    exact Equivalent.refl _
  have hrows := hstate.append (hleft.append hright)
  have hpartition := equivalent_cell_partition W f
  simp only [rowProgram, ClauseProgram.emit_seq]
  apply hrows.trans
  simpa only [Tableau.transitionRow, List.map_flatMap, List.append_assoc, f] using hpartition

theorem emit_program {n W T : Nat} (M : Machine) (width steps : NumExpr n)
    (input : SAT.Word) (env : Env n) (hw : 0 < W)
    (hwidth : width.eval env = W) (hsteps : steps.eval env = T) :
    Equivalent ((program M width steps).emit input env)
      ((Tableau.transitions (FiniteRows.transitionTree M W hw) T).map
        CSPSAT.forbiddenClause) := by
  simp only [program, ClauseProgram.emit_forDown, hsteps, Tableau.transitions,
    List.map_flatMap]
  apply equivalent_flatMap_finRange
  intro t
  exact emit_rowProgram M width.lift (.var 0) input (extend t.val env) hw
    ((NumExpr.eval_lift width t.val env).trans hwidth) t rfl

end Complexity.TransitionEmitter
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/FinalEmitter.lean` (module `CobhamLean.Vendor.Complexity.FinalEmitter`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/FinalEmitter.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
First-order emission of the final accepting-control constraint.
-/

@[expose] public section

namespace Complexity.FinalEmitter

open StackTableauEmitter

def program {n : Nat} (M : Machine) (width steps : NumExpr n) : ClauseProgram n :=
  (ConstraintEmitter.Tree.value (FiniteRows.decisionValue M true)).program
    (MachineEmitter.rowIndex width steps (.const 0))

theorem program_correct {n : Nat} (M : Machine) (width steps : NumExpr n)
    (input : Word) (env : Env n) :
    (program M width steps).emit input env =
      (Tableau.mapInstance (Tableau.cell (Fin.last (steps.eval env)))
        (CookLevin.accepting M (width.eval env))).map CSPSAT.forbiddenClause := by
  rw [program, ConstraintEmitter.Tree.emit_program, CookLevin.accepting, mapInstance_pin]
  simp only [ConstraintEmitter.Tree.eval, MachineEmitter.eval_rowIndex, NumExpr.eval]
  exact RawConstraint.encode_ofTree_val
    (LocalConstraint.Tree.value (FiniteRows.decisionValue M true))
    (Tableau.cell (Fin.last (steps.eval env)) (FiniteRows.stateSlot (width.eval env)))

end Complexity.FinalEmitter
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/CookLevinEmitter.lean` (module `CobhamLean.Vendor.Complexity.CookLevinEmitter`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/CookLevinEmitter.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
A fixed first-order clause program for every polynomially clocked verifier.
This assembles one-hot, initial, local-transition and accepting constraints.
The immutable syntax is suitable for the verified finite-stack compiler.
-/

@[expose] public section

namespace Complexity.CookLevinEmitter

open StackTableauEmitter

def program {n : Nat} (M : Machine) (width inputLength bound steps : NumExpr n) :
    ClauseProgram n :=
  .seq (OneHotEmitter.program (M.states + 3) ((steps + 1) * (2 * width + 1)))
    (.seq (InitialEmitter.program M width inputLength bound)
      (.seq (TransitionEmitter.program M width steps) (FinalEmitter.program M width steps)))


theorem program_correct {n : Nat} (M : Machine)
    (width inputLength bound steps : NumExpr n) (input : Word) (env : Env n)
    (hN : inputLength.eval env = input.length) (hw : 0 < width.eval env)
    (fit : (CookLevin.verifierPrefix input).length + bound.eval env ≤ width.eval env) :
    Equivalent ((program M width inputLength bound steps).emit input env)
      (CookLevin.formula M (width.eval env) (steps.eval env) hw
        (CookLevin.verifierPrefix input) (bound.eval env) fit) := by
  have ho := OneHotEmitter.program_correct (M.states + 3)
    ((steps + 1) * (2 * width + 1)) input env
  have hi := InitialEmitter.program_correct M width inputLength bound input env hN fit
  have ht := TransitionEmitter.emit_program M width steps input env hw rfl rfl
  have hf : Equivalent ((FinalEmitter.program M width steps).emit input env)
      ((Tableau.mapInstance (Tableau.cell (Fin.last (steps.eval env)))
        (CookLevin.accepting M (width.eval env))).map CSPSAT.forbiddenClause) := by
    rw [FinalEmitter.program_correct]
    exact Equivalent.refl _
  simpa only [program, ClauseProgram.emit_seq, NumExpr.eval, CookLevin.formula,
    CSPSAT.encode, Tableau.problem, List.map_append, forbiddenClauses_mapInstance_zero,
    CookLevin.transitionSystem] using ho.append (hi.append (ht.append hf))

def powerExpr {n : Nat} (base : NumExpr n) : Nat → NumExpr n
  | 0 => .const 1
  | k + 1 => .mul (powerExpr base k) base

@[simp] theorem eval_powerExpr {n : Nat} (base : NumExpr n) (k : Nat) (env : Env n) :
    (powerExpr base k).eval env = base.eval env ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powerExpr, NumExpr.eval, Nat.pow_succ, ih]

def boundExpr (coefficient exponent : Nat) : NumExpr 1 :=
  .mul (.const coefficient) (powerExpr (.add (.var 0) (.const 1)) exponent)

@[simp] theorem eval_boundExpr (coefficient exponent : Nat) (env : Env 1) :
    (boundExpr coefficient exponent).eval env = powerBound coefficient exponent (env 0) := by
  simp [boundExpr, NumExpr.eval, powerBound_eq]

def widthExpr (wc wk rc rk : Nat) : NumExpr 1 :=
  (2 * .var 0 + 1) + boundExpr wc wk + 2 * boundExpr rc rk + 1

def verifierProgram (M : Machine) (wc wk rc rk : Nat) : ClauseProgram 1 :=
  program M (widthExpr wc wk rc rk) (.var 0) (boundExpr wc wk) (boundExpr rc rk)

def inputEnv (input : Word) : Env 1 := fun _ => input.length

def verifierWord (M : Machine) (wc wk rc rk : Nat) (input : Word) : Word :=
  SAT.encode ((verifierProgram M wc wk rc rk).emit input (inputEnv input))

@[simp] theorem eval_widthExpr (wc wk rc rk : Nat) (input : Word) :
    (widthExpr wc wk rc rk).eval (inputEnv input) =
      CookLevin.windowWidth (powerBound rc rk input.length)
        (CookLevin.verifierPrefix input) (powerBound wc wk input.length) := by
  simp [widthExpr, NumExpr.eval, inputEnv, CookLevin.windowWidth]


theorem verifierProgram_correct (M : Machine) (wc wk rc rk : Nat) (input : Word) :
    Equivalent ((verifierProgram M wc wk rc rk).emit input (inputEnv input))
      (CookLevin.compile M (powerBound rc rk input.length) (CookLevin.verifierPrefix input)
        (powerBound wc wk input.length)) := by
  have hw : 0 < (widthExpr wc wk rc rk).eval (inputEnv input) := by
    rw [eval_widthExpr]
    unfold CookLevin.windowWidth
    omega
  have hfit : (CookLevin.verifierPrefix input).length +
      (boundExpr wc wk).eval (inputEnv input) ≤ (widthExpr wc wk rc rk).eval (inputEnv input) := by
    simp only [eval_widthExpr, eval_boundExpr, inputEnv, CookLevin.windowWidth]
    omega
  have h := program_correct M (widthExpr wc wk rc rk) (.var 0) (boundExpr wc wk)
    (boundExpr rc rk) input (inputEnv input) rfl hw hfit
  simpa only [verifierProgram, eval_widthExpr, eval_boundExpr, inputEnv, CookLevin.compile] using h

/-- The emitted instance is correct for the original bounded machine verifier.
The emitter syntax is fixed by the machine and polynomial constants. -/
theorem verifierWord_correct (M : Machine) (wc wk rc rk : Nat) (input : Word) :
    SAT.SAT (verifierWord M wc wk rc rk input) ↔
      ∃ witness : Word, witness.length ≤ powerBound wc wk input.length ∧
        ∃ tape, runInput M (powerBound rc rk input.length)
          (pairWords input witness) = some (true, tape) := by
  rw [verifierWord, SAT.SAT_encode_iff,
    (verifierProgram_correct M wc wk rc rk input).satisfiable_iff,
    CookLevin.compile_correct]
  simp only [CookLevin.verifierPrefix_append]

/-- A concrete first-order emitter exists for each machine-defined NP language.
Polynomial machine execution of this syntax is supplied by the compiler. -/
theorem inNP_emitter {L : Language} (hL : InNP L) :
    ∃ program : ClauseProgram 1, ∀ input,
      L input ↔ SAT.SAT (SAT.encode (program.emit input (inputEnv input))) := by
  obtain ⟨M, wc, wk, tc, tk, hclock⟩ := inNP_clocked hL
  refine ⟨verifierProgram M wc wk (tc * (wc + 4) ^ tk) ((wk + 1) * tk), ?_⟩
  intro input
  exact (hclock input).trans (verifierWord_correct M wc wk _ _ input).symm

end Complexity.CookLevinEmitter
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackTableauArithmetic.lean` (module `CobhamLean.Vendor.Complexity.StackTableauArithmetic`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackTableauArithmetic.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Finite stack programs for the arithmetic and serialization operations needed by
the tableau generator. Costs count actual pop, push, jump, and halt instructions.
Counters contain unary strings of true bits. No arithmetic operation is treated
as a unit-cost instruction.
-/

@[expose] public section

namespace Complexity.StackTableauArithmetic

open StackMachine (Registers set)
open StackProgram StackWords

abbrev AddLabel := Sum (Fin 4) (Fin 6)

/-- Preserve the source while prepending one true bit per source bit. -/
def addLength {k : Nat} (src dst scratch : Fin (k + 1)) : Program k AddLabel :=
  seq (transfer src scratch) (scatter scratch src dst true true)

def addEncoding : Encoding AddLabel := (Encoding.fin 3).sum (Encoding.fin 5)

theorem exec_addLength {k : Nat} (src dst scratch : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ scratch) (hdt : dst ≠ scratch)
    (r : Registers k) (hempty : r scratch = []) :
    Exec (addLength src dst scratch) (.inl 0) r (5 * (r src).length + 4)
      (true, set r dst (List.replicate (r src).length true ++ r dst)) := by
  let r₁ := set (set r src []) scratch ((r src).reverse ++ r scratch)
  let r₂ := set (set (set r₁ scratch []) src ((r₁ scratch).reverse ++ r₁ src)) dst
    ((r₁ scratch).reverse.map (mapBit true true) ++ r₁ dst)
  have ht : Exec (transfer src scratch) 0 r (2 * (r src).length + 2) (true, r₁) :=
    exec_transfer src scratch hst r
  have hs : Exec (scatter scratch src dst true true) 0 r₁
      (3 * (r₁ scratch).length + 2) (true, r₂) :=
    exec_scatter scratch src dst (Ne.symm hst) (Ne.symm hdt) hsd true true r₁
  have he := exec_seq (transfer src scratch) (scatter scratch src dst true true) ht hs
  have hout : r₂ = set r dst (List.replicate (r src).length true ++ r dst) := by
    funext a
    by_cases hd : a = dst
    · subst a
      simp [r₂, r₁, Ne.symm hsd, hst, hdt, hempty, map_ones]
    · by_cases hsrc : a = src
      · subst a
        simp [r₂, r₁, hd, hst, hempty]
      · by_cases hsc : a = scratch
        · subst a
          simp [r₂, hd, hsrc, hempty]
        · simp [r₂, r₁, StackMachine.set, hd, hsrc, hsc]
  have htime : 2 * (r src).length + 2 + (3 * (r₁ scratch).length + 2) =
      5 * (r src).length + 4 := by
    simp [r₁, hempty]
    omega
  rw [hout, htime] at he
  exact he

theorem exec_add {k : Nat} (src dst scratch : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ scratch) (hdt : dst ≠ scratch)
    (r : Registers k) (hempty : r scratch = []) (n m : Nat)
    (hsrc : r src = List.replicate n true) (hdst : r dst = List.replicate m true) :
    Exec (addLength src dst scratch) (.inl 0) r (5 * n + 4)
      (true, set r dst (List.replicate (n + m) true)) := by
  simpa [hsrc, hdst] using
    exec_addLength src dst scratch hsd hst hdt r hempty

abbrev RepeatAddLabel := Sum Bool AddLabel

def repeatAdd {k : Nat} (src dst counter scratch : Fin (k + 1)) :
    Program k RepeatAddLabel := whileCounter counter (addLength src dst scratch)

def repeatAddEncoding : Encoding RepeatAddLabel := Encoding.bool.sum addEncoding

/-- Destructively consume the repetition counter, preserving the multiplicand
and scratch, and add their product to the destination. -/
theorem exec_repeatAdd {k : Nat} (src dst counter scratch : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ scratch) (hdt : dst ≠ scratch)
    (hcs : counter ≠ src) (hcd : counter ≠ dst) (hct : counter ≠ scratch)
    (m : Nat) (r : Registers k) (hcounter : r counter = List.replicate m true)
    (hempty : r scratch = []) :
    Exec (repeatAdd src dst counter scratch) (.inl false) r
      (m * (5 * (r src).length + 5) + 2)
      (true, set (set r counter []) dst
        (List.replicate (m * (r src).length) true ++ r dst)) := by
  induction m generalizing r with
  | zero =>
      have hout : set (set r counter []) dst (List.replicate (0 * (r src).length) true ++ r dst) = r := by
        have hc : set r counter [] = r := by
          have hz : r counter = [] := by simpa using hcounter
          rw [← hz]
          exact set_unchanged r counter
        simp [hc]
      rw [hout]
      simpa [repeatAdd] using
        exec_whileCounter_done counter (addLength src dst scratch) r (by simpa using hcounter)
  | succ m ih =>
      let r₁ := set r counter (List.replicate m true)
      let r₂ := set r₁ dst (List.replicate (r₁ src).length true ++ r₁ dst)
      have hr₁ : r₁ scratch = [] := by simp [r₁, Ne.symm hct, hempty]
      have hb := exec_addLength src dst scratch hsd hst hdt r₁ hr₁
      have hc₂ : r₂ counter = List.replicate m true := by simp [r₂, r₁, hcd]
      have hs₂ : r₂ scratch = [] := by simp [r₂, r₁, Ne.symm hdt, Ne.symm hct, hempty]
      have hrest := ih r₂ hc₂ hs₂
      have hcons : r counter = true :: List.replicate m true := by
        simpa only [List.replicate_succ] using hcounter
      have he := exec_whileCounter_next counter (addLength src dst scratch) hcons hb hrest
      have hout : set (set r₂ counter []) dst
          (List.replicate (m * (r₂ src).length) true ++ r₂ dst) =
          set (set r counter []) dst
            (List.replicate ((m + 1) * (r src).length) true ++ r dst) := by
        funext a
        by_cases hd : a = dst
        · subst a
          simp [r₂, r₁, hsd, Ne.symm hcs, Ne.symm hcd, Nat.add_mul,
            ← List.append_assoc]
        · by_cases hc : a = counter
          · subst a
            simp [hd]
          · simp [r₂, r₁, StackMachine.set, hd, hc]
      have htime : 5 * (r₁ src).length + 4 + (m * (5 * (r₂ src).length + 5) + 2) + 1 =
          (m + 1) * (5 * (r src).length + 5) + 2 := by
        simp [r₂, r₁, hsd, Ne.symm hcs, Nat.add_mul]
        omega
      rw [hout, htime] at he
      exact he

abbrev MultiplyLabel := Sum Bool (Sum (Sum Bool (Sum (Fin 4) (Fin 6))) RepeatAddLabel)

/-- Copy the multiplier into a loop counter, then perform counted unary adds. -/
def multiply {k : Nat} (src factor dst counter scratch : Fin (k + 1)) :
    Program k MultiplyLabel :=
  seq (clear dst) (seq (copy factor counter scratch) (repeatAdd src dst counter scratch))

def multiplyEncoding : Encoding MultiplyLabel :=
  Encoding.bool.sum (copyMapEncoding.sum repeatAddEncoding)

theorem exec_multiply {k : Nat} (src factor dst counter scratch : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ scratch) (hdt : dst ≠ scratch)
    (hcs : counter ≠ src) (hcd : counter ≠ dst) (hct : counter ≠ scratch)
    (hfc : factor ≠ counter) (hft : factor ≠ scratch) (hfd : factor ≠ dst)
    (r : Registers k) (hempty : r scratch = []) (m : Nat)
    (hfactor : r factor = List.replicate m true) :
    Exec (multiply src factor dst counter scratch) (.inl false) r
      ((r dst).length + (r counter).length + 5 * m +
        m * (5 * (r src).length + 5) + 10)
      (true, set (set r counter []) dst (List.replicate (m * (r src).length) true)) := by
  let r₀ := set r dst []
  let r₁ := set r₀ counter (r₀ factor)
  have hclear := exec_clear dst r
  have hs₀ : r₀ scratch = [] := by simp [r₀, Ne.symm hdt, hempty]
  have hcopy := exec_copy factor counter scratch hfc hft hct r₀ hs₀
  have hc₁ : r₁ counter = List.replicate m true := by simp [r₁, r₀, hfd, hfactor]
  have hs₁ : r₁ scratch = [] := by simp [r₁, r₀, Ne.symm hct, Ne.symm hdt, hempty]
  have hloop := exec_repeatAdd src dst counter scratch hsd hst hdt hcs hcd hct m r₁ hc₁ hs₁
  have he := exec_seq (clear dst)
    (seq (copy factor counter scratch) (repeatAdd src dst counter scratch)) hclear
    (exec_seq (copy factor counter scratch) (repeatAdd src dst counter scratch) hcopy hloop)
  have hout : set (set r₁ counter []) dst
      (List.replicate (m * (r₁ src).length) true ++ r₁ dst) =
      set (set r counter []) dst (List.replicate (m * (r src).length) true) := by
    funext a
    by_cases hd : a = dst
    · subst a
      simp [r₁, r₀, hsd, Ne.symm hcs, Ne.symm hcd]
    · by_cases hc : a = counter
      · subst a
        simp [hd]
      · simp [r₁, r₀, StackMachine.set, hd, hc]
  have htime : (r dst).length + 2 +
      ((r₀ counter).length + 5 * (r₀ factor).length + 6 +
        (m * (5 * (r₁ src).length + 5) + 2)) =
      (r dst).length + (r counter).length + 5 * m +
        m * (5 * (r src).length + 5) + 10 := by
    simp [r₁, r₀, hcd, hfd, hsd, Ne.symm hcs, hfactor]
    omega
  rw [hout, htime] at he
  exact he

/-- A coarse quadratic bound derived from the counted instruction execution. -/
theorem multiply_cost_le (sourceLength multiplier destinationLength counterLength bound : Nat)
    (hs : sourceLength ≤ bound) (hm : multiplier ≤ bound)
    (hd : destinationLength ≤ bound) (hc : counterLength ≤ bound) :
    destinationLength + counterLength + 5 * multiplier +
      multiplier * (5 * sourceLength + 5) + 10 ≤
      5 * bound * bound + 12 * bound + 10 := by
  have hmul := Nat.mul_le_mul hm (show 5 * sourceLength + 5 ≤ 5 * bound + 5 by omega)
  have heq : bound * (5 * bound + 5) = 5 * bound * bound + 5 * bound := by
    simp [Nat.mul_add, Nat.mul_comm]
  rw [heq] at hmul
  omega

theorem writeNat_eq_replicate (n : Nat) :
    SAT.writeNat n = List.replicate n true ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [SAT.writeNat, List.replicate_succ, ih]

abbrev PrependNatLabel := Sum Bool AddLabel

/-- Put a forward unary numeral in front of the current output. -/
def prependNat {k : Nat} (number output scratch : Fin (k + 1)) : Program k PrependNatLabel :=
  seq (push output false) (addLength number output scratch)

def prependNatEncoding : Encoding PrependNatLabel := Encoding.bool.sum addEncoding

theorem exec_prependNat {k : Nat} (number output scratch : Fin (k + 1))
    (hno : number ≠ output) (hns : number ≠ scratch) (hos : output ≠ scratch)
    (r : Registers k) (hempty : r scratch = []) :
    Exec (prependNat number output scratch) (.inl false) r (5 * (r number).length + 6)
      (true, set r output (SAT.writeNat (r number).length ++ r output)) := by
  let r₁ := set r output (false :: r output)
  have hs₁ : r₁ scratch = [] := by simp [r₁, Ne.symm hos, hempty]
  have he := exec_seq (push output false) (addLength number output scratch)
    (exec_push output false r) (exec_addLength number output scratch hno hns hos r₁ hs₁)
  have htime : 2 + (5 * (r₁ number).length + 4) = 5 * (r number).length + 6 := by
    simp [r₁, hno]
    omega
  rw [htime] at he
  simpa [prependNat, r₁, hno, set_overwrite, writeNat_eq_replicate, List.append_assoc] using he

abbrev PrependLiteralLabel := Sum PrependNatLabel Bool

/-- Serialize a literal using its fixed sign and the length of a unary counter. -/
def prependLiteral {k : Nat} (number output scratch : Fin (k + 1)) (sign : Bool) :
    Program k PrependLiteralLabel :=
  seq (prependNat number output scratch) (push output sign)

def prependLiteralEncoding : Encoding PrependLiteralLabel := prependNatEncoding.sum Encoding.bool

theorem exec_prependLiteral {k : Nat} (number output scratch : Fin (k + 1))
    (hno : number ≠ output) (hns : number ≠ scratch) (hos : output ≠ scratch)
    (sign : Bool) (r : Registers k) (hempty : r scratch = []) :
    Exec (prependLiteral number output scratch sign) (.inl (.inl false)) r
      (5 * (r number).length + 8)
      (true, set r output (SAT.encodeLiteral ⟨(r number).length, sign⟩ ++ r output)) := by
  have he := exec_seq (prependNat number output scratch) (push output sign)
    (exec_prependNat number output scratch hno hns hos r hempty)
    (exec_push output sign (set r output (SAT.writeNat (r number).length ++ r output)))
  simpa [prependLiteral, SAT.encodeLiteral, set_overwrite, Nat.add_assoc] using he

end Complexity.StackTableauArithmetic
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackTableauProgram.lean` (module `CobhamLean.Vendor.Complexity.StackTableauProgram`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackTableauProgram.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
A finite syntax for tableau-generator programs. Each command compiles to a
finite graph of elementary Boolean-stack instructions. The inductive execution
judgments expose full register contents and count the real primitive costs.
Arithmetic rules require distinct work registers and an empty scratch register;
those are proof obligations of clients, not assumed global invariants.
-/

@[expose] public section

namespace Complexity.StackTableauProgram

open StackMachine (Registers set)
open StackProgram (Program Encoding)
open StackTableauArithmetic

/-- Run a test and enter the branch selected by its halting decision. -/
def select {k : Nat} {A B C : Type} (test : Program k A) (yes : Program k B)
    (no : Program k C) : Program k (Sum A (Sum B C)) where
  start := .inl test.start
  code := fun q => match q with
    | .inl a => StackProgram.mapOp Sum.inl
        (fun b => .goto (if b then .inr (.inl yes.start) else .inr (.inr no.start))) (test.code a)
    | .inr (.inl b) => StackProgram.mapOp (fun x => .inr (.inl x)) StackProgram.Op.halt (yes.code b)
    | .inr (.inr c) => StackProgram.mapOp (fun x => .inr (.inr x)) StackProgram.Op.halt (no.code c)

theorem select_step_test {k : Nat} {A B C : Type} (test : Program k A)
    (yes : Program k B) (no : Program k C) (a : A) (r : Registers k) :
    StackProgram.step (select test yes no) (.inl a) r =
      match StackProgram.step test a r with
      | .inl (decision, out) =>
          .inr ((if decision then .inr (.inl yes.start) else .inr (.inr no.start)), out)
      | .inr (next, out) => .inr (.inl next, out) := by
  cases hc : test.code a <;>
    simp [StackProgram.step, select, StackProgram.mapOp, hc, StackProgram.branch_map]

theorem exec_select_yes {k : Nat} {A B C : Type} (test : Program k A)
    (yes : Program k B) (no : Program k C) {a r t middle s result}
    (ht : StackProgram.Exec test a r t (true, middle))
    (hy : StackProgram.Exec yes yes.start middle s result) :
    StackProgram.Exec (select test yes no) (.inl a) r (t + s) result := by
  apply StackProgram.exec_link test (select test yes no) Sum.inl ht
  · intro a r a' r' hs
    rw [select_step_test, hs]
  · intro a r hs
    apply StackProgram.Exec.next (q' := .inr (.inl yes.start)) (r' := middle)
    · simp [select_step_test, hs]
    · exact StackProgram.exec_embed yes (select test yes no)
        (fun b => .inr (.inl b)) (by intro b; rfl) hy

theorem exec_select_no {k : Nat} {A B C : Type} (test : Program k A)
    (yes : Program k B) (no : Program k C) {a r t middle s result}
    (ht : StackProgram.Exec test a r t (false, middle))
    (hn : StackProgram.Exec no no.start middle s result) :
    StackProgram.Exec (select test yes no) (.inl a) r (t + s) result := by
  apply StackProgram.exec_link test (select test yes no) Sum.inl ht
  · intro a r a' r' hs
    rw [select_step_test, hs]
  · intro a r hs
    apply StackProgram.Exec.next (q' := .inr (.inr no.start)) (r' := middle)
    · simp [select_step_test, hs]
    · exact StackProgram.exec_embed no (select test yes no)
        (fun c => .inr (.inr c)) (by intro c; rfl) hn

inductive Command (k : Nat) where
  | stop (decision : Bool)
  | push (register : Fin (k + 1)) (bit : Bool)
  | pop (register : Fin (k + 1))
  | clear (register : Fin (k + 1))
  | copy (src dst scratch : Fin (k + 1))
  | length (src dst scratch : Fin (k + 1))
  | add (src dst scratch : Fin (k + 1))
  | multiply (src factor dst counter scratch : Fin (k + 1))
  | prependNat (number output scratch : Fin (k + 1))
  | prependLiteral (number output scratch : Fin (k + 1)) (sign : Bool)
  | seq (first second : Command k)
  | ifThenElse (test yes no : Command k)
  | branch (register : Fin (k + 1)) (empty zero one : Command k)
  | repeat (counter : Fin (k + 1)) (body : Command k)

abbrev CopyLabel := Sum Bool (Sum (Fin 4) (Fin 6))

def Label {k : Nat} : Command k → Type
  | .stop _ => Unit
  | .push _ _ => Bool
  | .pop _ => Bool
  | .clear _ => Bool
  | .copy _ _ _ => CopyLabel
  | .length _ _ _ => CopyLabel
  | .add _ _ _ => AddLabel
  | .multiply _ _ _ _ _ => MultiplyLabel
  | .prependNat _ _ _ => PrependNatLabel
  | .prependLiteral _ _ _ _ => PrependLiteralLabel
  | .seq first second => Sum (Label first) (Label second)
  | .ifThenElse test yes no => Sum (Label test) (Sum (Label yes) (Label no))
  | .branch _ empty zero one => Sum Unit (Sum (Label empty) (Sum (Label zero) (Label one)))
  | .repeat _ body => Sum Bool (Label body)

def encoding {k : Nat} : (command : Command k) → Encoding (Label command)
  | .stop _ => Encoding.unit
  | .push _ _ => Encoding.bool
  | .pop _ => Encoding.bool
  | .clear _ => Encoding.bool
  | .copy _ _ _ => StackWords.copyMapEncoding
  | .length _ _ _ => StackWords.copyMapEncoding
  | .add _ _ _ => addEncoding
  | .multiply _ _ _ _ _ => multiplyEncoding
  | .prependNat _ _ _ => prependNatEncoding
  | .prependLiteral _ _ _ _ => prependLiteralEncoding
  | .seq first second => (encoding first).sum (encoding second)
  | .ifThenElse test yes no => (encoding test).sum ((encoding yes).sum (encoding no))
  | .branch _ empty zero one =>
      Encoding.unit.sum ((encoding empty).sum ((encoding zero).sum (encoding one)))
  | .repeat _ body => Encoding.bool.sum (encoding body)

def compile {k : Nat} : (command : Command k) → Program k (Label command)
  | .stop b => StackProgram.stop k b
  | .push j b => StackProgram.push j b
  | .pop j => StackProgram.pop j
  | .clear j => StackWords.clear j
  | .copy src dst scratch => StackWords.copy src dst scratch
  | .length src dst scratch => StackWords.length src dst scratch
  | .add src dst scratch => addLength src dst scratch
  | .multiply src factor dst counter scratch => multiply src factor dst counter scratch
  | .prependNat number output scratch => prependNat number output scratch
  | .prependLiteral number output scratch sign => prependLiteral number output scratch sign
  | .seq first second => StackProgram.seq (compile first) (compile second)
  | .ifThenElse test yes no => select (compile test) (compile yes) (compile no)
  | .branch j empty zero one => StackProgram.peekCase j (compile empty) (compile zero) (compile one)
  | .repeat j body => StackProgram.whileCounter j (compile body)

/-- The executable finite-control stack machine for this syntax. -/
def machine {k : Nat} (command : Command k) : StackMachine.Machine :=
  StackProgram.compile (compile command) (encoding command)

inductive Exec {k : Nat} : Command k → Registers k → Nat → (Bool × Registers k) → Prop where
  | stop (b : Bool) (r : Registers k) : Exec (.stop b) r 1 (b, r)
  | push (j : Fin (k + 1)) (b : Bool) (r : Registers k) :
      Exec (.push j b) r 2 (true, set r j (b :: r j))
  | pop (j : Fin (k + 1)) (r : Registers k) :
      Exec (.pop j) r 2 (true, set r j (r j).tail)
  | clear (j : Fin (k + 1)) (r : Registers k) :
      Exec (.clear j) r ((r j).length + 2) (true, set r j [])
  | copy {src dst scratch : Fin (k + 1)} {r : Registers k}
      (hsd : src ≠ dst) (hst : src ≠ scratch) (hdt : dst ≠ scratch) (hs : r scratch = []) :
      Exec (.copy src dst scratch) r ((r dst).length + 5 * (r src).length + 6)
        (true, set r dst (r src))
  | length {src dst scratch : Fin (k + 1)} {r : Registers k}
      (hsd : src ≠ dst) (hst : src ≠ scratch) (hdt : dst ≠ scratch) (hs : r scratch = []) :
      Exec (.length src dst scratch) r ((r dst).length + 5 * (r src).length + 6)
        (true, set r dst (List.replicate (r src).length true))
  | add {src dst scratch : Fin (k + 1)} {r : Registers k}
      (hsd : src ≠ dst) (hst : src ≠ scratch) (hdt : dst ≠ scratch) (hs : r scratch = []) :
      Exec (.add src dst scratch) r (5 * (r src).length + 4)
        (true, set r dst (List.replicate (r src).length true ++ r dst))
  | multiply {src factor dst counter scratch : Fin (k + 1)} {r : Registers k} {m : Nat}
      (hsd : src ≠ dst) (hst : src ≠ scratch) (hdt : dst ≠ scratch)
      (hcs : counter ≠ src) (hcd : counter ≠ dst) (hct : counter ≠ scratch)
      (hfc : factor ≠ counter) (hft : factor ≠ scratch) (hfd : factor ≠ dst)
      (hs : r scratch = []) (hm : r factor = List.replicate m true) :
      Exec (.multiply src factor dst counter scratch) r
        ((r dst).length + (r counter).length + 5 * m + m * (5 * (r src).length + 5) + 10)
        (true, set (set r counter []) dst (List.replicate (m * (r src).length) true))
  | prependNat {number output scratch : Fin (k + 1)} {r : Registers k}
      (hno : number ≠ output) (hns : number ≠ scratch) (hos : output ≠ scratch)
      (hs : r scratch = []) :
      Exec (.prependNat number output scratch) r (5 * (r number).length + 6)
        (true, set r output (SAT.writeNat (r number).length ++ r output))
  | prependLiteral {number output scratch : Fin (k + 1)} {sign : Bool} {r : Registers k}
      (hno : number ≠ output) (hns : number ≠ scratch) (hos : output ≠ scratch)
      (hs : r scratch = []) :
      Exec (.prependLiteral number output scratch sign) r (5 * (r number).length + 8)
        (true, set r output (SAT.encodeLiteral ⟨(r number).length, sign⟩ ++ r output))
  | seq {first second : Command k} {r middle : Registers k} {t s : Nat} {result}
      (hfirst : Exec first r t (true, middle)) (hsecond : Exec second middle s result) :
      Exec (.seq first second) r (t + s) result
  | seqFailure {first second : Command k} {r out : Registers k} {t : Nat}
      (hfirst : Exec first r t (false, out)) :
      Exec (.seq first second) r t (false, out)
  | ifTrue {test yes no : Command k} {r middle : Registers k} {t s : Nat} {result}
      (htest : Exec test r t (true, middle)) (hyes : Exec yes middle s result) :
      Exec (.ifThenElse test yes no) r (t + s) result
  | ifFalse {test yes no : Command k} {r middle : Registers k} {t s : Nat} {result}
      (htest : Exec test r t (false, middle)) (hno : Exec no middle s result) :
      Exec (.ifThenElse test yes no) r (t + s) result
  | branchEmpty {j : Fin (k + 1)} {empty zero one : Command k} {r : Registers k} {t : Nat} {result}
      (hr : r j = []) (h : Exec empty r t result) :
      Exec (.branch j empty zero one) r (t + 1) result
  | branchZero {j : Fin (k + 1)} {empty zero one : Command k} {r : Registers k} {tail}
      {t : Nat} {result} (hr : r j = false :: tail) (h : Exec zero r t result) :
      Exec (.branch j empty zero one) r (t + 1) result
  | branchOne {j : Fin (k + 1)} {empty zero one : Command k} {r : Registers k} {tail}
      {t : Nat} {result} (hr : r j = true :: tail) (h : Exec one r t result) :
      Exec (.branch j empty zero one) r (t + 1) result
  | repeatDone {j : Fin (k + 1)} {body : Command k} {r : Registers k} (hr : r j = []) :
      Exec (.repeat j body) r 2 (true, r)
  | repeatNext {j : Fin (k + 1)} {body : Command k} {r middle : Registers k} {b tail t s result}
      (hr : r j = b :: tail) (hb : Exec body (set r j tail) t (true, middle))
      (hrest : Exec (.repeat j body) middle s result) :
      Exec (.repeat j body) r (t + s + 1) result
  | repeatFailure {j : Fin (k + 1)} {body : Command k} {r out : Registers k} {b tail t}
      (hr : r j = b :: tail) (hb : Exec body (set r j tail) t (false, out)) :
      Exec (.repeat j body) r (t + 1) (false, out)

/-- Every counted high-level execution expands into the same number of actual
elementary stack instructions. There is no uninterpreted operation or cost. -/
theorem Exec.compile {k : Nat} {command : Command k} {r : Registers k} {time result}
    (h : Exec command r time result) :
    StackProgram.Exec (compile command) (compile command).start r time result := by
  induction h with
  | stop b r => exact StackProgram.exec_stop k b r
  | push j b r => exact StackProgram.exec_push j b r
  | pop j r => exact StackProgram.exec_pop j r
  | clear j r => exact StackWords.exec_clear j r
  | copy hsd hst hdt hs => exact StackWords.exec_copy _ _ _ hsd hst hdt _ hs
  | length hsd hst hdt hs => exact StackWords.exec_length _ _ _ hsd hst hdt _ hs
  | add hsd hst hdt hs => exact exec_addLength _ _ _ hsd hst hdt _ hs
  | multiply hsd hst hdt hcs hcd hct hfc hft hfd hs hm =>
      exact exec_multiply _ _ _ _ _ hsd hst hdt hcs hcd hct hfc hft hfd _ hs _ hm
  | prependNat hno hns hos hs => exact exec_prependNat _ _ _ hno hns hos _ hs
  | prependLiteral hno hns hos hs => exact exec_prependLiteral _ _ _ hno hns hos _ _ hs
  | seq _ _ ihfirst ihsecond => exact StackProgram.exec_seq _ _ ihfirst ihsecond
  | seqFailure _ ihfirst => exact StackProgram.exec_seq_failure _ _ ihfirst
  | ifTrue _ _ ihtest ihyes => exact exec_select_yes _ _ _ ihtest ihyes
  | ifFalse _ _ ihtest ihno => exact exec_select_no _ _ _ ihtest ihno
  | branchEmpty hr _ ih => exact StackProgram.exec_peekCase_empty _ _ _ _ hr ih
  | branchZero hr _ ih => exact StackProgram.exec_peekCase_zero _ _ _ _ hr ih
  | branchOne hr _ ih => exact StackProgram.exec_peekCase_one _ _ _ _ hr ih
  | repeatDone hr => exact StackProgram.exec_whileCounter_done _ _ _ hr
  | repeatNext hr _ _ ihbody ihrest => exact StackProgram.exec_whileCounter_next _ _ hr ihbody ihrest
  | repeatFailure hr _ ihbody => exact StackProgram.exec_whileCounter_failure _ _ hr ihbody

theorem Exec.machine_run {k : Nat} {command : Command k} {r : Registers k} {time result}
    (h : Exec command r time result) :
    StackMachine.run (machine command) time ⟨(machine command).start, r⟩ = some result :=
  StackProgram.compile_exec (encoding command) h.compile

end Complexity.StackTableauProgram
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackTableauEmitterCompile.lean` (module `CobhamLean.Vendor.Complexity.StackTableauEmitterCompile`). Core-only source: compatibility preamble. 1 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackTableauEmitterCompile.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
A concrete finite-stack compiler for the clause-emitter language. Every numeric
operation expands into stack-cell operations; loop counters are unary stacks.
There is no instruction that evaluates an arbitrary Lean function. Registers
are allocated from a statically bounded suffix. The execution lemmas below
establish costs and effects of the compiler's elementary combinators.
-/

@[expose] public section

namespace Complexity.StackTableauEmitterCompile

open StackTableauEmitter
open StackTableauProgram (Command Exec)
open StackMachine (Registers)

/-- A total address constructor. Compiler allocations stay below `k + 1`, so
its remainder operation does not identify any allocated addresses. -/
def register (k index : Nat) : Fin (k + 1) := ⟨index % (k + 1), Nat.mod_lt _ (by omega)⟩

theorem register_val {k index : Nat} (h : index < k + 1) :
    (register k index).val = index := Nat.mod_eq_of_lt h

theorem register_ne {k a b : Nat} (ha : a < k + 1) (hb : b < k + 1) (hab : a ≠ b) :
    register k a ≠ register k b := by
  intro h
  have heq := congrArg Fin.val h
  simp only [register_val ha, register_val hb] at heq
  exact hab heq

/-- A fixed numeral is compiled into a finite sequence of pushes. -/
def pushTrue {k : Nat} (dst : Fin (k + 1)) : Nat → Command k
  | 0 => .stop true
  | n + 1 => .seq (.push dst true) (pushTrue dst n)

/-- Clear a register and write a fixed unary numeral. -/
def constant {k : Nat} (dst : Fin (k + 1)) (n : Nat) : Command k :=
  .seq (.clear dst) (pushTrue dst n)

/-- Pop one destination cell per counter cell, saturating at the empty word. -/
def subtractCounter {k : Nat} (counter dst : Fin (k + 1)) : Command k :=
  .repeat counter (.pop dst)

/-- Expression scratch-register demand, excluding its destination and the two
shared arithmetic work registers. -/
def numSpace {n : Nat} : NumExpr n → Nat
  | .var _ => 0
  | .const _ => 0
  | .add left right | .mul left right | .sub left right =>
      2 + max (numSpace left) (numSpace right)
  | .pred value => numSpace value

/-- Compile one expression; `dst` is outside the fresh suffix beginning at
`base`. Registers 3 and 4 are reserved scratch and arithmetic counter. -/
def compileNum {k n : Nat} (env : Fin n → Fin (k + 1))
    (dst : Fin (k + 1)) (base : Nat) : NumExpr n → Command k
  | .var index => .copy (env index) dst (register k 3)
  | .const value => constant dst value
  | .add left right =>
      .seq (compileNum env (register k base) (base + 2) left)
        (.seq (compileNum env (register k (base + 1)) (base + 2) right)
          (.seq (.copy (register k base) dst (register k 3))
            (.add (register k (base + 1)) dst (register k 3))))
  | .mul left right =>
      .seq (compileNum env (register k base) (base + 2) left)
        (.seq (compileNum env (register k (base + 1)) (base + 2) right)
          (.multiply (register k base) (register k (base + 1)) dst (register k 4) (register k 3)))
  | .sub left right =>
      .seq (compileNum env (register k base) (base + 2) left)
        (.seq (compileNum env (register k (base + 1)) (base + 2) right)
          (.seq (.copy (register k base) dst (register k 3))
            (.seq (.copy (register k (base + 1)) (register k 4) (register k 3))
              (subtractCounter (register k 4) dst))))
  | .pred value => .seq (compileNum env dst base value) (.pop dst)

/-- Workspace for a literal list; every literal reuses the same expression
workspace after its number has been serialized. -/
def literalSpace {n : Nat} : List (LiteralExpr n) → Nat
  | [] => 1
  | literal :: rest => max (1 + numSpace literal.index) (literalSpace rest)

/-- Emit the tail first, then prepend the head, preserving the source order. -/
def compileLiterals {k n : Nat} (env : Fin n → Fin (k + 1))
    (base : Nat) : List (LiteralExpr n) → Command k
  | [] => .stop true
  | literal :: rest =>
      .seq (compileLiterals env base rest)
        (.seq (compileNum env (register k base) (base + 1) literal.index)
          (.prependLiteral (register k base) (register k 0) (register k 3) literal.positive))

def programSpace {n : Nat} : ClauseProgram n → Nat
  | .clause literals => literalSpace literals
  | .seq first second => max (programSpace first) (programSpace second)
  | .forDown bound body => 2 + max (numSpace bound) (programSpace body)
  | .ifLe left right yes no =>
      2 + max (max (numSpace left) (numSpace right)) (max (programSpace yes) (programSpace no))
  | .ifInput index empty zero one =>
      2 + max (numSpace index) (max (programSpace empty) (max (programSpace zero) (programSpace one)))

/-- Compile clauses by prepending their bytes. Every emitted clause increments
the actual header counter in register 2. -/
def compileBody {k n : Nat} (env : Fin n → Fin (k + 1))
    (base : Nat) (program : ClauseProgram n) : Command k :=
  match program with
  | .clause literals =>
      .seq (compileLiterals env base literals)
        (.seq (constant (register k base) literals.length)
          (.seq (.prependNat (register k base) (register k 0) (register k 3))
            (.push (register k 2) true)))
  | .seq first second => .seq (compileBody env base second) (compileBody env base first)
  | .forDown bound body =>
      .seq (compileNum env (register k base) (base + 2) bound)
        (.seq (constant (register k (base + 1)) 0)
          (.repeat (register k base)
            (.seq (compileBody (Fin.cases (register k (base + 1)) env) (base + 2) body)
              (.push (register k (base + 1)) true))))
  | .ifLe left right yes no =>
      .seq (compileNum env (register k base) (base + 2) left)
        (.seq (compileNum env (register k (base + 1)) (base + 2) right)
          (.seq (subtractCounter (register k (base + 1)) (register k base))
            (.branch (register k base) (compileBody env (base + 2) yes)
              (compileBody env (base + 2) no) (compileBody env (base + 2) no))))
  | .ifInput index empty zero one =>
      .seq (compileNum env (register k base) (base + 2) index)
        (.seq (.copy (register k 1) (register k (base + 1)) (register k 3))
          (.seq (subtractCounter (register k base) (register k (base + 1)))
            (.branch (register k (base + 1)) (compileBody env (base + 2) empty)
              (compileBody env (base + 2) zero) (compileBody env (base + 2) one))))

/-- Closed input-indexed emitters receive input length as their sole numeric
parameter. Register zero starts with the input, as required by StackMachine. -/
def command (program : ClauseProgram 1) : Command (6 + programSpace program) :=
  let k := 6 + programSpace program
  .seq (.copy (register k 0) (register k 1) (register k 3))
    (.seq (.clear (register k 0))
      (.seq (.length (register k 1) (register k 5) (register k 3))
        (.seq (compileBody (fun _ => register k 5) 6 program)
          (.prependNat (register k 2) (register k 0) (register k 3)))))

/-- The resulting machine has a fixed finite number of states and stacks for
each fixed emitter syntax. Its instruction set is entirely elementary. -/
def machine (program : ClauseProgram 1) : StackMachine.Machine :=
  StackTableauProgram.machine (command program)

theorem exec_pushTrue {k : Nat} (dst : Fin (k + 1)) (n : Nat) (r : Registers k) :
    Exec (pushTrue dst n) r (2 * n + 1)
      (true, StackMachine.set r dst (List.replicate n true ++ r dst)) := by
  induction n generalizing r with
  | zero => simpa [pushTrue] using Exec.stop true r
  | succ n ih =>
      have h := Exec.seq (Exec.push dst true r) (ih (StackMachine.set r dst (true :: r dst)))
      simpa [pushTrue, List.replicate_succ', List.append_assoc,
        Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem exec_constant {k : Nat} (dst : Fin (k + 1)) (n : Nat) (r : Registers k) :
    Exec (constant dst n) r ((r dst).length + 2 * n + 3)
      (true, StackMachine.set r dst (List.replicate n true)) := by
  have h := Exec.seq (Exec.clear dst r) (exec_pushTrue dst n (StackMachine.set r dst []))
  have ht : (r dst).length + 2 + (2 * n + 1) = (r dst).length + 2 * n + 3 := by omega
  rw [ht] at h
  simpa [constant] using h

theorem exec_subtractCounter {k : Nat} (counter dst : Fin (k + 1))
    (hcd : counter ≠ dst) (n : Nat) (r : Registers k)
    (hc : r counter = List.replicate n true) :
    Exec (subtractCounter counter dst) r (3 * n + 2)
      (true, StackMachine.set (StackMachine.set r counter []) dst ((r dst).drop n)) := by
  induction n generalizing r with
  | zero =>
      have hr : StackMachine.set (StackMachine.set r counter []) dst (r dst) = r := by
        have hc' : r counter = [] := hc
        rw [← hc', StackWords.set_unchanged, StackWords.set_unchanged]
      simpa [subtractCounter, hr] using Exec.repeatDone hc
  | succ n ih =>
      let popped := StackMachine.set r counter (List.replicate n true)
      let middle := StackMachine.set popped dst ((popped dst).tail)
      have hm : middle counter = List.replicate n true := by
        simp [middle, popped, hcd]
      have hi := ih middle hm
      have hp : Exec (.pop dst) popped 2 (true, middle) := Exec.pop dst popped
      have hout : StackMachine.set (StackMachine.set middle counter []) dst ((middle dst).drop n) =
          StackMachine.set (StackMachine.set r counter []) dst ((r dst).drop (n + 1)) := by
        funext a
        by_cases had : a = dst
        · subst a
          simp [middle, popped, Ne.symm hcd, List.drop_tail]
        · by_cases hac : a = counter
          · subst a; simp [had]
          · simp [StackMachine.set, middle, popped, had, hac]
      have hh := Exec.repeatNext (by simpa [List.replicate_succ] using hc) hp hi
      rw [hout] at hh
      have ht : 2 + (3 * n + 2) + 1 = 3 * (n + 1) + 2 := by omega
      rw [ht] at hh
      exact hh

/-- An expression changes only its destination, shared arithmetic counter,
and its statically allocated suffix. -/
def Frame {k : Nat} (base : Nat) (dst : Fin (k + 1))
    (before after : Registers k) : Prop :=
  ∀ j, j.val < base → j ≠ dst → j ≠ register k 4 → after j = before j

theorem Frame.refl {k : Nat} (base : Nat) (dst : Fin (k + 1)) (r : Registers k) :
    Frame base dst r r := by intro _ _ _ _; rfl

theorem Frame.trans {k base : Nat} {dst : Fin (k + 1)} {r s t : Registers k}
    (hrs : Frame base dst r s) (hst : Frame base dst s t) : Frame base dst r t := by
  intro j hj hd hc
  exact (hst j hj hd hc).trans (hrs j hj hd hc)

theorem Frame.weaken {k base base' : Nat} {dst dst' : Fin (k + 1)}
    {r s : Registers k} (h : Frame base' dst' r s) (hb : base ≤ base')
    (hd : dst' = dst ∨ base ≤ dst'.val) : Frame base dst r s := by
  intro j hj hjd hjc
  apply h j (by omega) _ hjc
  intro heq
  rcases hd with hd | hd
  · exact hjd (heq.trans hd)
  · subst j; omega

theorem Frame.set {k base : Nat} {dst target : Fin (k + 1)} (r : Registers k)
    (value : List Bool) (h : target = dst ∨ target = register k 4 ∨ base ≤ target.val) :
    Frame base dst r (StackMachine.set r target value) := by
  intro j hj hd hc
  apply StackMachine.set_other r _
  intro heq
  subst j
  rcases h with h | h | h
  · exact hd h
  · exact hc h
  · omega

theorem frame_scratch {k base : Nat} {dst : Fin (k + 1)} {r s : Registers k}
    (h : Frame base dst r s) (hb : 5 ≤ base) (hd : 5 ≤ dst.val)
    (hk : 5 ≤ k + 1) : s (register k 3) = r (register k 3) := by
  apply h
  · rw [register_val (by omega)] <;> omega
  · intro heq
    have hv := congrArg Fin.val heq
    rw [register_val (by omega)] at hv
    omega
  · exact register_ne (by omega) (by omega) (by omega)

end Complexity.StackTableauEmitterCompile
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackTableauNumCorrect.lean` (module `CobhamLean.Vendor.Complexity.StackTableauNumCorrect`). Core-only source: compatibility preamble. 9 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackTableauNumCorrect.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
@[expose] public section

namespace Complexity.StackTableauEmitterCompile

open StackTableauEmitter
open StackTableauProgram (Command Exec)
open StackMachine (Registers)

/-- Numeric expression execution, with an explicit frame around its work area. -/
def NumCorrect {n : Nat} (expression : NumExpr n) : Prop :=
  ∀ {k : Nat} (envRegisters : Fin n → Fin (k + 1)) (env : Env n)
    (dst : Fin (k + 1)) (base : Nat) (r : Registers k),
    5 ≤ dst.val → dst.val < base →
    (∀ i, 5 ≤ (envRegisters i).val ∧ (envRegisters i).val < base ∧ envRegisters i ≠ dst) →
    base + numSpace expression ≤ k + 1 →
    (∀ i, r (envRegisters i) = List.replicate (env i) true) →
    r (register k 3) = [] →
    ∃ time out, Exec (compileNum envRegisters dst base expression) r time (true, out) ∧
      out dst = List.replicate (expression.eval env) true ∧ Frame base dst r out

/-- Both operands are evaluated into disjoint fresh registers. -/
theorem eval_operands {n : Nat} (left right : NumExpr n)
    (hl : NumCorrect left) (hr : NumCorrect right)
    {k : Nat} (envRegisters : Fin n → Fin (k + 1)) (env : Env n)
    (dst : Fin (k + 1)) (base : Nat) (r : Registers k)
    (hd : 5 ≤ dst.val) (hdb : dst.val < base)
    (he : ∀ i, 5 ≤ (envRegisters i).val ∧ (envRegisters i).val < base ∧ envRegisters i ≠ dst)
    (hk : base + (2 + max (numSpace left) (numSpace right)) ≤ k + 1)
    (hv : ∀ i, r (envRegisters i) = List.replicate (env i) true)
    (hs : r (register k 3) = []) :
    ∃ time out,
      Exec (.seq (compileNum envRegisters (register k base) (base + 2) left)
        (compileNum envRegisters (register k (base + 1)) (base + 2) right)) r time (true, out) ∧
      out (register k base) = List.replicate (left.eval env) true ∧
      out (register k (base + 1)) = List.replicate (right.eval env) true ∧
      out (register k 3) = [] ∧ Frame base dst r out := by
  have hb : 5 ≤ base := by omega
  have hbase : base < k + 1 := by omega
  have hbase' : base + 1 < k + 1 := by omega
  have ht : 5 ≤ k + 1 := by omega
  have henvLeft : ∀ i, 5 ≤ (envRegisters i).val ∧
      (envRegisters i).val < base + 2 ∧ envRegisters i ≠ register k base := by
    intro i
    rcases he i with ⟨hi, hib, _⟩
    refine ⟨hi, by omega, ?_⟩
    intro heq
    have heq' := congrArg Fin.val heq
    rw [register_val hbase] at heq'
    omega
  obtain ⟨ltime, middle, lexec, lval, lframe⟩ :=
    hl envRegisters env (register k base) (base + 2) r
      (by rw [register_val hbase] <;> omega) (by rw [register_val hbase] <;> omega)
      henvLeft (by have := Nat.le_max_left (numSpace left) (numSpace right); omega) hv hs
  have hs' : middle (register k 3) = [] :=
    (frame_scratch lframe (by omega) (by rw [register_val hbase] <;> omega) ht).trans hs
  have hv' : ∀ i, middle (envRegisters i) = List.replicate (env i) true := by
    intro i
    rw [lframe (envRegisters i) (henvLeft i).2.1 (henvLeft i).2.2]
    · exact hv i
    · intro heq
      have heq' := congrArg Fin.val heq
      rw [register_val (by omega)] at heq'
      have := (he i).1
      omega
  have henvRight : ∀ i, 5 ≤ (envRegisters i).val ∧
      (envRegisters i).val < base + 2 ∧ envRegisters i ≠ register k (base + 1) := by
    intro i
    rcases he i with ⟨hi, hib, _⟩
    refine ⟨hi, by omega, ?_⟩
    intro heq
    have heq' := congrArg Fin.val heq
    rw [register_val hbase'] at heq'
    omega
  obtain ⟨rtime, out, rexec, rval, rframe⟩ :=
    hr envRegisters env (register k (base + 1)) (base + 2) middle
      (by rw [register_val hbase'] <;> omega) (by rw [register_val hbase'] <;> omega)
      henvRight (by have := Nat.le_max_right (numSpace left) (numSpace right); omega) hv' hs'
  refine ⟨ltime + rtime, out, Exec.seq lexec rexec, ?_, rval, ?_, ?_⟩
  · rw [rframe (register k base) (by rw [register_val hbase] <;> omega)
      (register_ne hbase hbase' (by omega)) (register_ne hbase (by omega) (by omega))]
    exact lval
  · exact (frame_scratch rframe (by omega) (by rw [register_val hbase'] <;> omega) ht).trans hs'
  · exact (lframe.weaken (by omega) (Or.inr (by rw [register_val hbase] <;> omega))).trans
      (rframe.weaken (by omega) (Or.inr (by rw [register_val hbase'] <;> omega)))

theorem register_ne_fin {k a : Nat} {j : Fin (k + 1)} (ha : a < k + 1)
    (h : a ≠ j.val) : register k a ≠ j := by
  intro heq
  exact h ((register_val ha).symm.trans (congrArg Fin.val heq))

theorem exec_seq_assoc {k : Nat} {a b c : Command k} {r middle : Registers k}
    {t s : Nat} {result} (hab : Exec (.seq a b) r t (true, middle))
    (hc : Exec c middle s result) : Exec (.seq a (.seq b c)) r (t + s) result := by
  cases hab with
  | seq ha hb => simpa [Nat.add_assoc] using Exec.seq ha (Exec.seq hb hc)

theorem compileNum_correct {n : Nat} (expression : NumExpr n) : NumCorrect expression := by
  induction expression with
  | var index =>
      intro k envRegisters env dst base r hd hdb he hk hv hs
      have hdt : dst ≠ register k 3 := Ne.symm (register_ne_fin (by omega) (by omega))
      have hit : envRegisters index ≠ register k 3 := by
        apply Ne.symm (register_ne_fin (by omega) _)
        have := (he index).1
        omega
      refine ⟨_, _, Exec.copy (he index).2.2 hit hdt hs, ?_, ?_⟩
      · simpa [NumExpr.eval] using hv index
      · exact Frame.set r _ (Or.inl rfl)
  | const value =>
      intro k envRegisters env dst base r hd hdb he hk hv hs
      refine ⟨_, _, exec_constant dst value r, ?_, ?_⟩
      · simp [NumExpr.eval]
      · exact Frame.set r _ (Or.inl rfl)
  | pred value ih =>
      intro k envRegisters env dst base r hd hdb he hk hv hs
      obtain ⟨t, middle, hex, hval, hframe⟩ := ih envRegisters env dst base r hd hdb he hk hv hs
      refine ⟨_, _, Exec.seq hex (Exec.pop dst middle), ?_, ?_⟩
      · simp [NumExpr.eval, hval]
      · exact hframe.trans (Frame.set middle _ (Or.inl rfl))
  | add left right ihl ihr =>
      intro k envRegisters env dst base r hd hdb he hk hv hs
      obtain ⟨t, middle, hex, hl, hr, hscratch, hf⟩ :=
        eval_operands left right ihl ihr envRegisters env dst base r hd hdb he hk hv hs
      have hleft : base < k + 1 := by change base + (2 + _) ≤ k + 1 at hk; omega
      have hright : base + 1 < k + 1 := by change base + (2 + _) ≤ k + 1 at hk; omega
      have hld : register k base ≠ dst := register_ne_fin hleft (by omega)
      have hrd : register k (base + 1) ≠ dst := register_ne_fin hright (by omega)
      have hls : register k base ≠ register k 3 := register_ne hleft (by omega) (by omega)
      have hrs : register k (base + 1) ≠ register k 3 := register_ne hright (by omega) (by omega)
      have hds : dst ≠ register k 3 := Ne.symm (register_ne_fin (by omega) (by omega))
      let copied := StackMachine.set middle dst (middle (register k base))
      have hcopy : Exec (.copy (register k base) dst (register k 3)) middle _ (true, copied) :=
        Exec.copy hld hls hds hscratch
      have hsc : copied (register k 3) = [] := by simp [copied, Ne.symm hds, hscratch]
      have hadd := Exec.add hrd hrs hds hsc
      refine ⟨_, _, exec_seq_assoc hex (Exec.seq hcopy hadd), ?_, ?_⟩
      · simp [copied, hrd, hr, hl, NumExpr.eval, Nat.add_comm]
      · exact hf.trans ((Frame.set middle _ (Or.inl rfl)).trans
          (Frame.set copied _ (Or.inl rfl)))
  | mul left right ihl ihr =>
      intro k envRegisters env dst base r hd hdb he hk hv hs
      obtain ⟨t, middle, hex, hl, hr, hscratch, hf⟩ :=
        eval_operands left right ihl ihr envRegisters env dst base r hd hdb he hk hv hs
      have hleft : base < k + 1 := by change base + (2 + _) ≤ k + 1 at hk; omega
      have hright : base + 1 < k + 1 := by change base + (2 + _) ≤ k + 1 at hk; omega
      have hld : register k base ≠ dst := register_ne_fin hleft (by omega)
      have hrd : register k (base + 1) ≠ dst := register_ne_fin hright (by omega)
      have hls : register k base ≠ register k 3 := register_ne hleft (by omega) (by omega)
      have hrs : register k (base + 1) ≠ register k 3 := register_ne hright (by omega) (by omega)
      have hds : dst ≠ register k 3 := Ne.symm (register_ne_fin (by omega) (by omega))
      have hcl : register k 4 ≠ register k base := register_ne (by omega) hleft (by omega)
      have hcd : register k 4 ≠ dst := register_ne_fin (by omega) (by omega)
      have hcs : register k 4 ≠ register k 3 := register_ne (by omega) (by omega) (by omega)
      have hrc : register k (base + 1) ≠ register k 4 := register_ne hright (by omega) (by omega)
      have hm := Exec.multiply hld hls hds hcl hcd hcs hrc hrs hrd hscratch hr
      refine ⟨_, _, exec_seq_assoc hex hm, ?_, ?_⟩
      · simp [NumExpr.eval, hl, Nat.mul_comm]
      · exact hf.trans ((Frame.set middle _ (Or.inr (Or.inl rfl))).trans
          (Frame.set _ _ (Or.inl rfl)))
  | sub left right ihl ihr =>
      intro k envRegisters env dst base r hd hdb he hk hv hs
      obtain ⟨t, middle, hex, hl, hr, hscratch, hf⟩ :=
        eval_operands left right ihl ihr envRegisters env dst base r hd hdb he hk hv hs
      have hleft : base < k + 1 := by change base + (2 + _) ≤ k + 1 at hk; omega
      have hright : base + 1 < k + 1 := by change base + (2 + _) ≤ k + 1 at hk; omega
      have hld : register k base ≠ dst := register_ne_fin hleft (by omega)
      have hrd : register k (base + 1) ≠ dst := register_ne_fin hright (by omega)
      have hls : register k base ≠ register k 3 := register_ne hleft (by omega) (by omega)
      have hrs : register k (base + 1) ≠ register k 3 := register_ne hright (by omega) (by omega)
      have hds : dst ≠ register k 3 := Ne.symm (register_ne_fin (by omega) (by omega))
      have hcd : register k 4 ≠ dst := register_ne_fin (by omega) (by omega)
      have hcs : register k 4 ≠ register k 3 := register_ne (by omega) (by omega) (by omega)
      have hrc : register k (base + 1) ≠ register k 4 := register_ne hright (by omega) (by omega)
      let copied := StackMachine.set middle dst (middle (register k base))
      have hcopy : Exec (.copy (register k base) dst (register k 3)) middle _ (true, copied) :=
        Exec.copy hld hls hds hscratch
      have hsc : copied (register k 3) = [] := by simp [copied, Ne.symm hds, hscratch]
      let counted := StackMachine.set copied (register k 4) (copied (register k (base + 1)))
      have hcounter : Exec (.copy (register k (base + 1)) (register k 4) (register k 3))
          copied _ (true, counted) := Exec.copy hrc hrs hcs hsc
      have hcval : counted (register k 4) = List.replicate (right.eval env) true := by
        simp [counted, copied, hrd, hr]
      have hsub := exec_subtractCounter (register k 4) dst hcd (right.eval env) counted hcval
      refine ⟨_, _, exec_seq_assoc hex (Exec.seq hcopy (Exec.seq hcounter hsub)), ?_, ?_⟩
      · simp [counted, copied, Ne.symm hcd, hl, NumExpr.eval]
      · exact hf.trans ((Frame.set middle _ (Or.inl rfl)).trans
          ((Frame.set copied _ (Or.inr (Or.inl rfl))).trans
            ((Frame.set counted _ (Or.inr (Or.inl rfl))).trans
              (Frame.set _ _ (Or.inl rfl)))))

end Complexity.StackTableauEmitterCompile
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackTableauBodySpec.lean` (module `CobhamLean.Vendor.Complexity.StackTableauBodySpec`). Core-only source: compatibility preamble. 7 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackTableauBodySpec.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
@[expose] public section

namespace Complexity.StackTableauEmitterCompile

open StackTableauEmitter
open StackTableauProgram (Command Exec)
open StackMachine (Registers)

/-- A clause emitter preserves lexical variables and input, while modifying
output (0), emitted-clause count (2), arithmetic counter (4), and its suffix. -/
def BodyFrame {k : Nat} (base : Nat) (before after : Registers k) : Prop :=
  ∀ j, j.val < base → j ≠ register k 0 → j ≠ register k 2 → j ≠ register k 4 → after j = before j

theorem BodyFrame.refl {k : Nat} (base : Nat) (r : Registers k) : BodyFrame base r r := by
  intro _ _ _ _ _; rfl

theorem BodyFrame.trans {k base : Nat} {r s t : Registers k}
    (hrs : BodyFrame base r s) (hst : BodyFrame base s t) : BodyFrame base r t := by
  intro j hj h0 h2 h4
  exact (hst j hj h0 h2 h4).trans (hrs j hj h0 h2 h4)

theorem BodyFrame.weaken {k base base' : Nat} {r s : Registers k}
    (h : BodyFrame base' r s) (hb : base ≤ base') : BodyFrame base r s := by
  intro j hj h0 h2 h4
  exact h j (by omega) h0 h2 h4

theorem BodyFrame.set {k base : Nat} {target : Fin (k + 1)} (r : Registers k)
    (value : List Bool)
    (h : target = register k 0 ∨ target = register k 2 ∨ target = register k 4 ∨ base ≤ target.val) :
    BodyFrame base r (StackMachine.set r target value) := by
  intro j hj h0 h2 h4
  apply StackMachine.set_other r _
  intro heq
  subst j
  rcases h with h | h | h | h
  · exact h0 h
  · exact h2 h
  · exact h4 h
  · omega

theorem Frame.toBody {k base base' : Nat} {dst : Fin (k + 1)} {r s : Registers k}
    (h : Frame base' dst r s) (hb : base ≤ base')
    (hd : dst = register k 0 ∨ dst = register k 2 ∨ base ≤ dst.val) : BodyFrame base r s := by
  intro j hj h0 h2 h4
  apply h j (by omega) _ h4
  intro heq
  rcases hd with hd | hd | hd
  · exact h0 (heq.trans hd)
  · exact h2 (heq.trans hd)
  · subst j; omega

theorem BodyFrame.input {k base : Nat} {r s : Registers k} (h : BodyFrame base r s)
    (hb : 5 ≤ base) (hk : 5 ≤ k + 1) : s (register k 1) = r (register k 1) := by
  exact h _ (by rw [register_val (by omega)] <;> omega)
    (register_ne (by omega) (by omega) (by omega))
    (register_ne (by omega) (by omega) (by omega))
    (register_ne (by omega) (by omega) (by omega))

theorem BodyFrame.scratch {k base : Nat} {r s : Registers k} (h : BodyFrame base r s)
    (hb : 5 ≤ base) (hk : 5 ≤ k + 1) : s (register k 3) = r (register k 3) := by
  exact h _ (by rw [register_val (by omega)] <;> omega)
    (register_ne (by omega) (by omega) (by omega))
    (register_ne (by omega) (by omega) (by omega))
    (register_ne (by omega) (by omega) (by omega))

theorem BodyFrame.env {k n base : Nat} {r s : Registers k} (h : BodyFrame base r s)
    (envRegisters : Fin n → Fin (k + 1))
    (he : ∀ i, 5 ≤ (envRegisters i).val ∧ (envRegisters i).val < base)
    (hk : 5 ≤ k + 1) (i : Fin n) : s (envRegisters i) = r (envRegisters i) := by
  have hi := he i
  exact h _ hi.2
    (Ne.symm (register_ne_fin (by omega) (by omega)))
    (Ne.symm (register_ne_fin (by omega) (by omega)))
    (Ne.symm (register_ne_fin (by omega) (by omega)))

/-- Exact streamed bytes and exact increment of the clause counter, with all
lexically bound variables and the original input preserved. -/
def BodyCorrect {n : Nat} (program : ClauseProgram n) : Prop :=
  ∀ {k : Nat} (envRegisters : Fin n → Fin (k + 1)) (env : Env n)
    (base : Nat) (input : SAT.Word) (r : Registers k),
    5 ≤ base →
    (∀ i, 5 ≤ (envRegisters i).val ∧ (envRegisters i).val < base) →
    base + programSpace program ≤ k + 1 →
    (∀ i, r (envRegisters i) = List.replicate (env i) true) →
    r (register k 1) = input → r (register k 3) = [] →
    ∃ time out, Exec (compileBody envRegisters base program) r time (true, out) ∧
      out (register k 0) = SAT.writeValues SAT.encodeClause (program.emit input env) ++ r (register k 0) ∧
      out (register k 2) = List.replicate (program.emit input env).length true ++ r (register k 2) ∧
      BodyFrame base r out

theorem writeValues_append {α : Type} (encode : α → SAT.Word) (a b : List α) :
    SAT.writeValues encode (a ++ b) = SAT.writeValues encode a ++ SAT.writeValues encode b := by
  induction a with
  | nil => rfl
  | cons head tail ih => simp [SAT.writeValues, ih, List.append_assoc]

abbrev WorkFrame {k : Nat} (base : Nat) (before after : Registers k) : Prop :=
  Frame base (register k 4) before after

theorem work_toBody {k base : Nat} {r s : Registers k} (h : WorkFrame base r s) :
    BodyFrame base r s := by
  intro j hj _ _ h4
  exact h j hj h4 h4

theorem work_output {k base : Nat} {r s : Registers k} (h : WorkFrame base r s)
    (hb : 5 ≤ base) (hk : 5 ≤ k + 1) : s (register k 0) = r (register k 0) := by
  exact h _ (by rw [register_val (by omega)] <;> omega)
    (register_ne (by omega) (by omega) (by omega))
    (register_ne (by omega) (by omega) (by omega))

theorem work_count {k base : Nat} {r s : Registers k} (h : WorkFrame base r s)
    (hb : 5 ≤ base) (hk : 5 ≤ k + 1) : s (register k 2) = r (register k 2) := by
  exact h _ (by rw [register_val (by omega)] <;> omega)
    (register_ne (by omega) (by omega) (by omega))
    (register_ne (by omega) (by omega) (by omega))

/-- Evaluate a number entirely in the work suffix, preserving output/count. -/
theorem eval_work_num {n k : Nat} (expression : NumExpr n)
    (envRegisters : Fin n → Fin (k + 1)) (env : Env n)
    (base dest next : Nat) (r : Registers k)
    (hb : 5 ≤ base) (hd : base ≤ dest) (hn : dest < next)
    (he : ∀ i, 5 ≤ (envRegisters i).val ∧ (envRegisters i).val < base)
    (hk : next + numSpace expression ≤ k + 1)
    (hv : ∀ i, r (envRegisters i) = List.replicate (env i) true)
    (hs : r (register k 3) = []) :
    ∃ time out, Exec (compileNum envRegisters (register k dest) next expression) r time (true, out) ∧
      out (register k dest) = List.replicate (expression.eval env) true ∧
      Frame next (register k dest) r out ∧ WorkFrame base r out := by
  have hdest : dest < k + 1 := by omega
  obtain ⟨time, out, hex, hval, hframe⟩ :=
    compileNum_correct expression envRegisters env (register k dest) next r
      (by rw [register_val hdest] <;> omega) (by rw [register_val hdest] <;> omega)
      (by intro i; refine ⟨(he i).1, by have := (he i).2; omega, ?_⟩
          apply Ne.symm (register_ne_fin hdest _)
          have := (he i).2
          omega) hk hv hs
  exact ⟨time, out, hex, hval, hframe,
    hframe.weaken (by omega) (Or.inr (by rw [register_val hdest] <;> omega))⟩

end Complexity.StackTableauEmitterCompile
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackTableauLiteralCorrect.lean` (module `CobhamLean.Vendor.Complexity.StackTableauLiteralCorrect`). Core-only source: compatibility preamble. 9 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackTableauLiteralCorrect.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
@[expose] public section

namespace Complexity.StackTableauEmitterCompile

open StackTableauEmitter
open StackTableauProgram (Command Exec)
open StackMachine (Registers)

theorem literalSpace_pos {n : Nat} (literals : List (LiteralExpr n)) :
    0 < literalSpace literals := by
  cases literals with
  | nil => exact Nat.zero_lt_succ 0
  | cons literal rest =>
    have := Nat.le_max_left (1 + numSpace literal.index) (literalSpace rest)
    change 0 < max _ _
    omega

theorem compileLiterals_correct {n : Nat} (literals : List (LiteralExpr n))
    {k : Nat} (envRegisters : Fin n → Fin (k + 1)) (env : Env n)
    (base : Nat) (r : Registers k) (hb : 5 ≤ base)
    (he : ∀ i, 5 ≤ (envRegisters i).val ∧ (envRegisters i).val < base)
    (hk : base + literalSpace literals ≤ k + 1)
    (hv : ∀ i, r (envRegisters i) = List.replicate (env i) true)
    (hs : r (register k 3) = []) :
    ∃ time out, Exec (compileLiterals envRegisters base literals) r time (true, out) ∧
      out (register k 0) =
        SAT.writeValues SAT.encodeLiteral (literals.map (fun literal => literal.eval env)) ++
          r (register k 0) ∧
      Frame base (register k 0) r out := by
  induction literals generalizing r with
  | nil => exact ⟨1, r, Exec.stop true r, rfl, Frame.refl _ _ _⟩
  | cons literal rest ih =>
    have hbase : base < k + 1 := by have := literalSpace_pos (literal :: rest); omega
    have hrest : base + literalSpace rest ≤ k + 1 := by
      have := Nat.le_max_right (1 + numSpace literal.index) (literalSpace rest)
      change base + max _ _ ≤ _ at hk
      omega
    obtain ⟨tt, middle, ht, ho, hf⟩ := ih r hrest hv hs
    have hmEnv : ∀ i, middle (envRegisters i) = List.replicate (env i) true := by
      intro i
      rw [hf _ (he i).2
        (Ne.symm (register_ne_fin (by omega) (by have := (he i).1; omega)))
        (Ne.symm (register_ne_fin (by omega) (by have := (he i).1; omega)))]
      exact hv i
    have hmScratch : middle (register k 3) = [] := by
      rw [hf _ (by rw [register_val (by omega)] <;> omega)
        (register_ne (by omega) (by omega) (by omega))
        (register_ne (by omega) (by omega) (by omega))]
      exact hs
    have hnEnv : ∀ i, 5 ≤ (envRegisters i).val ∧
        (envRegisters i).val < base + 1 ∧ envRegisters i ≠ register k base := by
      intro i
      refine ⟨(he i).1, by have := (he i).2; omega, ?_⟩
      exact Ne.symm (register_ne_fin hbase (by have := (he i).2; omega))
    obtain ⟨nt, numeric, hn, hnval, hnframe⟩ := compileNum_correct literal.index
      envRegisters env (register k base) (base + 1) middle
        (by rw [register_val hbase] <;> omega) (by rw [register_val hbase] <;> omega)
        hnEnv (by
          have := Nat.le_max_left (1 + numSpace literal.index) (literalSpace rest)
          change base + max _ _ ≤ _ at hk
          omega) hmEnv hmScratch
    have hnScratch : numeric (register k 3) = [] :=
      (frame_scratch hnframe (by omega) (by rw [register_val hbase] <;> omega)
        (by omega)).trans hmScratch
    have hnOutput : numeric (register k 0) = middle (register k 0) :=
      hnframe _ (by rw [register_val (by omega)] <;> omega)
        (register_ne (by omega) hbase (by omega))
        (register_ne (by omega) (by omega) (by omega))
    have hp := Exec.prependLiteral (number := register k base) (output := register k 0)
      (scratch := register k 3) (sign := literal.positive)
      (register_ne hbase (by omega) (by omega))
      (register_ne hbase (by omega) (by omega))
      (register_ne (by omega) (by omega) (by omega)) hnScratch
    refine ⟨_, _, Exec.seq ht (Exec.seq hn hp), ?_, ?_⟩
    · simp [hnval, hnOutput, ho, LiteralExpr.eval, SAT.writeValues, List.append_assoc]
    · exact hf.trans ((hnframe.weaken (by omega)
        (Or.inr (by rw [register_val hbase] <;> exact Nat.le_refl _))).trans
          (Frame.set numeric _ (Or.inl rfl)))

theorem compile_clause_correct {n : Nat} (literals : List (LiteralExpr n)) :
    BodyCorrect (.clause literals) := by
  intro k envRegisters env base input r hb he hk hv hinput hs
  have hbase : base < k + 1 := by
    have := literalSpace_pos literals
    change base + literalSpace literals ≤ k + 1 at hk
    omega
  obtain ⟨lt, middle, hl, hlval, hlframe⟩ :=
    compileLiterals_correct literals envRegisters env base r hb he hk hv hs
  have hmScratch : middle (register k 3) = [] := by
    rw [hlframe _ (by rw [register_val (by omega)] <;> omega)
      (register_ne (by omega) (by omega) (by omega))
      (register_ne (by omega) (by omega) (by omega))]
    exact hs
  have hmCount : middle (register k 2) = r (register k 2) :=
    hlframe _ (by rw [register_val (by omega)] <;> omega)
      (register_ne (by omega) (by omega) (by omega))
      (register_ne (by omega) (by omega) (by omega))
  let counted := StackMachine.set middle (register k base) (List.replicate literals.length true)
  have hc : Exec (constant (register k base) literals.length) middle _ (true, counted) :=
    exec_constant _ _ _
  have hcScratch : counted (register k 3) = [] := by
    simp [counted, register_ne (by omega : 3 < k + 1) hbase (by omega), hmScratch]
  have hp := Exec.prependNat (number := register k base) (output := register k 0)
    (scratch := register k 3)
    (register_ne hbase (by omega) (by omega))
    (register_ne hbase (by omega) (by omega))
    (register_ne (by omega) (by omega) (by omega)) hcScratch
  refine ⟨_, _, Exec.seq hl (Exec.seq hc (Exec.seq hp (Exec.push (register k 2) true _))),
    ?_, ?_, ?_⟩
  · simp [counted, register_ne (by omega : 0 < k + 1) hbase (by omega),
      register_ne (by omega : 0 < k + 1) (by omega : 2 < k + 1) (by omega),
      hlval, SAT.writeValues, SAT.encodeClause, SAT.writeList, List.append_assoc]
  · simp [counted, register_ne (by omega : 2 < k + 1) hbase (by omega),
      register_ne (by omega : 2 < k + 1) (by omega : 0 < k + 1) (by omega), hmCount]
  · exact (hlframe.toBody (Nat.le_refl _) (Or.inl rfl)).trans
      ((BodyFrame.set middle _ (Or.inr (Or.inr (Or.inr (by rw [register_val hbase] <;> exact Nat.le_refl _))))).trans
        ((BodyFrame.set counted _ (Or.inl rfl)).trans
          (BodyFrame.set _ _ (Or.inr (Or.inl rfl)))))

end Complexity.StackTableauEmitterCompile
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackTableauLoopCorrect.lean` (module `CobhamLean.Vendor.Complexity.StackTableauLoopCorrect`). Core-only source: compatibility preamble. 7 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackTableauLoopCorrect.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Execution correctness for bounded emitter loops.  The machine visits the loop
indices in ascending order and prepends each result, giving precisely the
descending order in the emitter's denotational semantics.
-/

@[expose] public section

namespace Complexity.StackTableauEmitterCompile

open StackTableauEmitter
open StackTableauProgram (Command Exec)
open StackMachine (Registers)

def loopClauses {n : Nat} (body : ClauseProgram (n + 1)) (input : SAT.Word)
    (env : Env n) (first count : Nat) : SAT.CNF :=
  (List.range count).reverse.flatMap (fun j => body.emit input (extend (first + j) env))

theorem loopClauses_zero {n : Nat} (body : ClauseProgram (n + 1)) (input : SAT.Word)
    (env : Env n) (first : Nat) : loopClauses body input env first 0 = [] := rfl

theorem loopClauses_succ {n : Nat} (body : ClauseProgram (n + 1)) (input : SAT.Word)
    (env : Env n) (first count : Nat) :
    loopClauses body input env first (count + 1) =
      loopClauses body input env (first + 1) count ++ body.emit input (extend first env) := by
  simp [loopClauses, List.range_succ_eq_map, List.reverse_cons, ← List.map_reverse,
    List.flatMap_append, List.flatMap_map, Nat.add_comm, Nat.add_left_comm]

theorem BodyFrame.local {k base : Nat} {r s : Registers k} (h : BodyFrame base r s)
    (j : Fin (k + 1)) (hj : 5 ≤ j.val) (hb : j.val < base) : s j = r j := by
  exact h j hb (Ne.symm (register_ne_fin (by omega) (by omega)))
    (Ne.symm (register_ne_fin (by omega) (by omega)))
    (Ne.symm (register_ne_fin (by omega) (by omega)))

theorem compile_loop_correct {n : Nat} (body : ClauseProgram (n + 1))
    (hbody : BodyCorrect body) {k : Nat}
    (envRegisters : Fin n → Fin (k + 1)) (env : Env n) (base : Nat)
    (input : SAT.Word) (first count : Nat) (r : Registers k)
    (hb : 5 ≤ base)
    (he : ∀ i, 5 ≤ (envRegisters i).val ∧ (envRegisters i).val < base)
    (hk : base + 2 + programSpace body ≤ k + 1)
    (hv : ∀ i, r (envRegisters i) = List.replicate (env i) true)
    (hin : r (register k 1) = input) (hs : r (register k 3) = [])
    (hc : r (register k base) = List.replicate count true)
    (hi : r (register k (base + 1)) = List.replicate first true) :
    ∃ time out,
      Exec (.repeat (register k base)
        (.seq (compileBody (Fin.cases (register k (base + 1)) envRegisters) (base + 2) body)
          (.push (register k (base + 1)) true))) r time (true, out) ∧
      out (register k 0) = SAT.writeValues SAT.encodeClause (loopClauses body input env first count) ++ r (register k 0) ∧
      out (register k 2) = List.replicate (loopClauses body input env first count).length true ++ r (register k 2) ∧
      BodyFrame base r out := by
  have hbase : base < k + 1 := by omega
  have hnext : base + 1 < k + 1 := by omega
  have hsmall : 5 ≤ k + 1 := by omega
  have hbn : register k base ≠ register k (base + 1) := register_ne hbase hnext (by omega)
  have hb0 : register k base ≠ register k 0 := register_ne hbase (by omega) (by omega)
  have hb1 : register k base ≠ register k 1 := register_ne hbase (by omega) (by omega)
  have hb2 : register k base ≠ register k 2 := register_ne hbase (by omega) (by omega)
  have hb3 : register k base ≠ register k 3 := register_ne hbase (by omega) (by omega)
  have hn0 : register k (base + 1) ≠ register k 0 := register_ne hnext (by omega) (by omega)
  have hn1 : register k (base + 1) ≠ register k 1 := register_ne hnext (by omega) (by omega)
  have hn2 : register k (base + 1) ≠ register k 2 := register_ne hnext (by omega) (by omega)
  have hn3 : register k (base + 1) ≠ register k 3 := register_ne hnext (by omega) (by omega)
  induction count generalizing first r with
  | zero =>
      refine ⟨2, r, Exec.repeatDone hc, ?_, ?_, BodyFrame.refl base r⟩ <;>
        simp [loopClauses, SAT.writeValues]
  | succ count ih =>
      let popped := StackMachine.set r (register k base) (List.replicate count true)
      have popped_frame : BodyFrame base r popped :=
        BodyFrame.set r _ (Or.inr (Or.inr (Or.inr (by rw [register_val hbase] <;> omega))))
      have henv : ∀ i : Fin (n + 1), 5 ≤ (Fin.cases (register k (base + 1)) envRegisters i : Fin (k + 1)).val ∧
          (Fin.cases (register k (base + 1)) envRegisters i : Fin (k + 1)).val < base + 2 := by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cases_zero, register_val hnext]
          omega
        · simpa only [Fin.cases_succ] using
            And.intro (he j).1 (show (envRegisters j).val < base + 2 by have := (he j).2; omega)
      have hvalue : ∀ i : Fin (n + 1), popped (Fin.cases (register k (base + 1)) envRegisters i) =
          List.replicate (extend first env i) true := by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [extend, popped, Ne.symm hbn] using hi
        · simpa only [Fin.cases_succ, extend] using
            ((popped_frame.env envRegisters he hsmall j).trans (hv j))
      obtain ⟨t, middle, hex, hout, hcount, hframe⟩ :=
        hbody (Fin.cases (register k (base + 1)) envRegisters) (extend first env)
          (base + 2) input popped (by omega) henv hk hvalue
          ((popped_frame.input hb hsmall).trans hin)
          ((popped_frame.scratch hb hsmall).trans hs)
      let advanced := StackMachine.set middle (register k (base + 1))
        (true :: middle (register k (base + 1)))
      have advanced_frame : BodyFrame base middle advanced :=
        BodyFrame.set middle _ (Or.inr (Or.inr (Or.inr (by rw [register_val hnext] <;> omega))))
      have combined : BodyFrame base r advanced :=
        popped_frame.trans ((hframe.weaken (by omega)).trans advanced_frame)
      have hcounter : advanced (register k base) = List.replicate count true := by
        rw [show advanced (register k base) = middle (register k base) by simp [advanced, hbn]]
        rw [hframe.local (register k base) (by rw [register_val hbase] <;> omega)
          (by rw [register_val hbase] <;> omega)]
        simp [popped]
      have hindex : advanced (register k (base + 1)) = List.replicate (first + 1) true := by
        have hmid := hframe.local (register k (base + 1))
          (by rw [register_val hnext] <;> omega) (by rw [register_val hnext] <;> omega)
        simp [advanced, hmid, popped, Ne.symm hbn, hi, List.replicate_succ]
      obtain ⟨s, out, hrest, restout, restcount, restframe⟩ :=
        ih (first + 1) advanced
          (fun i => (combined.env envRegisters he hsmall i).trans (hv i))
          ((combined.input hb hsmall).trans hin)
          ((combined.scratch hb hsmall).trans hs) hcounter hindex
      refine ⟨t + 2 + s + 1, out,
        Exec.repeatNext (by simpa [List.replicate_succ] using hc)
          (Exec.seq hex (Exec.push (register k (base + 1)) true middle)) hrest,
        ?_, ?_, combined.trans restframe⟩
      · rw [restout, loopClauses_succ, writeValues_append]
        simp only [advanced, StackMachine.set_other _ (Ne.symm hn0), hout,
          popped, StackMachine.set_other _ (Ne.symm hb0), List.append_assoc]
      · rw [restcount, loopClauses_succ, List.length_append, ← List.replicate_append_replicate]
        simp only [advanced, StackMachine.set_other _ (Ne.symm hn2), hcount,
          popped, StackMachine.set_other _ (Ne.symm hb2), List.append_assoc]

theorem compile_forDown_correct {n : Nat} (bound : NumExpr n)
    (body : ClauseProgram (n + 1)) (hbody : BodyCorrect body) :
    BodyCorrect (.forDown bound body) := by
  intro k envRegisters env base input r hb he hk hv hin hs
  have hspace : base + (2 + max (numSpace bound) (programSpace body)) ≤ k + 1 := hk
  have hbase : base < k + 1 := by omega
  have hnext : base + 1 < k + 1 := by omega
  have hsmall : 5 ≤ k + 1 := by omega
  obtain ⟨t, middle, hnum, hval, _, hwork⟩ :=
    eval_work_num bound envRegisters env base base (base + 2) r hb (by omega) (by omega)
      he (by have := Nat.le_max_left (numSpace bound) (programSpace body); omega) hv hs
  let ready := StackMachine.set middle (register k (base + 1)) []
  have hready : WorkFrame base middle ready :=
    Frame.set middle [] (Or.inr (Or.inr (by rw [register_val hnext] <;> omega)))
  have hpre : WorkFrame base r ready := hwork.trans hready
  obtain ⟨s, out, hloop, hout, hcount, hframe⟩ :=
    compile_loop_correct body hbody envRegisters env base input 0 (bound.eval env) ready hb he
      (by have := Nat.le_max_right (numSpace bound) (programSpace body); omega)
      (fun i => ((work_toBody hpre).env envRegisters he hsmall i).trans (hv i))
      (((work_toBody hpre).input hb hsmall).trans hin)
      (((work_toBody hpre).scratch hb hsmall).trans hs)
      (by simpa [ready, register_ne hbase hnext (by omega)] using hval)
      (by simp [ready])
  refine ⟨t + ((middle (register k (base + 1))).length + 3 + s), out,
    Exec.seq hnum (Exec.seq (by
      simpa [ready] using exec_constant (register k (base + 1)) 0 middle) hloop), ?_, ?_,
    (work_toBody hpre).trans hframe⟩
  · simpa [ClauseProgram.emit, loopClauses, work_output hpre hb hsmall] using hout
  · simpa [ClauseProgram.emit, loopClauses, work_count hpre hb hsmall] using hcount

end Complexity.StackTableauEmitterCompile
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackTableauBranchCorrect.lean` (module `CobhamLean.Vendor.Complexity.StackTableauBranchCorrect`). Core-only source: compatibility preamble. 6 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackTableauBranchCorrect.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
@[expose] public section

namespace Complexity.StackTableauEmitterCompile

open StackTableauEmitter
open StackTableauProgram (Command Exec)
open StackMachine (Registers)

theorem compile_seq_correct {n : Nat} (first second : ClauseProgram n)
    (hf : BodyCorrect first) (hs : BodyCorrect second) : BodyCorrect (.seq first second) := by
  intro k er env base input r hb he hk hv hin hscratch
  have hsize : base + max (programSpace first) (programSpace second) ≤ k + 1 := hk
  have hk5 : 5 ≤ k + 1 := by omega
  obtain ⟨st, middle, sex, sout, scount, sframe⟩ := hs er env base input r hb he
    (by have := Nat.le_max_right (programSpace first) (programSpace second); omega) hv hin hscratch
  obtain ⟨ft, out, fex, fout, fcount, fframe⟩ := hf er env base input middle hb he
    (by have := Nat.le_max_left (programSpace first) (programSpace second); omega)
    (by intro i; rw [sframe.env er he hk5 i]; exact hv i)
    ((sframe.input hb hk5).trans hin) ((sframe.scratch hb hk5).trans hscratch)
  refine ⟨st + ft, out, Exec.seq sex fex, ?_, ?_, sframe.trans fframe⟩
  · simp [ClauseProgram.emit, writeValues_append, fout, sout, List.append_assoc]
  · simp [ClauseProgram.emit, fcount, scount, ← List.append_assoc]

/-- Apply a body correctness theorem after a numeric-only work phase. -/
theorem body_after_work {n k : Nat} (program : ClauseProgram n) (hp : BodyCorrect program)
    (er : Fin n → Fin (k + 1)) (env : Env n) (base next : Nat) (input : SAT.Word)
    (r middle : Registers k) (hb : 5 ≤ base) (hn : base ≤ next)
    (he : ∀ i, 5 ≤ (er i).val ∧ (er i).val < base)
    (hk : next + programSpace program ≤ k + 1)
    (hv : ∀ i, r (er i) = List.replicate (env i) true)
    (hin : r (register k 1) = input) (hs : r (register k 3) = [])
    (hf : WorkFrame base r middle) :
    ∃ time out, Exec (compileBody er next program) middle time (true, out) ∧
      out (register k 0) = SAT.writeValues SAT.encodeClause (program.emit input env) ++ r (register k 0) ∧
      out (register k 2) = List.replicate (program.emit input env).length true ++ r (register k 2) ∧
      BodyFrame base r out := by
  have hk5 : 5 ≤ k + 1 := by omega
  have hfb := work_toBody hf
  obtain ⟨time, out, hex, ho, hc, hframe⟩ := hp er env next input middle (by omega)
    (by intro i; exact ⟨(he i).1, by have := (he i).2; omega⟩) hk
    (by intro i; rw [hfb.env er he hk5 i]; exact hv i)
    ((hfb.input hb hk5).trans hin) ((hfb.scratch hb hk5).trans hs)
  refine ⟨time, out, hex, ?_, ?_, hfb.trans (hframe.weaken hn)⟩
  · rw [ho, work_output hf hb hk5]
  · rw [hc, work_count hf hb hk5]

theorem eval_work_pair {n k : Nat} (left right : NumExpr n)
    (er : Fin n → Fin (k + 1)) (env : Env n) (base : Nat) (r : Registers k)
    (hb : 5 ≤ base) (he : ∀ i, 5 ≤ (er i).val ∧ (er i).val < base)
    (hk : base + 2 + max (numSpace left) (numSpace right) ≤ k + 1)
    (hv : ∀ i, r (er i) = List.replicate (env i) true) (hs : r (register k 3) = []) :
    ∃ time out,
      Exec (.seq (compileNum er (register k base) (base + 2) left)
        (compileNum er (register k (base + 1)) (base + 2) right)) r time (true, out) ∧
      out (register k base) = List.replicate (left.eval env) true ∧
      out (register k (base + 1)) = List.replicate (right.eval env) true ∧ WorkFrame base r out := by
  have hk5 : 5 ≤ k + 1 := by omega
  have hbase : base < k + 1 := by omega
  have hbase' : base + 1 < k + 1 := by omega
  obtain ⟨lt, middle, lex, lval, _, lf⟩ := eval_work_num left er env base base (base + 2) r
    hb (by omega) (by omega) he
    (by have := Nat.le_max_left (numSpace left) (numSpace right); omega) hv hs
  have lfb := work_toBody lf
  obtain ⟨rt, out, rex, rval, rnum, rf⟩ := eval_work_num right er env base (base + 1) (base + 2) middle
    hb (by omega) (by omega) he
    (by have := Nat.le_max_right (numSpace left) (numSpace right); omega)
    (by intro i; rw [lfb.env er he hk5 i]; exact hv i)
    ((lfb.scratch hb hk5).trans hs)
  refine ⟨lt + rt, out, Exec.seq lex rex, ?_, rval, lf.trans rf⟩
  rw [rnum (register k base) (by rw [register_val hbase] <;> omega)
    (register_ne hbase hbase' (by omega)) (register_ne hbase (by omega) (by omega))]
  exact lval

theorem compile_ifLe_correct {n : Nat} (left right : NumExpr n) (yes no : ClauseProgram n)
    (hy : BodyCorrect yes) (hn : BodyCorrect no) : BodyCorrect (.ifLe left right yes no) := by
  intro k er env base input r hb he hk hv hin hs
  have hsize : base + (2 + max (max (numSpace left) (numSpace right))
      (max (programSpace yes) (programSpace no))) ≤ k + 1 := hk
  have hspaceNum := Nat.le_max_left (max (numSpace left) (numSpace right))
    (max (programSpace yes) (programSpace no))
  have hspaceBody := Nat.le_max_right (max (numSpace left) (numSpace right))
    (max (programSpace yes) (programSpace no))
  have hyes : base + 2 + programSpace yes ≤ k + 1 := by
    have := Nat.le_max_left (programSpace yes) (programSpace no); omega
  have hno : base + 2 + programSpace no ≤ k + 1 := by
    have := Nat.le_max_right (programSpace yes) (programSpace no); omega
  have hbase : base < k + 1 := by omega
  have hbase' : base + 1 < k + 1 := by omega
  have hrightleft : register k (base + 1) ≠ register k base := register_ne hbase' hbase (by omega)
  obtain ⟨nt, nums, nex, lval, rval, nf⟩ := eval_work_pair left right er env base r hb he
    (by omega) hv hs
  let compared := StackMachine.set (StackMachine.set nums (register k (base + 1)) [])
    (register k base) ((nums (register k base)).drop (right.eval env))
  have compareExec : Exec (subtractCounter (register k (base + 1)) (register k base)) nums
      (3 * right.eval env + 2) (true, compared) :=
    exec_subtractCounter _ _ hrightleft _ nums rval
  have compareFrame : WorkFrame base nums compared :=
    (Frame.set nums [] (Or.inr (Or.inr (by rw [register_val hbase'] <;> omega)))).trans
      (Frame.set _ _ (Or.inr (Or.inr (by rw [register_val hbase] <;> omega))))
  have fullFrame := nf.trans compareFrame
  have comparedValue : compared (register k base) =
      List.replicate (left.eval env - right.eval env) true := by
    simp [compared, lval]
  by_cases hle : left.eval env ≤ right.eval env
  · obtain ⟨bt, out, bex, bo, bc, bf⟩ := body_after_work yes hy er env base (base + 2) input
      r compared hb (by omega) he hyes hv hin hs fullFrame
    have hnil : compared (register k base) = [] := by rw [comparedValue]; simp [Nat.sub_eq_zero_of_le hle]
    have hbranch := Exec.branchEmpty (zero := compileBody er (base + 2) no)
      (one := compileBody er (base + 2) no) hnil bex
    refine ⟨_, out, exec_seq_assoc nex (Exec.seq compareExec hbranch), ?_, ?_, bf⟩
    · simpa [ClauseProgram.emit, hle] using bo
    · simpa [ClauseProgram.emit, hle] using bc
  · obtain ⟨bt, out, bex, bo, bc, bf⟩ := body_after_work no hn er env base (base + 2) input
      r compared hb (by omega) he hno hv hin hs fullFrame
    have hpos : 0 < left.eval env - right.eval env := by omega
    have hcons : compared (register k base) = true ::
        List.replicate (left.eval env - right.eval env - 1) true := by
      rw [comparedValue]
      have hsucc : left.eval env - right.eval env = (left.eval env - right.eval env - 1) + 1 := by omega
      rw [hsucc, List.replicate_succ]
      congr 1
    have hbranch := Exec.branchOne (empty := compileBody er (base + 2) yes)
      (zero := compileBody er (base + 2) no) hcons bex
    refine ⟨_, out, exec_seq_assoc nex (Exec.seq compareExec hbranch), ?_, ?_, bf⟩
    · simpa [ClauseProgram.emit, hle] using bo
    · simpa [ClauseProgram.emit, hle] using bc

theorem compile_ifInput_correct {n : Nat} (index : NumExpr n)
    (empty zero one : ClauseProgram n) (hemp : BodyCorrect empty)
    (hz : BodyCorrect zero) (ho : BodyCorrect one) : BodyCorrect (.ifInput index empty zero one) := by
  intro k er env base input r hb he hk hv hin hs
  have hsize : base + (2 + max (numSpace index)
      (max (programSpace empty) (max (programSpace zero) (programSpace one)))) ≤ k + 1 := hk
  have hspaceNum := Nat.le_max_left (numSpace index)
    (max (programSpace empty) (max (programSpace zero) (programSpace one)))
  have hspaceBody := Nat.le_max_right (numSpace index)
    (max (programSpace empty) (max (programSpace zero) (programSpace one)))
  have hempty : base + 2 + programSpace empty ≤ k + 1 := by
    have := Nat.le_max_left (programSpace empty) (max (programSpace zero) (programSpace one)); omega
  have hzero : base + 2 + programSpace zero ≤ k + 1 := by
    have := Nat.le_max_right (programSpace empty) (max (programSpace zero) (programSpace one))
    have := Nat.le_max_left (programSpace zero) (programSpace one); omega
  have hone : base + 2 + programSpace one ≤ k + 1 := by
    have := Nat.le_max_right (programSpace empty) (max (programSpace zero) (programSpace one))
    have := Nat.le_max_right (programSpace zero) (programSpace one); omega
  have hk5 : 5 ≤ k + 1 := by omega
  have hbase : base < k + 1 := by omega
  have hbase' : base + 1 < k + 1 := by omega
  have hnextbase : register k (base + 1) ≠ register k base := register_ne hbase' hbase (by omega)
  obtain ⟨nt, nums, nex, nval, _, nf⟩ := eval_work_num index er env base base (base + 2) r
    hb (by omega) (by omega) he (by omega) hv hs
  let copied := StackMachine.set nums (register k (base + 1)) (nums (register k 1))
  have copyExec : Exec (.copy (register k 1) (register k (base + 1)) (register k 3)) nums
      _ (true, copied) := Exec.copy
    (register_ne (by omega) hbase' (by omega))
    (register_ne (by omega) (by omega) (by omega))
    (register_ne hbase' (by omega) (by omega))
    (((work_toBody nf).scratch hb hk5).trans hs)
  have copyFrame : WorkFrame base nums copied :=
    Frame.set nums _ (Or.inr (Or.inr (by rw [register_val hbase'] <;> omega)))
  have copyCount : copied (register k base) = List.replicate (index.eval env) true := by
    simp [copied, Ne.symm hnextbase, nval]
  let inspected := StackMachine.set (StackMachine.set copied (register k base) [])
    (register k (base + 1)) ((copied (register k (base + 1))).drop (index.eval env))
  have inspectExec : Exec (subtractCounter (register k base) (register k (base + 1))) copied
      (3 * index.eval env + 2) (true, inspected) :=
    exec_subtractCounter _ _ (Ne.symm hnextbase) _ copied copyCount
  have inspectFrame : WorkFrame base copied inspected :=
    (Frame.set copied [] (Or.inr (Or.inr (by rw [register_val hbase] <;> omega)))).trans
      (Frame.set _ _ (Or.inr (Or.inr (by rw [register_val hbase'] <;> omega))))
  have fullFrame := nf.trans (copyFrame.trans inspectFrame)
  have inspectedValue : inspected (register k (base + 1)) = input.drop (index.eval env) := by
    simp [inspected, copied, (work_toBody nf).input hb hk5, hin]
  cases hdrop : input.drop (index.eval env) with
  | nil =>
      have hget : input[index.eval env]? = none := by
        rw [← List.head?_drop, hdrop]; rfl
      obtain ⟨bt, out, bex, bo, bc, bf⟩ := body_after_work empty hemp er env base (base + 2) input
        r inspected hb (by omega) he hempty hv hin hs fullFrame
      have hbranch := Exec.branchEmpty (zero := compileBody er (base + 2) zero)
        (one := compileBody er (base + 2) one) (inspectedValue.trans hdrop) bex
      refine ⟨_, out, Exec.seq nex (Exec.seq copyExec (Exec.seq inspectExec hbranch)), ?_, ?_, bf⟩
      · simpa [ClauseProgram.emit, hget] using bo
      · simpa [ClauseProgram.emit, hget] using bc
  | cons bit tail =>
      cases bit with
      | false =>
          have hget : input[index.eval env]? = some false := by
            rw [← List.head?_drop, hdrop]; rfl
          obtain ⟨bt, out, bex, bo, bc, bf⟩ := body_after_work zero hz er env base (base + 2) input
            r inspected hb (by omega) he hzero hv hin hs fullFrame
          have hbranch := Exec.branchZero (empty := compileBody er (base + 2) empty)
            (one := compileBody er (base + 2) one) (inspectedValue.trans hdrop) bex
          refine ⟨_, out, Exec.seq nex (Exec.seq copyExec (Exec.seq inspectExec hbranch)), ?_, ?_, bf⟩
          · simpa [ClauseProgram.emit, hget] using bo
          · simpa [ClauseProgram.emit, hget] using bc
      | true =>
          have hget : input[index.eval env]? = some true := by
            rw [← List.head?_drop, hdrop]; rfl
          obtain ⟨bt, out, bex, bo, bc, bf⟩ := body_after_work one ho er env base (base + 2) input
            r inspected hb (by omega) he hone hv hin hs fullFrame
          have hbranch := Exec.branchOne (empty := compileBody er (base + 2) empty)
            (zero := compileBody er (base + 2) zero) (inspectedValue.trans hdrop) bex
          refine ⟨_, out, Exec.seq nex (Exec.seq copyExec (Exec.seq inspectExec hbranch)), ?_, ?_, bf⟩
          · simpa [ClauseProgram.emit, hget] using bo
          · simpa [ClauseProgram.emit, hget] using bc

end Complexity.StackTableauEmitterCompile
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackTableauEmitterCorrect.lean` (module `CobhamLean.Vendor.Complexity.StackTableauEmitterCorrect`). Core-only source: compatibility preamble. 1 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackTableauEmitterCorrect.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
@[expose] public section

namespace Complexity.StackTableauEmitterCompile

open StackTableauEmitter
open StackTableauProgram (Command Exec)
open StackMachine (Registers)

/-- Structural soundness of every clause-emitter program. -/
theorem compileBody_correct {n : Nat} (program : ClauseProgram n) : BodyCorrect program := by
  induction program with
  | clause literals => exact compile_clause_correct literals
  | seq first second ihf ihs => exact compile_seq_correct first second ihf ihs
  | forDown bound body ih => exact compile_forDown_correct bound body ih
  | ifLe left right yes no ihy ihn => exact compile_ifLe_correct left right yes no ihy ihn
  | ifInput index empty zero one ihe ihz iho => exact compile_ifInput_correct index empty zero one ihe ihz iho

/-- Actual elementary-stack executions determine a unique result, even with
different successful fuel bounds. -/
theorem exec_result_unique {k : Nat} {p : Command k} {r : Registers k}
    {t s : Nat} {result result'} (h : Exec p r t result) (h' : Exec p r s result') :
    result = result' :=
  StackMachine.run_deterministic (StackTableauProgram.machine p)
    ⟨(StackTableauProgram.machine p).start, r⟩ h.machine_run h'.machine_run

/-- The concrete compiler terminates and serializes precisely the emitter's
CNF. This theorem establishes semantics; the later cost theorem bounds fuel. -/
theorem machine_correct (program : ClauseProgram 1) (input : SAT.Word) :
    ∃ time out, StackMachine.runInput (machine program) time input = some (true, out) ∧
      out 0 = SAT.encode (program.emit input (fun _ => input.length)) := by
  let k := 6 + programSpace program
  let r : Registers k := fun j => if j = 0 then input else []
  have hk : 6 ≤ k := by dsimp [k]; omega
  have h01 : register k 0 ≠ register k 1 := register_ne (by omega) (by omega) (by omega)
  have h03 : register k 0 ≠ register k 3 := register_ne (by omega) (by omega) (by omega)
  have h13 : register k 1 ≠ register k 3 := register_ne (by omega) (by omega) (by omega)
  have h15 : register k 1 ≠ register k 5 := register_ne (by omega) (by omega) (by omega)
  have h53 : register k 5 ≠ register k 3 := register_ne (by omega) (by omega) (by omega)
  have hz : register k 0 = 0 := by apply Fin.ext; exact register_val (by omega)
  have hval {a : Nat} (ha : a < k + 1) : (register k a).val = a := register_val ha
  have hr {a : Nat} (ha : a < k + 1) : r (register k a) = if a = 0 then input else [] := by
    simp only [r]
    congr 1
    apply propext
    constructor
    · intro h; have := congrArg Fin.val h; simpa [hval ha] using this
    · intro h; subst a; exact hz
  let copied := StackMachine.set r (register k 1) (r (register k 0))
  have hc : Exec (.copy (register k 0) (register k 1) (register k 3)) r _ (true, copied) :=
    Exec.copy h01 h03 h13 (by rw [hr (by omega)]; rfl)
  let cleared := StackMachine.set copied (register k 0) []
  have hclear : Exec (.clear (register k 0)) copied _ (true, cleared) := Exec.clear _ _
  have hsc : cleared (register k 3) = [] := by
    simp [cleared, copied, Ne.symm h03, Ne.symm h13, hr (a := 3) (by omega)]
  let ready := StackMachine.set cleared (register k 5) (List.replicate (cleared (register k 1)).length true)
  have hlen : Exec (.length (register k 1) (register k 5) (register k 3)) cleared _ (true, ready) :=
    Exec.length h15 h13 h53 hsc
  have hinput : ready (register k 1) = input := by
    simp [ready, cleared, copied, h15, Ne.symm h01, hr (a := 0) (by omega)]
  have henv : ∀ i : Fin 1, ready ((fun _ => register k 5) i) = List.replicate input.length true := by
    intro i
    simp [ready, cleared, copied, Ne.symm h01, hr (a := 0) (by omega)]
  have hsready : ready (register k 3) = [] := by simp [ready, Ne.symm h53, hsc]
  have houtready : ready (register k 0) = [] := by
    simp [ready, cleared, register_ne (k := k) (a := 0) (b := 5) (by omega) (by omega) (by omega)]
  have hcountready : ready (register k 2) = [] := by
    simp [ready, cleared, copied,
      register_ne (k := k) (a := 2) (b := 5) (by omega) (by omega) (by omega),
      register_ne (k := k) (a := 2) (b := 0) (by omega) (by omega) (by omega),
      register_ne (k := k) (a := 2) (b := 1) (by omega) (by omega) (by omega), hr (a := 2) (by omega)]
  obtain ⟨bt, bodyout, bex, bo, bc, bf⟩ := compileBody_correct program (fun _ => register k 5)
    (fun _ => input.length) 6 input ready (by omega)
    (by intro i; rw [register_val (by omega)] <;> omega) (by dsimp [k]; omega) henv hinput hsready
  have hbsc : bodyout (register k 3) = [] := (bf.scratch (by omega) (by omega)).trans hsready
  have header := Exec.prependNat
    (register_ne (k := k) (a := 2) (b := 0) (by omega) (by omega) (by omega))
    (register_ne (k := k) (a := 2) (b := 3) (by omega) (by omega) (by omega)) h03 hbsc
  have hex := Exec.seq hc (Exec.seq hclear (Exec.seq hlen (Exec.seq bex header)))
  refine ⟨_, _, hex.machine_run, ?_⟩
  change StackMachine.set bodyout (register k 0)
    (SAT.writeNat (bodyout (register k 2)).length ++ bodyout (register k 0)) (0 : Fin (k + 1)) = _
  rw [← hz]
  simp only [StackMachine.set_same]
  rw [bc, bo, hcountready, houtready]
  simp [SAT.encode, SAT.writeList]

end Complexity.StackTableauEmitterCompile
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackTableauNumBounds.lean` (module `CobhamLean.Vendor.Complexity.StackTableauNumBounds`). Core-only source: compatibility preamble. 9 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackTableauNumBounds.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Quantitative execution of numeric expressions. Output bytes and the emitted
clause counter are excluded from the work capacity: arithmetic never reads
those registers. Every bound counts the actual stack macro instructions.
-/

@[expose] public section

namespace Complexity.StackTableauEmitterCompile

open StackTableauEmitter
open StackTableauProgram (Command Exec)
open StackMachine (Registers)

set_option backward.isDefEq.respectTransparency false

def WorkBound {k : Nat} (r : Registers k) (capacity : Nat) : Prop :=
  ∀ j, j.val ≠ 0 → j.val ≠ 2 → (r j).length ≤ capacity

theorem WorkBound.set {k C : Nat} {r : Registers k} (h : WorkBound r C)
    (j : Fin (k + 1)) (xs : List Bool) (hx : xs.length ≤ C) :
    WorkBound (StackMachine.set r j xs) C := by
  intro a h0 h2
  by_cases ha : a = j
  · subst a; simpa using hx
  · simpa [StackMachine.set, ha] using h a h0 h2

theorem WorkBound.set_output {k C : Nat} {r : Registers k} (h : WorkBound r C)
    (j : Fin (k + 1)) (xs : List Bool) (hj : j.val = 0 ∨ j.val = 2) :
    WorkBound (StackMachine.set r j xs) C := by
  intro a h0 h2
  have ha : a ≠ j := by intro heq; subst a; rcases hj with hj | hj <;> contradiction
  simpa [StackMachine.set, ha] using h a h0 h2

theorem WorkBound.register {k C index : Nat} {r : Registers k} (h : WorkBound r C)
    (hi : index < k + 1) (h0 : index ≠ 0) (h2 : index ≠ 2) :
    (r (register k index)).length ≤ C :=
  h _ (by simpa only [register_val hi]) (by simpa only [register_val hi])

/-- Every intermediate arithmetic result, not just the final value, fits. -/
def NumFits {n : Nat} : NumExpr n → Env n → Nat → Prop
  | .var i, env, C => env i ≤ C
  | .const value, _, C => value ≤ C
  | .pred value, env, C => NumFits value env C
  | .add left right, env, C =>
      NumFits left env C ∧ NumFits right env C ∧ left.eval env + right.eval env ≤ C
  | .mul left right, env, C =>
      NumFits left env C ∧ NumFits right env C ∧ left.eval env * right.eval env ≤ C
  | .sub left right, env, C => NumFits left env C ∧ NumFits right env C

theorem NumFits.value {n C : Nat} {e : NumExpr n} {env : Env n} (h : NumFits e env C) :
    e.eval env ≤ C := by
  induction e with
  | var i => exact h
  | const v => exact h
  | pred e ih => have he := ih h; simp only [NumExpr.eval]; omega
  | add a b _ _ => exact h.2.2
  | mul a b _ _ => exact h.2.2
  | sub a b ih _ => have ha := ih h.1; simp only [NumExpr.eval]; omega

def numNodes {n : Nat} : NumExpr n → Nat
  | .var _ | .const _ => 1
  | .pred e => numNodes e + 1
  | .add a b | .mul a b | .sub a b => numNodes a + numNodes b + 1

def numUnit (C : Nat) : Nat := 20 * (C + 1) ^ 2

def numCost {n : Nat} (e : NumExpr n) (C : Nat) : Nat := numNodes e * numUnit C

theorem numUnit_linear (C : Nat) : 20 * C + 20 ≤ numUnit C := by
  have hp : C + 1 ≤ (C + 1) ^ 2 := Nat.le_pow (by decide)
  have h := Nat.mul_le_mul_left 20 hp
  simpa [numUnit, Nat.mul_add] using h

theorem numUnit_multiply (C : Nat) : 2 * C + 5 * C + C * (5 * C + 5) + 10 ≤ numUnit C := by
  simp only [numUnit, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul,
    Nat.mul_one, Nat.one_mul]
  have hm : C * (5 * C) = 5 * (C * C) := Nat.mul_left_comm C 5 C
  rw [hm]
  omega

/-- A syntax-dependent bound on all intermediate values, as a polynomial in
one common bound on the lexical environment. -/
def numBound {n : Nat} : NumExpr n → Nat → Nat
  | .var _, V => V
  | .const v, _ => v
  | .pred e, V => numBound e V
  | .add a b, V => numBound a V + numBound b V
  | .sub a b, V => numBound a V + numBound b V
  | .mul a b, V => (numBound a V + 1) * (numBound b V + 1)

theorem polynomialBound_numBound {n : Nat} (e : NumExpr n) : PolynomialBound (numBound e) := by
  induction e with
  | var i => exact PolynomialBound.identity
  | const v => exact PolynomialBound.constant v
  | pred e ih => exact ih
  | add a b ih jh => exact ih.add jh
  | sub a b ih jh => exact ih.add jh
  | mul a b ih jh => exact (ih.add (PolynomialBound.constant 1)).mul (jh.add (PolynomialBound.constant 1))

theorem polynomialBound_numCost {n : Nat} (e : NumExpr n) {capacity : Nat → Nat}
    (h : PolynomialBound capacity) : PolynomialBound (fun N => numCost e (capacity N)) :=
  (PolynomialBound.constant (numNodes e)).mul
    ((PolynomialBound.constant 20).mul ((h.add (PolynomialBound.constant 1)).pow 2))

theorem numFits_of_bound {n : Nat} (e : NumExpr n) (env : Env n) (V C : Nat)
    (he : ∀ i, env i ≤ V) (hC : numBound e V ≤ C) : NumFits e env C := by
  induction e generalizing C with
  | var i => exact Nat.le_trans (he i) hC
  | const v => exact hC
  | pred e ih => exact ih C hC
  | add a b ih jh =>
    have ha : numBound a V ≤ C := by change numBound a V + numBound b V ≤ C at hC; omega
    have hb : numBound b V ≤ C := by change numBound a V + numBound b V ≤ C at hC; omega
    have hva := (ih (numBound a V) (Nat.le_refl _)).value
    have hvb := (jh (numBound b V) (Nat.le_refl _)).value
    exact ⟨ih C ha, jh C hb, Nat.le_trans (Nat.add_le_add hva hvb) hC⟩
  | sub a b ih jh =>
    exact ⟨ih C (by change numBound a V + numBound b V ≤ C at hC; omega),
      jh C (by change numBound a V + numBound b V ≤ C at hC; omega)⟩
  | mul a b ih jh =>
    have hab : numBound a V * numBound b V + numBound a V + numBound b V + 1 ≤ C := by
      simpa [numBound, Nat.add_mul, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hC
    have ha : numBound a V ≤ C := by omega
    have hb : numBound b V ≤ C := by omega
    have hva := (ih (numBound a V) (Nat.le_refl _)).value
    have hvb := (jh (numBound b V) (Nat.le_refl _)).value
    exact ⟨ih C ha, jh C hb, Nat.le_trans (Nat.mul_le_mul hva hvb) (by omega)⟩

def NumBounded {n : Nat} (expression : NumExpr n) : Prop :=
  ∀ {k : Nat} (envRegisters : Fin n → Fin (k + 1)) (env : Env n)
    (dst : Fin (k + 1)) (base : Nat) (r : Registers k),
    5 ≤ dst.val → dst.val < base →
    (∀ i, 5 ≤ (envRegisters i).val ∧ (envRegisters i).val < base ∧ envRegisters i ≠ dst) →
    base + numSpace expression ≤ k + 1 →
    (∀ i, r (envRegisters i) = List.replicate (env i) true) →
    r (register k 3) = [] →
    ∀ C : Nat, NumFits expression env C → WorkBound r C →
    ∃ time out, Exec (compileNum envRegisters dst base expression) r time (true, out) ∧
      out dst = List.replicate (expression.eval env) true ∧ Frame base dst r out ∧
      time ≤ numCost expression C ∧ WorkBound out C

/-- Both operands are evaluated into disjoint fresh registers. -/
theorem eval_operands_bounded {n : Nat} (left right : NumExpr n)
    (hl : NumBounded left) (hr : NumBounded right)
    {k : Nat} (envRegisters : Fin n → Fin (k + 1)) (env : Env n)
    (dst : Fin (k + 1)) (base : Nat) (r : Registers k)
    (hd : 5 ≤ dst.val) (hdb : dst.val < base)
    (he : ∀ i, 5 ≤ (envRegisters i).val ∧ (envRegisters i).val < base ∧ envRegisters i ≠ dst)
    (hk : base + (2 + max (numSpace left) (numSpace right)) ≤ k + 1)
    (hv : ∀ i, r (envRegisters i) = List.replicate (env i) true)
    (hs : r (register k 3) = []) (C : Nat)
    (hfits : NumFits left env C ∧ NumFits right env C) (hw : WorkBound r C) :
    ∃ time out,
      Exec (.seq (compileNum envRegisters (register k base) (base + 2) left)
        (compileNum envRegisters (register k (base + 1)) (base + 2) right)) r time (true, out) ∧
      out (register k base) = List.replicate (left.eval env) true ∧
      out (register k (base + 1)) = List.replicate (right.eval env) true ∧
      out (register k 3) = [] ∧ Frame base dst r out ∧
      time ≤ numCost left C + numCost right C ∧ WorkBound out C := by
  have hb : 5 ≤ base := by omega
  have hbase : base < k + 1 := by omega
  have hbase' : base + 1 < k + 1 := by omega
  have ht : 5 ≤ k + 1 := by omega
  have henvLeft : ∀ i, 5 ≤ (envRegisters i).val ∧
      (envRegisters i).val < base + 2 ∧ envRegisters i ≠ register k base := by
    intro i
    rcases he i with ⟨hi, hib, _⟩
    refine ⟨hi, by omega, ?_⟩
    intro heq
    have heq' := congrArg Fin.val heq
    rw [register_val hbase] at heq'
    omega
  obtain ⟨ltime, middle, lexec, lval, lframe, lbound, lwork⟩ :=
    hl envRegisters env (register k base) (base + 2) r
      (by rw [register_val hbase] <;> omega) (by rw [register_val hbase] <;> omega)
      henvLeft (by have := Nat.le_max_left (numSpace left) (numSpace right); omega) hv hs C hfits.1 hw
  have hs' : middle (register k 3) = [] :=
    (frame_scratch lframe (by omega) (by rw [register_val hbase] <;> omega) ht).trans hs
  have hv' : ∀ i, middle (envRegisters i) = List.replicate (env i) true := by
    intro i
    rw [lframe (envRegisters i) (henvLeft i).2.1 (henvLeft i).2.2]
    · exact hv i
    · intro heq
      have heq' := congrArg Fin.val heq
      rw [register_val (by omega)] at heq'
      have := (he i).1
      omega
  have henvRight : ∀ i, 5 ≤ (envRegisters i).val ∧
      (envRegisters i).val < base + 2 ∧ envRegisters i ≠ register k (base + 1) := by
    intro i
    rcases he i with ⟨hi, hib, _⟩
    refine ⟨hi, by omega, ?_⟩
    intro heq
    have heq' := congrArg Fin.val heq
    rw [register_val hbase'] at heq'
    omega
  obtain ⟨rtime, out, rexec, rval, rframe, rbound, rwork⟩ :=
    hr envRegisters env (register k (base + 1)) (base + 2) middle
      (by rw [register_val hbase'] <;> omega) (by rw [register_val hbase'] <;> omega)
      henvRight (by have := Nat.le_max_right (numSpace left) (numSpace right); omega) hv' hs' C hfits.2 lwork
  refine ⟨ltime + rtime, out, Exec.seq lexec rexec, ?_, rval, ?_, ?_, Nat.add_le_add lbound rbound, rwork⟩
  · rw [rframe (register k base) (by rw [register_val hbase] <;> omega)
      (register_ne hbase hbase' (by omega)) (register_ne hbase (by omega) (by omega))]
    exact lval
  · exact (frame_scratch rframe (by omega) (by rw [register_val hbase'] <;> omega) ht).trans hs'
  · exact (lframe.weaken (by omega) (Or.inr (by rw [register_val hbase] <;> omega))).trans
      (rframe.weaken (by omega) (Or.inr (by rw [register_val hbase'] <;> omega)))


theorem compileNum_bounded {n : Nat} (expression : NumExpr n) : NumBounded expression := by
  induction expression with
  | var index =>
      intro k envRegisters env dst base r hd hdb he hk hv hs C hfits hw
      have hdt : dst ≠ register k 3 := Ne.symm (register_ne_fin (by omega) (by omega))
      have hit : envRegisters index ≠ register k 3 := by
        apply Ne.symm (register_ne_fin (by omega) _)
        have := (he index).1
        omega
      refine ⟨_, _, Exec.copy (he index).2.2 hit hdt hs, ?_, ?_, ?_, ?_⟩
      · simpa [NumExpr.eval] using hv index
      · exact Frame.set r _ (Or.inl rfl)
      · have hdlen := hw dst (by omega) (by omega)
        have hslen : (r (envRegisters index)).length ≤ C := by
          rw [hv index]; simpa [NumFits] using hfits
        have hu := numUnit_linear C
        simp only [numCost, numNodes, Nat.one_mul]
        omega
      · apply hw.set
        rw [hv index]; simpa [NumFits] using hfits
  | const value =>
      intro k envRegisters env dst base r hd hdb he hk hv hs C hfits hw
      refine ⟨_, _, exec_constant dst value r, ?_, ?_, ?_, ?_⟩
      · simp [NumExpr.eval]
      · exact Frame.set r _ (Or.inl rfl)
      · have hdlen := hw dst (by omega) (by omega)
        have hu := numUnit_linear C
        change value ≤ C at hfits
        simp only [numCost, numNodes, Nat.one_mul]
        omega
      · apply hw.set
        simpa [NumFits] using hfits
  | pred value ih =>
      intro k envRegisters env dst base r hd hdb he hk hv hs C hfits hw
      obtain ⟨t, middle, hex, hval, hframe, ht, hm⟩ := ih envRegisters env dst base r hd hdb he hk hv hs C hfits hw
      refine ⟨_, _, Exec.seq hex (Exec.pop dst middle), ?_, ?_, ?_, ?_⟩
      · simp [NumExpr.eval, hval]
      · exact hframe.trans (Frame.set middle _ (Or.inl rfl))
      · have hu := numUnit_linear C
        simp only [numCost, numNodes, Nat.add_mul, Nat.one_mul] at ht ⊢
        omega
      · apply hm.set
        have hh := hm dst (by omega) (by omega)
        simpa only [List.length_tail] using Nat.le_trans (Nat.sub_le _ 1) hh
  | add left right ihl ihr =>
      intro k envRegisters env dst base r hd hdb he hk hv hs C hfits hw
      obtain ⟨t, middle, hex, hl, hr, hscratch, hf, ht, hwk⟩ :=
        eval_operands_bounded left right ihl ihr envRegisters env dst base r hd hdb he hk hv hs C ⟨hfits.1, hfits.2.1⟩ hw
      have hleft : base < k + 1 := by change base + (2 + _) ≤ k + 1 at hk; omega
      have hright : base + 1 < k + 1 := by change base + (2 + _) ≤ k + 1 at hk; omega
      have hld : register k base ≠ dst := register_ne_fin hleft (by omega)
      have hrd : register k (base + 1) ≠ dst := register_ne_fin hright (by omega)
      have hls : register k base ≠ register k 3 := register_ne hleft (by omega) (by omega)
      have hrs : register k (base + 1) ≠ register k 3 := register_ne hright (by omega) (by omega)
      have hds : dst ≠ register k 3 := Ne.symm (register_ne_fin (by omega) (by omega))
      let copied := StackMachine.set middle dst (middle (register k base))
      have hcopy : Exec (.copy (register k base) dst (register k 3)) middle _ (true, copied) :=
        Exec.copy hld hls hds hscratch
      have hsc : copied (register k 3) = [] := by simp [copied, Ne.symm hds, hscratch]
      have hadd := Exec.add hrd hrs hds hsc
      refine ⟨_, _, exec_seq_assoc hex (Exec.seq hcopy hadd), ?_, ?_, ?_, ?_⟩
      · simp [copied, hrd, hr, hl, NumExpr.eval, Nat.add_comm]
      · exact hf.trans ((Frame.set middle _ (Or.inl rfl)).trans
          (Frame.set copied _ (Or.inl rfl)))
      · have hdlen := hwk dst (by omega) (by omega)
        have hlfit := hfits.1.value
        have hrfit := hfits.2.1.value
        have hu := numUnit_linear C
        simp only [numCost, numNodes, Nat.add_mul, Nat.one_mul] at ht ⊢
        simp only [copied, StackMachine.set_other _ hrd, hl, hr, List.length_replicate]
        omega
      · have hcopied : WorkBound copied C := hwk.set _ _ (by
          rw [hl]; simpa using hfits.1.value)
        apply hcopied.set
        simp only [copied, StackMachine.set_same, StackMachine.set_other _ hrd,
          hl, hr, List.length_append, List.length_replicate]
        have hh := hfits.2.2
        omega
  | mul left right ihl ihr =>
      intro k envRegisters env dst base r hd hdb he hk hv hs C hfits hw
      obtain ⟨t, middle, hex, hl, hr, hscratch, hf, ht, hwk⟩ :=
        eval_operands_bounded left right ihl ihr envRegisters env dst base r hd hdb he hk hv hs C ⟨hfits.1, hfits.2.1⟩ hw
      have hleft : base < k + 1 := by change base + (2 + _) ≤ k + 1 at hk; omega
      have hright : base + 1 < k + 1 := by change base + (2 + _) ≤ k + 1 at hk; omega
      have hld : register k base ≠ dst := register_ne_fin hleft (by omega)
      have hrd : register k (base + 1) ≠ dst := register_ne_fin hright (by omega)
      have hls : register k base ≠ register k 3 := register_ne hleft (by omega) (by omega)
      have hrs : register k (base + 1) ≠ register k 3 := register_ne hright (by omega) (by omega)
      have hds : dst ≠ register k 3 := Ne.symm (register_ne_fin (by omega) (by omega))
      have hcl : register k 4 ≠ register k base := register_ne (by omega) hleft (by omega)
      have hcd : register k 4 ≠ dst := register_ne_fin (by omega) (by omega)
      have hcs : register k 4 ≠ register k 3 := register_ne (by omega) (by omega) (by omega)
      have hrc : register k (base + 1) ≠ register k 4 := register_ne hright (by omega) (by omega)
      have hm := Exec.multiply hld hls hds hcl hcd hcs hrc hrs hrd hscratch hr
      refine ⟨_, _, exec_seq_assoc hex hm, ?_, ?_, ?_, ?_⟩
      · simp [NumExpr.eval, hl, Nat.mul_comm]
      · exact hf.trans ((Frame.set middle _ (Or.inr (Or.inl rfl))).trans
          (Frame.set _ _ (Or.inl rfl)))
      · have hdlen := hwk dst (by omega) (by omega)
        have hclen := hwk.register (index := 4) (by omega) (by omega) (by omega)
        have hlfit := hfits.1.value
        have hrfit := hfits.2.1.value
        have hmul := Nat.mul_le_mul hrfit (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hlfit) 5)
        have hu := numUnit_multiply C
        simp only [numCost, numNodes, Nat.add_mul, Nat.one_mul] at ht ⊢
        simp only [hl, List.length_replicate]
        omega
      · apply (hwk.set (register k 4) [] (by simp)).set
        simp only [List.length_replicate, hl]
        have hh := hfits.2.2
        simpa only [Nat.mul_comm] using hh
  | sub left right ihl ihr =>
      intro k envRegisters env dst base r hd hdb he hk hv hs C hfits hw
      obtain ⟨t, middle, hex, hl, hr, hscratch, hf, ht, hwk⟩ :=
        eval_operands_bounded left right ihl ihr envRegisters env dst base r hd hdb he hk hv hs C hfits hw
      have hleft : base < k + 1 := by change base + (2 + _) ≤ k + 1 at hk; omega
      have hright : base + 1 < k + 1 := by change base + (2 + _) ≤ k + 1 at hk; omega
      have hld : register k base ≠ dst := register_ne_fin hleft (by omega)
      have hrd : register k (base + 1) ≠ dst := register_ne_fin hright (by omega)
      have hls : register k base ≠ register k 3 := register_ne hleft (by omega) (by omega)
      have hrs : register k (base + 1) ≠ register k 3 := register_ne hright (by omega) (by omega)
      have hds : dst ≠ register k 3 := Ne.symm (register_ne_fin (by omega) (by omega))
      have hcd : register k 4 ≠ dst := register_ne_fin (by omega) (by omega)
      have hcs : register k 4 ≠ register k 3 := register_ne (by omega) (by omega) (by omega)
      have hrc : register k (base + 1) ≠ register k 4 := register_ne hright (by omega) (by omega)
      let copied := StackMachine.set middle dst (middle (register k base))
      have hcopy : Exec (.copy (register k base) dst (register k 3)) middle _ (true, copied) :=
        Exec.copy hld hls hds hscratch
      have hsc : copied (register k 3) = [] := by simp [copied, Ne.symm hds, hscratch]
      let counted := StackMachine.set copied (register k 4) (copied (register k (base + 1)))
      have hcounter : Exec (.copy (register k (base + 1)) (register k 4) (register k 3))
          copied _ (true, counted) := Exec.copy hrc hrs hcs hsc
      have hcval : counted (register k 4) = List.replicate (right.eval env) true := by
        simp [counted, copied, hrd, hr]
      have hsub := exec_subtractCounter (register k 4) dst hcd (right.eval env) counted hcval
      refine ⟨_, _, exec_seq_assoc hex (Exec.seq hcopy (Exec.seq hcounter hsub)), ?_, ?_, ?_, ?_⟩
      · simp [counted, copied, Ne.symm hcd, hl, NumExpr.eval]
      · exact hf.trans ((Frame.set middle _ (Or.inl rfl)).trans
          ((Frame.set copied _ (Or.inr (Or.inl rfl))).trans
            ((Frame.set counted _ (Or.inr (Or.inl rfl))).trans
              (Frame.set _ _ (Or.inl rfl)))))

      · have hdlen := hwk dst (by omega) (by omega)
        have hclen := hwk.register (index := 4) (by omega) (by omega) (by omega)
        have hlfit := hfits.1.value
        have hrfit := hfits.2.value
        have hu := numUnit_linear C
        simp only [numCost, numNodes, Nat.add_mul, Nat.one_mul] at ht ⊢
        simp only [copied, StackMachine.set_other _ hcd, StackMachine.set_other _ hrd,
          hl, hr, List.length_replicate]
        omega
      · have hcopied : WorkBound copied C := hwk.set _ _ (by
          rw [hl]; simpa using hfits.1.value)
        have hcounted : WorkBound counted C := hcopied.set _ _ (by
          simp only [copied, StackMachine.set_other _ hrd, hr, List.length_replicate]
          exact hfits.2.value)
        apply (hcounted.set (register k 4) [] (by simp)).set
        simp only [List.length_drop]
        exact Nat.le_trans (Nat.sub_le _ _) (hcounted dst (by omega) (by omega))

end Complexity.StackTableauEmitterCompile
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackTableauLiteralBounds.lean` (module `CobhamLean.Vendor.Complexity.StackTableauLiteralBounds`). Core-only source: compatibility preamble. 13 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackTableauLiteralBounds.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
@[expose] public section

namespace Complexity.StackTableauEmitterCompile

open StackTableauEmitter
open StackTableauProgram (Command Exec)
open StackMachine (Registers)

def literalCost {n : Nat} : List (LiteralExpr n) → Nat → Nat
  | [], _ => 1
  | literal :: rest, capacity =>
      literalCost rest capacity + numCost literal.index capacity + 5 * capacity + 8

def LiteralFits {n : Nat} (literals : List (LiteralExpr n)) (env : Env n)
    (capacity : Nat) : Prop := ∀ literal ∈ literals, NumFits literal.index env capacity

theorem polynomialBound_literalCost {n : Nat} (literals : List (LiteralExpr n))
    {capacity : Nat → Nat} (h : PolynomialBound capacity) :
    PolynomialBound (fun N => literalCost literals (capacity N)) := by
  induction literals with
  | nil => exact PolynomialBound.constant 1
  | cons literal rest ih =>
    exact ((ih.add (polynomialBound_numCost literal.index h)).add
      ((PolynomialBound.constant 5).mul h)).add (PolynomialBound.constant 8)

theorem compileLiterals_bounded {n : Nat} (literals : List (LiteralExpr n))
    {k : Nat} (envRegisters : Fin n → Fin (k + 1)) (env : Env n)
    (base : Nat) (r : Registers k) (hb : 5 ≤ base)
    (he : ∀ i, 5 ≤ (envRegisters i).val ∧ (envRegisters i).val < base)
    (hk : base + literalSpace literals ≤ k + 1)
    (hv : ∀ i, r (envRegisters i) = List.replicate (env i) true)
    (hs : r (register k 3) = []) (capacity : Nat)
    (hfits : LiteralFits literals env capacity) (hwork : WorkBound r capacity) :
    ∃ time out, Exec (compileLiterals envRegisters base literals) r time (true, out) ∧
      out (register k 0) =
        SAT.writeValues SAT.encodeLiteral (literals.map (fun literal => literal.eval env)) ++
          r (register k 0) ∧
      Frame base (register k 0) r out ∧ time ≤ literalCost literals capacity ∧
      WorkBound out capacity := by
  induction literals generalizing r with
  | nil => exact ⟨1, r, Exec.stop true r, rfl, Frame.refl _ _ _, Nat.le_refl _, hwork⟩
  | cons literal rest ih =>
    have hbase : base < k + 1 := by have := literalSpace_pos (literal :: rest); omega
    have hrest : base + literalSpace rest ≤ k + 1 := by
      have := Nat.le_max_right (1 + numSpace literal.index) (literalSpace rest)
      change base + max _ _ ≤ _ at hk
      omega
    obtain ⟨tt, middle, ht, ho, hf, htt, hmw⟩ := ih r hrest hv hs
      (fun l hl => hfits l (List.mem_cons_of_mem literal hl)) hwork
    have hmEnv : ∀ i, middle (envRegisters i) = List.replicate (env i) true := by
      intro i
      rw [hf _ (he i).2
        (Ne.symm (register_ne_fin (by omega) (by have := (he i).1; omega)))
        (Ne.symm (register_ne_fin (by omega) (by have := (he i).1; omega)))]
      exact hv i
    have hmScratch : middle (register k 3) = [] := by
      rw [hf _ (by rw [register_val (by omega)] <;> omega)
        (register_ne (by omega) (by omega) (by omega))
        (register_ne (by omega) (by omega) (by omega))]
      exact hs
    have hnEnv : ∀ i, 5 ≤ (envRegisters i).val ∧
        (envRegisters i).val < base + 1 ∧ envRegisters i ≠ register k base := by
      intro i
      refine ⟨(he i).1, by have := (he i).2; omega, ?_⟩
      exact Ne.symm (register_ne_fin hbase (by have := (he i).2; omega))
    obtain ⟨nt, numeric, hn, hnval, hnframe, hnt, hnw⟩ := compileNum_bounded literal.index
      envRegisters env (register k base) (base + 1) middle
        (by rw [register_val hbase] <;> omega) (by rw [register_val hbase] <;> omega)
        hnEnv (by
          have := Nat.le_max_left (1 + numSpace literal.index) (literalSpace rest)
          change base + max _ _ ≤ _ at hk
          omega) hmEnv hmScratch capacity
          (hfits literal (List.mem_cons_self)) hmw
    have hnScratch : numeric (register k 3) = [] :=
      (frame_scratch hnframe (by omega) (by rw [register_val hbase] <;> omega)
        (by omega)).trans hmScratch
    have hnOutput : numeric (register k 0) = middle (register k 0) :=
      hnframe _ (by rw [register_val (by omega)] <;> omega)
        (register_ne (by omega) hbase (by omega))
        (register_ne (by omega) (by omega) (by omega))
    have hp := Exec.prependLiteral (number := register k base) (output := register k 0)
      (scratch := register k 3) (sign := literal.positive)
      (register_ne hbase (by omega) (by omega))
      (register_ne hbase (by omega) (by omega))
      (register_ne (by omega) (by omega) (by omega)) hnScratch
    refine ⟨_, _, Exec.seq ht (Exec.seq hn hp), ?_, ?_, ?_, ?_⟩
    · simp [hnval, hnOutput, ho, LiteralExpr.eval, SAT.writeValues, List.append_assoc]
    · exact hf.trans ((hnframe.weaken (by omega)
        (Or.inr (by rw [register_val hbase] <;> exact Nat.le_refl _))).trans
          (Frame.set numeric _ (Or.inl rfl)))
    · have hlen : (numeric (register k base)).length ≤ capacity :=
        hnw _ (by rw [register_val hbase] <;> omega) (by rw [register_val hbase] <;> omega)
      change tt + (nt + (5 * (numeric (register k base)).length + 8)) ≤ _
      simp only [literalCost]
      omega
    · intro j hj0 hj2
      rw [StackMachine.set_other numeric (by
        intro heq
        exact hj0 ((congrArg Fin.val heq).trans (register_val (by omega)))) _]
      exact hnw j hj0 hj2


def clauseCost {n : Nat} (literals : List (LiteralExpr n)) (capacity : Nat) : Nat :=
  literalCost literals capacity + capacity + 7 * literals.length + 11

theorem polynomialBound_clauseCost {n : Nat} (literals : List (LiteralExpr n))
    {capacity : Nat → Nat} (h : PolynomialBound capacity) :
    PolynomialBound (fun N => clauseCost literals (capacity N)) :=
  (((polynomialBound_literalCost literals h).add h).add
    (PolynomialBound.constant (7 * literals.length))).add (PolynomialBound.constant 11)

theorem compile_clause_bounded {n : Nat} (literals : List (LiteralExpr n))
    {k : Nat} (envRegisters : Fin n → Fin (k + 1)) (env : Env n)
    (base : Nat) (input : SAT.Word) (r : Registers k) (hb : 5 ≤ base)
    (he : ∀ i, 5 ≤ (envRegisters i).val ∧ (envRegisters i).val < base)
    (hk : base + programSpace (.clause literals) ≤ k + 1)
    (hv : ∀ i, r (envRegisters i) = List.replicate (env i) true)
    (_hinput : r (register k 1) = input) (hs : r (register k 3) = [])
    (capacity : Nat) (hfits : LiteralFits literals env capacity)
    (hlength : literals.length ≤ capacity) (hwork : WorkBound r capacity) :
    ∃ time out, Exec (compileBody envRegisters base (.clause literals)) r time (true, out) ∧
      out (register k 0) =
        SAT.writeValues SAT.encodeClause ((ClauseProgram.clause literals).emit input env) ++
          r (register k 0) ∧
      out (register k 2) =
        List.replicate ((ClauseProgram.clause literals).emit input env).length true ++
          r (register k 2) ∧
      BodyFrame base r out ∧ time ≤ clauseCost literals capacity ∧ WorkBound out capacity := by
  have hbase : base < k + 1 := by
    have := literalSpace_pos literals
    change base + literalSpace literals ≤ k + 1 at hk
    omega
  obtain ⟨lt, middle, hl, hlval, hlframe, hlt, hlwork⟩ :=
    compileLiterals_bounded literals envRegisters env base r hb he hk hv hs capacity hfits hwork
  have hmScratch : middle (register k 3) = [] := by
    rw [hlframe _ (by rw [register_val (by omega)] <;> omega)
      (register_ne (by omega) (by omega) (by omega))
      (register_ne (by omega) (by omega) (by omega))]
    exact hs
  have hmCount : middle (register k 2) = r (register k 2) :=
    hlframe _ (by rw [register_val (by omega)] <;> omega)
      (register_ne (by omega) (by omega) (by omega))
      (register_ne (by omega) (by omega) (by omega))
  let counted := StackMachine.set middle (register k base) (List.replicate literals.length true)
  have hc : Exec (constant (register k base) literals.length) middle _ (true, counted) :=
    exec_constant _ _ _
  have hcScratch : counted (register k 3) = [] := by
    simp [counted, register_ne (by omega : 3 < k + 1) hbase (by omega), hmScratch]
  have hp := Exec.prependNat (number := register k base) (output := register k 0)
    (scratch := register k 3)
    (register_ne hbase (by omega) (by omega))
    (register_ne hbase (by omega) (by omega))
    (register_ne (by omega) (by omega) (by omega)) hcScratch
  refine ⟨_, _, Exec.seq hl (Exec.seq hc (Exec.seq hp (Exec.push (register k 2) true _))),
    ?_, ?_, ?_, ?_, ?_⟩
  · simp [counted, register_ne (by omega : 0 < k + 1) hbase (by omega),
      register_ne (by omega : 0 < k + 1) (by omega : 2 < k + 1) (by omega),
      hlval, SAT.writeValues, SAT.encodeClause, SAT.writeList, List.append_assoc]
  · simp [counted, register_ne (by omega : 2 < k + 1) hbase (by omega),
      register_ne (by omega : 2 < k + 1) (by omega : 0 < k + 1) (by omega), hmCount]
  · exact (hlframe.toBody (Nat.le_refl _) (Or.inl rfl)).trans
      ((BodyFrame.set middle _ (Or.inr (Or.inr (Or.inr (by rw [register_val hbase] <;> exact Nat.le_refl _))))).trans
        ((BodyFrame.set counted _ (Or.inl rfl)).trans
          (BodyFrame.set _ _ (Or.inr (Or.inl rfl)))))

  · have hm : (middle (register k base)).length ≤ capacity :=
      hlwork _ (by rw [register_val hbase] <;> omega) (by rw [register_val hbase] <;> omega)
    change lt + ((middle (register k base)).length + 2 * literals.length + 3 +
      (5 * (counted (register k base)).length + 6 + 2)) ≤ _
    simp only [counted, StackMachine.set_same, List.length_replicate, clauseCost]
    omega
  · intro j hj0 hj2
    have hjcount : j ≠ register k 2 := by
      intro heq
      exact hj2 ((congrArg Fin.val heq).trans (register_val (by omega)))
    have hjoutput : j ≠ register k 0 := by
      intro heq
      exact hj0 ((congrArg Fin.val heq).trans (register_val (by omega)))
    simp only [StackMachine.set_other _ hjcount _, StackMachine.set_other _ hjoutput _]
    by_cases hjbase : j = register k base
    · subst j
      simpa [counted] using hlength
    · simpa only [counted, StackMachine.set_other _ hjbase _] using hlwork j hj0 hj2

end Complexity.StackTableauEmitterCompile
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackTableauFits.lean` (module `CobhamLean.Vendor.Complexity.StackTableauFits`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackTableauFits.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
One polynomial capacity bounds all lexical environments and all intermediate
arithmetic values throughout a fixed first-order clause program. Loop bodies
have the same capacity at every iteration; no iterated polynomial composition
is hidden in the runtime argument.
-/

@[expose] public section

namespace Complexity.StackTableauEmitter

open StackTableauEmitterCompile

def ClauseProgram.Fits {n : Nat} : ClauseProgram n → SAT.Word → Env n → Nat → Prop
  | .clause literals, _, env, C =>
      literals.length ≤ C ∧ ∀ l ∈ literals, NumFits l.index env C
  | .seq first second, input, env, C => first.Fits input env C ∧ second.Fits input env C
  | .forDown expr body, input, env, C =>
      NumFits expr env C ∧ ∀ i, i < expr.eval env → body.Fits input (extend i env) C
  | .ifLe left right yes no, input, env, C =>
      NumFits left env C ∧ NumFits right env C ∧ yes.Fits input env C ∧ no.Fits input env C
  | .ifInput index empty zero one, input, env, C =>
      NumFits index env C ∧ empty.Fits input env C ∧ zero.Fits input env C ∧ one.Fits input env C

def literalsMagnitude {n : Nat} : List (LiteralExpr n) → Nat → Nat
  | [], _ => 0
  | literal :: rest, V => numBound literal.index V + literalsMagnitude rest V

theorem literalsMagnitude_polynomial {n : Nat} (ls : List (LiteralExpr n)) :
    PolynomialBound (literalsMagnitude ls) := by
  induction ls with
  | nil => exact PolynomialBound.constant 0
  | cons literal rest ih => exact (polynomialBound_numBound literal.index).add ih

theorem literal_numBound_le {n : Nat} (ls : List (LiteralExpr n)) (V : Nat)
    (l : LiteralExpr n) (hl : l ∈ ls) : numBound l.index V ≤ literalsMagnitude ls V := by
  induction ls with
  | nil => simp at hl
  | cons literal rest ih =>
    rcases List.mem_cons.mp hl with rfl | ht
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih ht) (Nat.le_add_left _ _)

def ClauseProgram.envelope {n : Nat} : ClauseProgram n → Nat → Nat
  | .clause literals, V => V + literals.length + literalsMagnitude literals V + 1
  | .seq first second, V => V + first.envelope V + second.envelope V + 1
  | .forDown expr body, V =>
      V + numBound expr V + body.envelope (numBound expr V + V) + 1
  | .ifLe left right yes no, V =>
      V + numBound left V + numBound right V + yes.envelope V + no.envelope V + 1
  | .ifInput index empty zero one, V =>
      V + numBound index V + empty.envelope V + zero.envelope V + one.envelope V + 1

theorem ClauseProgram.envelope_ge {n : Nat} (program : ClauseProgram n) (V : Nat) :
    V ≤ program.envelope V := by cases program <;> simp only [envelope] <;> omega

theorem ClauseProgram.envelope_pos {n : Nat} (program : ClauseProgram n) (V : Nat) :
    1 ≤ program.envelope V := by cases program <;> simp only [envelope] <;> omega

theorem ClauseProgram.envelope_polynomial {n : Nat} (program : ClauseProgram n) :
    PolynomialBound program.envelope := by
  induction program with
  | clause literals =>
    exact ((PolynomialBound.identity.add (PolynomialBound.constant literals.length)).add
      (literalsMagnitude_polynomial literals)).add (PolynomialBound.constant 1)
  | seq first second ihfirst ihsecond =>
    exact ((PolynomialBound.identity.add ihfirst).add ihsecond).add (PolynomialBound.constant 1)
  | forDown expr body ih =>
    exact ((PolynomialBound.identity.add (polynomialBound_numBound expr)).add
      (ih.comp ((polynomialBound_numBound expr).add PolynomialBound.identity))).add
        (PolynomialBound.constant 1)
  | ifLe left right yes no ihyes ihno =>
    exact ((((PolynomialBound.identity.add (polynomialBound_numBound left)).add
      (polynomialBound_numBound right)).add ihyes).add ihno).add (PolynomialBound.constant 1)
  | ifInput index empty zero one ihempty ihzero ihone =>
    exact ((((PolynomialBound.identity.add (polynomialBound_numBound index)).add
      ihempty).add ihzero).add ihone).add (PolynomialBound.constant 1)

theorem ClauseProgram.fits_of_envelope {n : Nat} (program : ClauseProgram n)
    (input : SAT.Word) (env : Env n) (V C : Nat) (henv : ∀ i, env i ≤ V)
    (hC : program.envelope V ≤ C) : program.Fits input env C := by
  induction program generalizing V C with
  | clause literals =>
    have hlen : literals.length ≤ C := by simp only [envelope] at hC; omega
    refine ⟨hlen, ?_⟩
    intro l hl
    apply numFits_of_bound l.index env V C henv
    have hb := literal_numBound_le literals V l hl
    simp only [envelope] at hC
    omega
  | seq first second ihfirst ihsecond =>
    simp only [envelope] at hC
    exact ⟨ihfirst env V C henv (by omega), ihsecond env V C henv (by omega)⟩
  | forDown expr body ih =>
    simp only [envelope] at hC
    have hnum : NumFits expr env (numBound expr V) := numFits_of_bound expr env V _ henv (Nat.le_refl _)
    refine ⟨numFits_of_bound expr env V C henv (by omega), ?_⟩
    intro i hi
    apply ih (extend i env) (numBound expr V + V) C _ (by omega)
    intro j
    induction j using Fin.cases with
    | zero => have h := hnum.value; change i ≤ _; omega
    | succ j => exact Nat.le_trans (henv j) (Nat.le_add_left _ _)
  | ifLe left right yes no ihyes ihno =>
    simp only [envelope] at hC
    exact ⟨numFits_of_bound left env V C henv (by omega),
      numFits_of_bound right env V C henv (by omega),
      ihyes env V C henv (by omega), ihno env V C henv (by omega)⟩
  | ifInput index empty zero one ihempty ihzero ihone =>
    simp only [envelope] at hC
    exact ⟨numFits_of_bound index env V C henv (by omega),
      ihempty env V C henv (by omega), ihzero env V C henv (by omega),
      ihone env V C henv (by omega)⟩

theorem ClauseProgram.fits_envelope {n : Nat} (program : ClauseProgram n)
    (input : SAT.Word) (env : Env n) (V : Nat) (henv : ∀ i, env i ≤ V) :
    program.Fits input env (program.envelope V) :=
  program.fits_of_envelope input env V _ henv (Nat.le_refl _)

end Complexity.StackTableauEmitter
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackTableauBodyBoundedSpec.lean` (module `CobhamLean.Vendor.Complexity.StackTableauBodyBoundedSpec`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackTableauBodyBoundedSpec.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
@[expose] public section

namespace Complexity.StackTableauEmitterCompile

open StackTableauEmitter
open StackTableauProgram (Exec)
open StackMachine (Registers)

/-- A syntax-directed upper bound on actual elementary-stack steps. The same
capacity is used at every loop iteration; output and clause count are streamed. -/
def bodyCost {n : Nat} : ClauseProgram n → Nat → Nat
  | .clause literals, C => clauseCost literals C
  | .seq first second, C => bodyCost first C + bodyCost second C
  | .forDown bound body, C => numCost bound C + (C + 3) + C * (bodyCost body C + 3) + 2
  | .ifLe left right yes no, C =>
      numCost left C + numCost right C + (3 * C + 2) +
        (bodyCost yes C + bodyCost no C) + 1
  | .ifInput index empty zero one, C =>
      numCost index C + (6 * C + 6) + (3 * C + 2) +
        (bodyCost empty C + bodyCost zero C + bodyCost one C) + 1

/-- Quantitative execution with one immutable global workspace capacity.
Exact serialized output follows independently from `compileBody_correct`
and deterministic actual machine execution. -/
def BodyBounded {n : Nat} (program : ClauseProgram n) : Prop :=
  ∀ {k : Nat} (envRegisters : Fin n → Fin (k + 1)) (env : Env n)
    (base : Nat) (input : SAT.Word) (r : Registers k),
    5 ≤ base →
    (∀ i, 5 ≤ (envRegisters i).val ∧ (envRegisters i).val < base) →
    base + programSpace program ≤ k + 1 →
    (∀ i, r (envRegisters i) = List.replicate (env i) true) →
    r (register k 1) = input → r (register k 3) = [] →
    ∀ C, program.Fits input env C → WorkBound r C →
    ∃ time out, Exec (compileBody envRegisters base program) r time (true, out) ∧
      BodyFrame base r out ∧ time ≤ bodyCost program C ∧ WorkBound out C

theorem polynomialBound_bodyCost {n : Nat} (program : ClauseProgram n) : PolynomialBound (bodyCost program) := by
  induction program with
  | clause literals => exact polynomialBound_clauseCost literals PolynomialBound.identity
  | seq first second ihf ihs => exact ihf.add ihs
  | forDown bound body ih =>
      exact (((polynomialBound_numCost bound PolynomialBound.identity).add
        (PolynomialBound.identity.add (PolynomialBound.constant 3))).add
        (PolynomialBound.identity.mul (ih.add (PolynomialBound.constant 3)))).add
        (PolynomialBound.constant 2)
  | ifLe left right yes no ihy ihn =>
      exact (((((polynomialBound_numCost left PolynomialBound.identity).add (polynomialBound_numCost right PolynomialBound.identity)).add
        (((PolynomialBound.constant 3).mul PolynomialBound.identity).add (PolynomialBound.constant 2))).add
        (ihy.add ihn))).add (PolynomialBound.constant 1)
  | ifInput index empty zero one ihe ihz iho =>
      exact (((((polynomialBound_numCost index PolynomialBound.identity).add
        (((PolynomialBound.constant 6).mul PolynomialBound.identity).add (PolynomialBound.constant 6))).add
        (((PolynomialBound.constant 3).mul PolynomialBound.identity).add (PolynomialBound.constant 2))).add
        ((ihe.add ihz).add iho))).add (PolynomialBound.constant 1)

end Complexity.StackTableauEmitterCompile
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackTableauLoopBounds.lean` (module `CobhamLean.Vendor.Complexity.StackTableauLoopBounds`). Core-only source: compatibility preamble. 10 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackTableauLoopBounds.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
@[expose] public section

namespace Complexity.StackTableauEmitterCompile

open StackTableauEmitter
open StackTableauProgram (Command Exec)
open StackMachine (Registers)

/-- A bounded loop uses one counter-pop and one two-step index increment per
iteration in addition to the actual execution time of its compiled body. -/
theorem compile_loop_bounded {n : Nat} (body : ClauseProgram (n + 1))
    {k : Nat} (envRegisters : Fin n → Fin (k + 1)) (env : Env n) (base : Nat)
    (input : SAT.Word) (capacity budget limit : Nat)
    (hbody : ∀ index, index < limit → ∀ state : Registers k,
      (∀ j, state (Fin.cases (register k (base + 1)) envRegisters j) =
        List.replicate (extend index env j) true) →
      state (register k 1) = input → state (register k 3) = [] →
      WorkBound state capacity →
      ∃ time out,
        Exec (compileBody (Fin.cases (register k (base + 1)) envRegisters) (base + 2) body)
          state time (true, out) ∧
        BodyFrame (base + 2) state out ∧ time ≤ budget ∧ WorkBound out capacity)
    (first count : Nat) (r : Registers k)
    (hb : 5 ≤ base)
    (he : ∀ i, 5 ≤ (envRegisters i).val ∧ (envRegisters i).val < base)
    (hk : base + 2 + programSpace body ≤ k + 1)
    (hv : ∀ i, r (envRegisters i) = List.replicate (env i) true)
    (hin : r (register k 1) = input) (hs : r (register k 3) = [])
    (hc : r (register k base) = List.replicate count true)
    (hi : r (register k (base + 1)) = List.replicate first true)
    (hrange : first + count ≤ limit) (hcapacity : first + count ≤ capacity)
    (hwork : WorkBound r capacity) :
    ∃ time out,
      Exec (.repeat (register k base)
        (.seq (compileBody (Fin.cases (register k (base + 1)) envRegisters) (base + 2) body)
          (.push (register k (base + 1)) true))) r time (true, out) ∧
      BodyFrame base r out ∧ time ≤ count * (budget + 3) + 2 ∧ WorkBound out capacity := by
  have hbase : base < k + 1 := by omega
  have hnext : base + 1 < k + 1 := by omega
  have hsmall : 5 ≤ k + 1 := by omega
  have hbn : register k base ≠ register k (base + 1) := register_ne hbase hnext (by omega)
  have hb0 : register k base ≠ register k 0 := register_ne hbase (by omega) (by omega)
  have hb1 : register k base ≠ register k 1 := register_ne hbase (by omega) (by omega)
  have hb2 : register k base ≠ register k 2 := register_ne hbase (by omega) (by omega)
  have hb3 : register k base ≠ register k 3 := register_ne hbase (by omega) (by omega)
  have hn0 : register k (base + 1) ≠ register k 0 := register_ne hnext (by omega) (by omega)
  have hn1 : register k (base + 1) ≠ register k 1 := register_ne hnext (by omega) (by omega)
  have hn2 : register k (base + 1) ≠ register k 2 := register_ne hnext (by omega) (by omega)
  have hn3 : register k (base + 1) ≠ register k 3 := register_ne hnext (by omega) (by omega)
  induction count generalizing first r with
  | zero =>
      exact ⟨2, r, Exec.repeatDone hc, BodyFrame.refl base r, by simp, hwork⟩
  | succ count ih =>
      let popped := StackMachine.set r (register k base) (List.replicate count true)
      have popped_frame : BodyFrame base r popped :=
        BodyFrame.set r _ (Or.inr (Or.inr (Or.inr (by rw [register_val hbase] <;> omega))))
      have hvalue : ∀ i : Fin (n + 1), popped (Fin.cases (register k (base + 1)) envRegisters i) =
          List.replicate (extend first env i) true := by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [extend, popped, Ne.symm hbn] using hi
        · simpa only [Fin.cases_succ, extend] using
            ((popped_frame.env envRegisters he hsmall j).trans (hv j))
      have popped_work : WorkBound popped capacity :=
        hwork.set _ _ (by simp only [List.length_replicate]; omega)
      obtain ⟨t, middle, hex, hframe, ht, middle_work⟩ :=
        hbody first (by omega) popped hvalue
          ((popped_frame.input hb hsmall).trans hin)
          ((popped_frame.scratch hb hsmall).trans hs) popped_work
      let advanced := StackMachine.set middle (register k (base + 1))
        (true :: middle (register k (base + 1)))
      have advanced_frame : BodyFrame base middle advanced :=
        BodyFrame.set middle _ (Or.inr (Or.inr (Or.inr (by rw [register_val hnext] <;> omega))))
      have combined : BodyFrame base r advanced :=
        popped_frame.trans ((hframe.weaken (by omega)).trans advanced_frame)
      have hcounter : advanced (register k base) = List.replicate count true := by
        rw [show advanced (register k base) = middle (register k base) by simp [advanced, hbn]]
        rw [hframe.local (register k base) (by rw [register_val hbase] <;> omega)
          (by rw [register_val hbase] <;> omega)]
        simp [popped]
      have hindex : advanced (register k (base + 1)) = List.replicate (first + 1) true := by
        have hmid := hframe.local (register k (base + 1))
          (by rw [register_val hnext] <;> omega) (by rw [register_val hnext] <;> omega)
        simp [advanced, hmid, popped, Ne.symm hbn, hi, List.replicate_succ]
      have advanced_work : WorkBound advanced capacity :=
        middle_work.set _ _ (by
          have hh : (advanced (register k (base + 1))).length ≤ capacity := by
            rw [hindex, List.length_replicate]
            omega
          simpa [advanced] using hh)
      obtain ⟨s, out, hrest, restframe, htime, out_work⟩ :=
        ih (first + 1) advanced
          (fun i => (combined.env envRegisters he hsmall i).trans (hv i))
          ((combined.input hb hsmall).trans hin)
          ((combined.scratch hb hsmall).trans hs) hcounter hindex
          (by omega) (by omega) advanced_work
      refine ⟨t + 2 + s + 1, out,
        Exec.repeatNext (by simpa [List.replicate_succ] using hc)
          (Exec.seq hex (Exec.push (register k (base + 1)) true middle)) hrest,
        combined.trans restframe, ?_, out_work⟩
      rw [Nat.add_mul]
      omega

/-- Initialize the unary counter and binder, then execute the bounded loop.
The budget measures elementary stack instructions, including initialization. -/
theorem compile_forDown_bounded_core {n : Nat} (bound : NumExpr n)
    (body : ClauseProgram (n + 1)) {k : Nat}
    (envRegisters : Fin n → Fin (k + 1)) (env : Env n) (base : Nat)
    (input : SAT.Word) (r : Registers k) (capacity budget : Nat)
    (hb : 5 ≤ base)
    (he : ∀ i, 5 ≤ (envRegisters i).val ∧ (envRegisters i).val < base)
    (hk : base + programSpace (.forDown bound body) ≤ k + 1)
    (hv : ∀ i, r (envRegisters i) = List.replicate (env i) true)
    (hin : r (register k 1) = input) (hs : r (register k 3) = [])
    (hfit : NumFits bound env capacity) (hwork : WorkBound r capacity)
    (hbody : ∀ index, index < bound.eval env → ∀ state : Registers k,
      (∀ j, state (Fin.cases (register k (base + 1)) envRegisters j) =
        List.replicate (extend index env j) true) →
      state (register k 1) = input → state (register k 3) = [] →
      WorkBound state capacity →
      ∃ time out,
        Exec (compileBody (Fin.cases (register k (base + 1)) envRegisters) (base + 2) body)
          state time (true, out) ∧
        BodyFrame (base + 2) state out ∧ time ≤ budget ∧ WorkBound out capacity) :
    ∃ time out, Exec (compileBody envRegisters base (.forDown bound body)) r time (true, out) ∧
      BodyFrame base r out ∧
      time ≤ numCost bound capacity + (capacity + 3) + capacity * (budget + 3) + 2 ∧
      WorkBound out capacity := by
  have hspace : base + (2 + max (numSpace bound) (programSpace body)) ≤ k + 1 := hk
  have hbase : base < k + 1 := by omega
  have hnext : base + 1 < k + 1 := by omega
  have hsmall : 5 ≤ k + 1 := by omega
  obtain ⟨t, middle, hnum, hval, hframe, htime, middle_work⟩ :=
    compileNum_bounded bound envRegisters env (register k base) (base + 2) r
      (by rw [register_val hbase] <;> omega) (by rw [register_val hbase] <;> omega)
      (by intro i; refine ⟨(he i).1, by have := (he i).2; omega, ?_⟩
          exact Ne.symm (register_ne_fin hbase (by have := (he i).2; omega)))
      (by have := Nat.le_max_left (numSpace bound) (programSpace body); omega)
      hv hs capacity hfit hwork
  have hworkframe : WorkFrame base r middle :=
    hframe.weaken (by omega) (Or.inr (by rw [register_val hbase] <;> omega))
  let ready := StackMachine.set middle (register k (base + 1)) []
  have hready : WorkFrame base middle ready :=
    Frame.set middle [] (Or.inr (Or.inr (by rw [register_val hnext] <;> omega)))
  have hpre : WorkFrame base r ready := hworkframe.trans hready
  have ready_work : WorkBound ready capacity := middle_work.set _ _ (by simp)
  obtain ⟨s, out, hloop, out_frame, loop_time, out_work⟩ :=
    compile_loop_bounded body envRegisters env base input capacity budget (bound.eval env)
      hbody 0 (bound.eval env) ready hb he
      (by have := Nat.le_max_right (numSpace bound) (programSpace body); omega)
      (fun i => ((work_toBody hpre).env envRegisters he hsmall i).trans (hv i))
      (((work_toBody hpre).input hb hsmall).trans hin)
      (((work_toBody hpre).scratch hb hsmall).trans hs)
      (by simpa [ready, register_ne hbase hnext (by omega)] using hval)
      (by simp [ready]) (by omega) (by simpa using hfit.value) ready_work
  refine ⟨t + ((middle (register k (base + 1))).length + 3 + s), out,
    Exec.seq hnum (Exec.seq (by
      simpa [ready] using exec_constant (register k (base + 1)) 0 middle) hloop),
    (work_toBody hpre).trans out_frame, ?_, out_work⟩
  have hlen := middle_work.register hnext (show base + 1 ≠ 0 by omega)
    (show base + 1 ≠ 2 by omega)
  have hmul := Nat.mul_le_mul_right (budget + 3) hfit.value
  omega

theorem compile_forDown_bounded {n : Nat} (bound : NumExpr n)
    (body : ClauseProgram (n + 1)) (hbody : BodyBounded body) :
    BodyBounded (.forDown bound body) := by
  intro k envRegisters env base input r hb he hk hv hin hs C hfits hwork
  have hspace : base + (2 + max (numSpace bound) (programSpace body)) ≤ k + 1 := hk
  have hnext : base + 1 < k + 1 := by omega
  apply compile_forDown_bounded_core bound body envRegisters env base input r C
    (bodyCost body C) hb he hk hv hin hs hfits.1 hwork
  intro index hindex state hval hinput hscratch hbound
  apply hbody (Fin.cases (register k (base + 1)) envRegisters) (extend index env)
    (base + 2) input state (by omega) ?_ ?_ hval hinput hscratch C
    (hfits.2 index hindex) hbound
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cases_zero, register_val hnext]
      omega
    · simpa only [Fin.cases_succ] using
        And.intro (he j).1 (show (envRegisters j).val < base + 2 by have := (he j).2; omega)
  · have := Nat.le_max_right (numSpace bound) (programSpace body)
    omega

end Complexity.StackTableauEmitterCompile
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackTableauBranchBounds.lean` (module `CobhamLean.Vendor.Complexity.StackTableauBranchBounds`). Core-only source: compatibility preamble. 9 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackTableauBranchBounds.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
@[expose] public section

namespace Complexity.StackTableauEmitterCompile

open StackTableauEmitter
open StackTableauProgram (Command Exec)
open StackMachine (Registers)

theorem eval_work_num_bounded {n k : Nat} (expression : NumExpr n)
    (envRegisters : Fin n → Fin (k + 1)) (env : Env n)
    (base dest next : Nat) (r : Registers k)
    (hb : 5 ≤ base) (hd : base ≤ dest) (hn : dest < next)
    (he : ∀ i, 5 ≤ (envRegisters i).val ∧ (envRegisters i).val < base)
    (hk : next + numSpace expression ≤ k + 1)
    (hv : ∀ i, r (envRegisters i) = List.replicate (env i) true)
    (hs : r (register k 3) = []) (capacity : Nat)
    (hfits : NumFits expression env capacity) (hwork : WorkBound r capacity) :
    ∃ time out, Exec (compileNum envRegisters (register k dest) next expression) r time (true, out) ∧
      out (register k dest) = List.replicate (expression.eval env) true ∧
      Frame next (register k dest) r out ∧ WorkFrame base r out ∧
      time ≤ numCost expression capacity ∧ WorkBound out capacity := by
  have hdest : dest < k + 1 := by omega
  obtain ⟨time, out, hex, hval, hframe, htime, hout⟩ :=
    compileNum_bounded expression envRegisters env (register k dest) next r
      (by rw [register_val hdest] <;> omega) (by rw [register_val hdest] <;> omega)
      (by intro i; refine ⟨(he i).1, by have := (he i).2; omega, ?_⟩
          apply Ne.symm (register_ne_fin hdest _)
          have := (he i).2
          omega) hk hv hs capacity hfits hwork
  exact ⟨time, out, hex, hval, hframe,
    hframe.weaken (by omega) (Or.inr (by rw [register_val hdest] <;> omega)), htime, hout⟩

theorem eval_work_pair_bounded {n k : Nat} (left right : NumExpr n)
    (er : Fin n → Fin (k + 1)) (env : Env n) (base : Nat) (r : Registers k)
    (hb : 5 ≤ base) (he : ∀ i, 5 ≤ (er i).val ∧ (er i).val < base)
    (hk : base + 2 + max (numSpace left) (numSpace right) ≤ k + 1)
    (hv : ∀ i, r (er i) = List.replicate (env i) true) (hs : r (register k 3) = [])
    (capacity : Nat) (hfits : NumFits left env capacity ∧ NumFits right env capacity)
    (hwork : WorkBound r capacity) :
    ∃ time out,
      Exec (.seq (compileNum er (register k base) (base + 2) left)
        (compileNum er (register k (base + 1)) (base + 2) right)) r time (true, out) ∧
      out (register k base) = List.replicate (left.eval env) true ∧
      out (register k (base + 1)) = List.replicate (right.eval env) true ∧ WorkFrame base r out ∧
      time ≤ numCost left capacity + numCost right capacity ∧ WorkBound out capacity := by
  have hk5 : 5 ≤ k + 1 := by omega
  have hbase : base < k + 1 := by omega
  have hbase' : base + 1 < k + 1 := by omega
  obtain ⟨lt, middle, lex, lval, _, lf, ltime, lwork⟩ := eval_work_num_bounded left er env base base (base + 2) r
    hb (by omega) (by omega) he
    (by have := Nat.le_max_left (numSpace left) (numSpace right); omega) hv hs capacity hfits.1 hwork
  have lfb := work_toBody lf
  obtain ⟨rt, out, rex, rval, rnum, rf, rtime, rwork⟩ := eval_work_num_bounded right er env base (base + 1) (base + 2) middle
    hb (by omega) (by omega) he
    (by have := Nat.le_max_right (numSpace left) (numSpace right); omega)
    (by intro i; rw [lfb.env er he hk5 i]; exact hv i)
    ((lfb.scratch hb hk5).trans hs) capacity hfits.2 lwork
  refine ⟨lt + rt, out, Exec.seq lex rex, ?_, rval, lf.trans rf, Nat.add_le_add ltime rtime, rwork⟩
  rw [rnum (register k base) (by rw [register_val hbase] <;> omega)
    (register_ne hbase hbase' (by omega)) (register_ne hbase (by omega) (by omega))]
  exact lval

theorem body_after_work_bounded {n k : Nat} (program : ClauseProgram n) (hp : BodyBounded program)
    (er : Fin n → Fin (k + 1)) (env : Env n) (base next : Nat) (input : SAT.Word)
    (r middle : Registers k) (hb : 5 ≤ base) (hn : base ≤ next)
    (he : ∀ i, 5 ≤ (er i).val ∧ (er i).val < base)
    (hk : next + programSpace program ≤ k + 1)
    (hv : ∀ i, r (er i) = List.replicate (env i) true)
    (hin : r (register k 1) = input) (hs : r (register k 3) = [])
    (hf : WorkFrame base r middle) (capacity : Nat)
    (hfits : program.Fits input env capacity) (hwork : WorkBound middle capacity) :
    ∃ time out, Exec (compileBody er next program) middle time (true, out) ∧
      BodyFrame base r out ∧ time ≤ bodyCost program capacity ∧ WorkBound out capacity := by
  have hk5 : 5 ≤ k + 1 := by omega
  have hfb := work_toBody hf
  obtain ⟨time, out, hex, hframe, htime, hout⟩ := hp er env next input middle (by omega)
    (by intro i; exact ⟨(he i).1, by have := (he i).2; omega⟩) hk
    (by intro i; rw [hfb.env er he hk5 i]; exact hv i)
    ((hfb.input hb hk5).trans hin) ((hfb.scratch hb hk5).trans hs) capacity hfits hwork
  exact ⟨time, out, hex, hfb.trans (hframe.weaken hn), htime, hout⟩

theorem compile_ifLe_bounded {n : Nat} (left right : NumExpr n) (yes no : ClauseProgram n)
    (hy : BodyBounded yes) (hn : BodyBounded no) : BodyBounded (.ifLe left right yes no) := by
  intro k er env base input r hb he hk hv hin hs capacity hfits hwork
  have hsize : base + (2 + max (max (numSpace left) (numSpace right))
      (max (programSpace yes) (programSpace no))) ≤ k + 1 := hk
  have hspaceNum := Nat.le_max_left (max (numSpace left) (numSpace right))
    (max (programSpace yes) (programSpace no))
  have hspaceBody := Nat.le_max_right (max (numSpace left) (numSpace right))
    (max (programSpace yes) (programSpace no))
  have hyes : base + 2 + programSpace yes ≤ k + 1 := by
    have := Nat.le_max_left (programSpace yes) (programSpace no); omega
  have hno : base + 2 + programSpace no ≤ k + 1 := by
    have := Nat.le_max_right (programSpace yes) (programSpace no); omega
  have hbase : base < k + 1 := by omega
  have hbase' : base + 1 < k + 1 := by omega
  have hrightleft : register k (base + 1) ≠ register k base := register_ne hbase' hbase (by omega)
  obtain ⟨nt, nums, nex, lval, rval, nf, ntime, nwork⟩ := eval_work_pair_bounded left right er env base r hb he
    (by omega) hv hs capacity ⟨hfits.1, hfits.2.1⟩ hwork
  let compared := StackMachine.set (StackMachine.set nums (register k (base + 1)) [])
    (register k base) ((nums (register k base)).drop (right.eval env))
  have compareExec : Exec (subtractCounter (register k (base + 1)) (register k base)) nums
      (3 * right.eval env + 2) (true, compared) :=
    exec_subtractCounter _ _ hrightleft _ nums rval
  have compareFrame : WorkFrame base nums compared :=
    (Frame.set nums [] (Or.inr (Or.inr (by rw [register_val hbase'] <;> omega)))).trans
      (Frame.set _ _ (Or.inr (Or.inr (by rw [register_val hbase] <;> omega))))
  have comparedWork : WorkBound compared capacity :=
    (nwork.set _ [] (by simp)).set _ _ (Nat.le_trans (by rw [List.length_drop]; exact Nat.sub_le _ _)
      (nwork.register hbase (by omega) (by omega)))
  have fullFrame := nf.trans compareFrame
  have comparedValue : compared (register k base) =
      List.replicate (left.eval env - right.eval env) true := by
    simp [compared, lval]
  by_cases hle : left.eval env ≤ right.eval env
  · obtain ⟨bt, out, bex, bf, btime, bwork⟩ := body_after_work_bounded yes hy er env base (base + 2) input
      r compared hb (by omega) he hyes hv hin hs fullFrame capacity hfits.2.2.1 comparedWork
    have hnil : compared (register k base) = [] := by rw [comparedValue]; simp [Nat.sub_eq_zero_of_le hle]
    have hbranch := Exec.branchEmpty (zero := compileBody er (base + 2) no)
      (one := compileBody er (base + 2) no) hnil bex
    refine ⟨_, out, exec_seq_assoc nex (Exec.seq compareExec hbranch), bf, ?_, bwork⟩
    have hright := hfits.2.1.value
    simp only [bodyCost]
    omega
  · obtain ⟨bt, out, bex, bf, btime, bwork⟩ := body_after_work_bounded no hn er env base (base + 2) input
      r compared hb (by omega) he hno hv hin hs fullFrame capacity hfits.2.2.2 comparedWork
    have hpos : 0 < left.eval env - right.eval env := by omega
    have hcons : compared (register k base) = true ::
        List.replicate (left.eval env - right.eval env - 1) true := by
      rw [comparedValue]
      have hsucc : left.eval env - right.eval env = (left.eval env - right.eval env - 1) + 1 := by omega
      rw [hsucc, List.replicate_succ]
      congr 1
    have hbranch := Exec.branchOne (empty := compileBody er (base + 2) yes)
      (zero := compileBody er (base + 2) no) hcons bex
    refine ⟨_, out, exec_seq_assoc nex (Exec.seq compareExec hbranch), bf, ?_, bwork⟩
    have hright := hfits.2.1.value
    simp only [bodyCost]
    omega

theorem compile_ifInput_bounded {n : Nat} (index : NumExpr n)
    (empty zero one : ClauseProgram n) (hemp : BodyBounded empty)
    (hz : BodyBounded zero) (ho : BodyBounded one) : BodyBounded (.ifInput index empty zero one) := by
  intro k er env base input r hb he hk hv hin hs capacity hfits hwork
  have hsize : base + (2 + max (numSpace index)
      (max (programSpace empty) (max (programSpace zero) (programSpace one)))) ≤ k + 1 := hk
  have hspaceNum := Nat.le_max_left (numSpace index)
    (max (programSpace empty) (max (programSpace zero) (programSpace one)))
  have hspaceBody := Nat.le_max_right (numSpace index)
    (max (programSpace empty) (max (programSpace zero) (programSpace one)))
  have hempty : base + 2 + programSpace empty ≤ k + 1 := by
    have := Nat.le_max_left (programSpace empty) (max (programSpace zero) (programSpace one)); omega
  have hzero : base + 2 + programSpace zero ≤ k + 1 := by
    have := Nat.le_max_right (programSpace empty) (max (programSpace zero) (programSpace one))
    have := Nat.le_max_left (programSpace zero) (programSpace one); omega
  have hone : base + 2 + programSpace one ≤ k + 1 := by
    have := Nat.le_max_right (programSpace empty) (max (programSpace zero) (programSpace one))
    have := Nat.le_max_right (programSpace zero) (programSpace one); omega
  have hk5 : 5 ≤ k + 1 := by omega
  have hbase : base < k + 1 := by omega
  have hbase' : base + 1 < k + 1 := by omega
  have hnextbase : register k (base + 1) ≠ register k base := register_ne hbase' hbase (by omega)
  obtain ⟨nt, nums, nex, nval, _, nf, ntime, nwork⟩ := eval_work_num_bounded index er env base base (base + 2) r
    hb (by omega) (by omega) he (by omega) hv hs capacity hfits.1 hwork
  let copied := StackMachine.set nums (register k (base + 1)) (nums (register k 1))
  have copyExec : Exec (.copy (register k 1) (register k (base + 1)) (register k 3)) nums
      _ (true, copied) := Exec.copy
    (register_ne (by omega) hbase' (by omega))
    (register_ne (by omega) (by omega) (by omega))
    (register_ne hbase' (by omega) (by omega))
    (((work_toBody nf).scratch hb hk5).trans hs)
  have copiedWork : WorkBound copied capacity :=
    nwork.set _ _ (nwork.register (by omega : 1 < k + 1) (by decide) (by decide))
  have copyTime : (nums (register k (base + 1))).length + 5 * (nums (register k 1)).length + 6 ≤
      6 * capacity + 6 := by
    have hdst := nwork.register hbase' (by omega) (by omega)
    have hsrc := nwork.register (by omega : 1 < k + 1) (by decide) (by decide)
    omega
  have copyFrame : WorkFrame base nums copied :=
    Frame.set nums _ (Or.inr (Or.inr (by rw [register_val hbase'] <;> omega)))
  have copyCount : copied (register k base) = List.replicate (index.eval env) true := by
    simp [copied, Ne.symm hnextbase, nval]
  let inspected := StackMachine.set (StackMachine.set copied (register k base) [])
    (register k (base + 1)) ((copied (register k (base + 1))).drop (index.eval env))
  have inspectExec : Exec (subtractCounter (register k base) (register k (base + 1))) copied
      (3 * index.eval env + 2) (true, inspected) :=
    exec_subtractCounter _ _ (Ne.symm hnextbase) _ copied copyCount
  have inspectFrame : WorkFrame base copied inspected :=
    (Frame.set copied [] (Or.inr (Or.inr (by rw [register_val hbase] <;> omega)))).trans
      (Frame.set _ _ (Or.inr (Or.inr (by rw [register_val hbase'] <;> omega))))
  have inspectedWork : WorkBound inspected capacity :=
    (copiedWork.set _ [] (by simp)).set _ _ (Nat.le_trans (by rw [List.length_drop]; exact Nat.sub_le _ _)
      (copiedWork.register hbase' (by omega) (by omega)))
  have fullFrame := nf.trans (copyFrame.trans inspectFrame)
  have inspectedValue : inspected (register k (base + 1)) = input.drop (index.eval env) := by
    simp [inspected, copied, (work_toBody nf).input hb hk5, hin]
  cases hdrop : input.drop (index.eval env) with
  | nil =>
      have hget : input[index.eval env]? = none := by
        rw [← List.head?_drop, hdrop]; rfl
      obtain ⟨bt, out, bex, bf, btime, bwork⟩ := body_after_work_bounded empty hemp er env base (base + 2) input
        r inspected hb (by omega) he hempty hv hin hs fullFrame capacity hfits.2.1 inspectedWork
      have hbranch := Exec.branchEmpty (zero := compileBody er (base + 2) zero)
        (one := compileBody er (base + 2) one) (inspectedValue.trans hdrop) bex
      refine ⟨_, out, Exec.seq nex (Exec.seq copyExec (Exec.seq inspectExec hbranch)), bf, ?_, bwork⟩
      have hindex := hfits.1.value
      simp only [bodyCost]
      omega
  | cons bit tail =>
      cases bit with
      | false =>
          have hget : input[index.eval env]? = some false := by
            rw [← List.head?_drop, hdrop]; rfl
          obtain ⟨bt, out, bex, bf, btime, bwork⟩ := body_after_work_bounded zero hz er env base (base + 2) input
            r inspected hb (by omega) he hzero hv hin hs fullFrame capacity hfits.2.2.1 inspectedWork
          have hbranch := Exec.branchZero (empty := compileBody er (base + 2) empty)
            (one := compileBody er (base + 2) one) (inspectedValue.trans hdrop) bex
          refine ⟨_, out, Exec.seq nex (Exec.seq copyExec (Exec.seq inspectExec hbranch)), bf, ?_, bwork⟩
          have hindex := hfits.1.value
          simp only [bodyCost]
          omega
      | true =>
          have hget : input[index.eval env]? = some true := by
            rw [← List.head?_drop, hdrop]; rfl
          obtain ⟨bt, out, bex, bf, btime, bwork⟩ := body_after_work_bounded one ho er env base (base + 2) input
            r inspected hb (by omega) he hone hv hin hs fullFrame capacity hfits.2.2.2 inspectedWork
          have hbranch := Exec.branchOne (empty := compileBody er (base + 2) empty)
            (zero := compileBody er (base + 2) zero) (inspectedValue.trans hdrop) bex
          refine ⟨_, out, Exec.seq nex (Exec.seq copyExec (Exec.seq inspectExec hbranch)), bf, ?_, bwork⟩
          have hindex := hfits.1.value
          simp only [bodyCost]
          omega

end Complexity.StackTableauEmitterCompile
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackTableauBodyBounds.lean` (module `CobhamLean.Vendor.Complexity.StackTableauBodyBounds`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackTableauBodyBounds.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
@[expose] public section

namespace Complexity.StackTableauEmitterCompile

open StackTableauEmitter
open StackTableauProgram (Exec)

theorem compile_clause_body_bounded {n : Nat} (literals : List (LiteralExpr n)) :
    BodyBounded (.clause literals) := by
  intro k er env base input r hb he hk hv hin hs C hfits hw
  obtain ⟨time, out, hex, _, _, hf, ht, hw'⟩ := compile_clause_bounded literals er env base input r
    hb he hk hv hin hs C hfits.2 hfits.1 hw
  exact ⟨time, out, hex, hf, ht, hw'⟩

theorem compile_seq_bounded {n : Nat} (first second : ClauseProgram n)
    (hf : BodyBounded first) (hs : BodyBounded second) : BodyBounded (.seq first second) := by
  intro k er env base input r hb he hk hv hin hscratch C hfits hw
  have hsize : base + max (programSpace first) (programSpace second) ≤ k + 1 := hk
  have hk5 : 5 ≤ k + 1 := by omega
  obtain ⟨st, middle, sex, sframe, stime, swork⟩ := hs er env base input r hb he
    (by have := Nat.le_max_right (programSpace first) (programSpace second); omega)
    hv hin hscratch C hfits.2 hw
  obtain ⟨ft, out, fex, fframe, ftime, fwork⟩ := hf er env base input middle hb he
    (by have := Nat.le_max_left (programSpace first) (programSpace second); omega)
    (by intro i; rw [sframe.env er he hk5 i]; exact hv i)
    ((sframe.input hb hk5).trans hin) ((sframe.scratch hb hk5).trans hscratch) C hfits.1 swork
  refine ⟨st + ft, out, Exec.seq sex fex, sframe.trans fframe, ?_, fwork⟩
  change st + ft ≤ bodyCost first C + bodyCost second C
  omega

theorem body_bounded_correct_of {n : Nat} (program : ClauseProgram n) (hp : BodyBounded program)
    {k : Nat} (envRegisters : Fin n → Fin (k + 1)) (env : Env n)
    (base : Nat) (input : SAT.Word) (r : StackMachine.Registers k)
    (hb : 5 ≤ base)
    (he : ∀ i, 5 ≤ (envRegisters i).val ∧ (envRegisters i).val < base)
    (hk : base + programSpace program ≤ k + 1)
    (hv : ∀ i, r (envRegisters i) = List.replicate (env i) true)
    (hin : r (register k 1) = input) (hs : r (register k 3) = [])
    (C : Nat) (hfits : program.Fits input env C) (hw : WorkBound r C) :
    ∃ time out, Exec (compileBody envRegisters base program) r time (true, out) ∧
      out (register k 0) = SAT.writeValues SAT.encodeClause (program.emit input env) ++ r (register k 0) ∧
      out (register k 2) = List.replicate (program.emit input env).length true ++ r (register k 2) ∧
      BodyFrame base r out ∧ time ≤ bodyCost program C ∧ WorkBound out C := by
  obtain ⟨time, out, hex, hf, ht, hw'⟩ := hp envRegisters env base input r hb he hk hv hin hs C hfits hw
  obtain ⟨semanticTime, semanticOut, semanticExec, ho, hc, _⟩ :=
    compileBody_correct program envRegisters env base input r hb he hk hv hin hs
  have unique : out = semanticOut := congrArg Prod.snd (exec_result_unique hex semanticExec)
  subst semanticOut
  exact ⟨time, out, hex, ho, hc, hf, ht, hw'⟩

/-- Every fixed clause-emitter syntax has a real stack execution bounded by
a polynomial in a single capacity encompassing all its lexical evaluations. -/
theorem compileBody_bounded {n : Nat} (program : ClauseProgram n) : BodyBounded program := by
  induction program with
  | clause literals => exact compile_clause_body_bounded literals
  | seq first second ihf ihs => exact compile_seq_bounded first second ihf ihs
  | forDown bound body ih => exact compile_forDown_bounded bound body ih
  | ifLe left right yes no ihy ihn => exact compile_ifLe_bounded left right yes no ihy ihn
  | ifInput index empty zero one ihe ihz iho => exact compile_ifInput_bounded index empty zero one ihe ihz iho

theorem compileBody_bounded_correct {n : Nat} (program : ClauseProgram n)
    {k : Nat} (envRegisters : Fin n → Fin (k + 1)) (env : Env n)
    (base : Nat) (input : SAT.Word) (r : StackMachine.Registers k)
    (hb : 5 ≤ base)
    (he : ∀ i, 5 ≤ (envRegisters i).val ∧ (envRegisters i).val < base)
    (hk : base + programSpace program ≤ k + 1)
    (hv : ∀ i, r (envRegisters i) = List.replicate (env i) true)
    (hin : r (register k 1) = input) (hs : r (register k 3) = [])
    (C : Nat) (hfits : program.Fits input env C) (hw : WorkBound r C) :
    ∃ time out, Exec (compileBody envRegisters base program) r time (true, out) ∧
      out (register k 0) = SAT.writeValues SAT.encodeClause (program.emit input env) ++ r (register k 0) ∧
      out (register k 2) = List.replicate (program.emit input env).length true ++ r (register k 2) ∧
      BodyFrame base r out ∧ time ≤ bodyCost program C ∧ WorkBound out C :=
  body_bounded_correct_of program (compileBody_bounded program) envRegisters env base input r
    hb he hk hv hin hs C hfits hw

end Complexity.StackTableauEmitterCompile
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackTableauBounds.lean` (module `CobhamLean.Vendor.Complexity.StackTableauBounds`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackTableauBounds.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Syntactic polynomial envelopes for immutable arithmetic and lexically bounded
clause generation. These bounds are independent of any compiler runtime claim.
-/

@[expose] public section

namespace Complexity.StackTableauEmitter

def NumExpr.upper {n : Nat} : NumExpr n → Nat → Nat
  | .var _, bound => bound
  | .const value, _ => value
  | .add left right, bound => left.upper bound + right.upper bound
  | .mul left right, bound => left.upper bound * right.upper bound
  | .sub left _, bound => left.upper bound
  | .pred value, bound => value.upper bound

theorem NumExpr.eval_le_upper {n : Nat} (expr : NumExpr n) (env : Env n) (bound : Nat)
    (henv : ∀ i, env i ≤ bound) : expr.eval env ≤ expr.upper bound := by
  induction expr with
  | var i => exact henv i
  | const value => exact Nat.le_refl _
  | add left right ihl ihr => exact Nat.add_le_add ihl ihr
  | mul left right ihl ihr => exact Nat.mul_le_mul ihl ihr
  | sub left right ihl _ => exact Nat.le_trans (Nat.sub_le _ _) ihl
  | pred value ih => exact Nat.le_trans (Nat.sub_le _ _) ih

theorem NumExpr.upper_mono {n : Nat} (expr : NumExpr n) {a b : Nat} (h : a ≤ b) :
    expr.upper a ≤ expr.upper b := by
  induction expr with
  | var _ => exact h
  | const _ => exact Nat.le_refl _
  | add _ _ ihl ihr => exact Nat.add_le_add ihl ihr
  | mul _ _ ihl ihr => exact Nat.mul_le_mul ihl ihr
  | sub _ _ ihl _ => exact ihl
  | pred _ ih => exact ih

theorem NumExpr.upper_polynomial {n : Nat} (expr : NumExpr n) :
    PolynomialBound expr.upper := by
  induction expr with
  | var _ => exact PolynomialBound.identity
  | const value => exact PolynomialBound.constant value
  | add _ _ ihl ihr => exact ihl.add ihr
  | mul _ _ ihl ihr => exact ihl.mul ihr
  | sub _ _ ihl _ => exact ihl
  | pred _ ih => exact ih

/-- A bound on every arithmetic subexpression, including discarded operands
of subtraction, sufficient for evaluating an expression with unary counters. -/
def NumExpr.magnitude {n : Nat} : NumExpr n → Nat → Nat
  | .var _, bound => bound
  | .const value, _ => value
  | .add left right, bound => left.magnitude bound + right.magnitude bound
  | .mul left right, bound =>
      left.magnitude bound + right.magnitude bound + left.magnitude bound * right.magnitude bound
  | .sub left right, bound => left.magnitude bound + right.magnitude bound
  | .pred value, bound => value.magnitude bound

theorem NumExpr.upper_le_magnitude {n : Nat} (expr : NumExpr n) (bound : Nat) :
    expr.upper bound ≤ expr.magnitude bound := by
  induction expr with
  | var _ => exact Nat.le_refl _
  | const _ => exact Nat.le_refl _
  | add _ _ ihl ihr => exact Nat.add_le_add ihl ihr
  | mul left right ihl ihr =>
    exact Nat.le_trans (Nat.mul_le_mul ihl ihr) (Nat.le_add_left _ _)
  | sub left right ihl _ => exact Nat.le_trans ihl (Nat.le_add_right _ _)
  | pred _ ih => exact ih

theorem NumExpr.magnitude_polynomial {n : Nat} (expr : NumExpr n) :
    PolynomialBound expr.magnitude := by
  induction expr with
  | var _ => exact PolynomialBound.identity
  | const value => exact PolynomialBound.constant value
  | add _ _ ihl ihr => exact ihl.add ihr
  | mul _ _ ihl ihr => exact (ihl.add ihr).add (ihl.mul ihr)
  | sub _ _ ihl ihr => exact ihl.add ihr
  | pred _ ih => exact ih

def literalBitsBound {n : Nat} : List (LiteralExpr n) → Nat → Nat
  | [], _ => 1
  | literal :: rest, bound => literal.index.upper bound + 3 + literalBitsBound rest bound

theorem literalBitsBound_polynomial {n : Nat} (literals : List (LiteralExpr n)) :
    PolynomialBound (literalBitsBound literals) := by
  induction literals with
  | nil => exact PolynomialBound.constant 1
  | cons literal rest ih =>
    exact (literal.index.upper_polynomial.add (PolynomialBound.constant 3)).add ih

theorem encodeClause_length_le_literalBitsBound {n : Nat} (literals : List (LiteralExpr n))
    (env : Env n) (bound : Nat) (henv : ∀ i, env i ≤ bound) :
    (SAT.encodeClause (literals.map (fun l => l.eval env))).length ≤
      literalBitsBound literals bound := by
  induction literals with
  | nil => exact Nat.le_refl _
  | cons literal rest ih =>
    rw [List.map_cons, SATBounds.encodeClause_cons_length]
    exact Nat.add_le_add
      (Nat.add_le_add_right (literal.index.eval_le_upper env bound henv) 3) ih

/-- Combined clause-header and clause-body serialization cost, omitting the
one final formula terminator. It is additive over clause concatenation. -/
def formulaWeight : SAT.CNF → Nat
  | [] => 0
  | clause :: rest => (SAT.encodeClause clause).length + 1 + formulaWeight rest

@[simp] theorem formulaWeight_append (first second : SAT.CNF) :
    formulaWeight (first ++ second) = formulaWeight first + formulaWeight second := by
  induction first with
  | nil => simp [formulaWeight]
  | cons clause rest ih => simp [formulaWeight, ih, Nat.add_assoc]

@[simp] theorem encode_length_eq_formulaWeight (formula : SAT.CNF) :
    (SAT.encode formula).length = formulaWeight formula + 1 := by
  induction formula with
  | nil => rfl
  | cons clause rest ih => simp [SATBounds.encode_cons_length, formulaWeight, ih, Nat.add_assoc]


theorem length_le_formulaWeight (formula : SAT.CNF) : formula.length ≤ formulaWeight formula := by
  induction formula with
  | nil => exact Nat.le_refl _
  | cons clause rest ih =>
    simp only [List.length_cons, formulaWeight]
    omega

def ClauseProgram.outputBound {n : Nat} : ClauseProgram n → Nat → Nat
  | .clause literals, bound => literalBitsBound literals bound + 1
  | .seq first second, bound => first.outputBound bound + second.outputBound bound
  | .forDown expr body, bound => expr.upper bound * body.outputBound (expr.upper bound + bound)
  | .ifLe _ _ yes no, bound => yes.outputBound bound + no.outputBound bound
  | .ifInput _ empty zero one, bound =>
      empty.outputBound bound + zero.outputBound bound + one.outputBound bound

theorem weight_flatMap_le {α : Type} (xs : List α) (body : α → SAT.CNF) (bound : Nat)
    (h : ∀ x ∈ xs, formulaWeight (body x) ≤ bound) :
    formulaWeight (xs.flatMap body) ≤ xs.length * bound := by
  induction xs with
  | nil => simp [formulaWeight]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simpa [Nat.add_mul, Nat.add_assoc, Nat.add_comm] using Nat.add_le_add hx ht

theorem ClauseProgram.outputBound_polynomial {n : Nat} (program : ClauseProgram n) :
    PolynomialBound program.outputBound := by
  induction program with
  | clause literals => exact (literalBitsBound_polynomial literals).add (PolynomialBound.constant 1)
  | seq _ _ ihfirst ihsecond => exact ihfirst.add ihsecond
  | forDown expr body ih =>
    exact expr.upper_polynomial.mul (ih.comp (expr.upper_polynomial.add PolynomialBound.identity))
  | ifLe _ _ _ _ ihyes ihno => exact ihyes.add ihno
  | ifInput _ _ _ _ ihempty ihzero ihone => exact (ihempty.add ihzero).add ihone

theorem ClauseProgram.weight_emit_le {n : Nat} (program : ClauseProgram n) (input : SAT.Word)
    (env : Env n) (bound : Nat) (henv : ∀ i, env i ≤ bound) :
    formulaWeight (program.emit input env) ≤ program.outputBound bound := by
  induction program generalizing bound with
  | clause literals =>
    exact Nat.add_le_add_right (encodeClause_length_le_literalBitsBound literals env bound henv) 1
  | seq first second ihfirst ihsecond =>
    simpa [ClauseProgram.emit, ClauseProgram.outputBound] using Nat.add_le_add (ihfirst env bound henv) (ihsecond env bound henv)
  | forDown expr body ih =>
    have hx := expr.eval_le_upper env bound henv
    have hall : ∀ i ∈ (List.range (expr.eval env)).reverse,
        formulaWeight (body.emit input (extend i env)) ≤
          body.outputBound (expr.upper bound + bound) := by
      intro i hi
      have hi' : i < expr.eval env := by simpa using hi
      apply ih (extend i env) (expr.upper bound + bound)
      intro j
      induction j using Fin.cases with
      | zero => exact Nat.le_trans (Nat.le_of_lt hi') (Nat.le_trans hx (Nat.le_add_right _ _))
      | succ j => exact Nat.le_trans (henv j) (Nat.le_add_left _ _)
    have hflat := weight_flatMap_le _ _ _ hall
    simp only [List.length_reverse, List.length_range] at hflat
    exact Nat.le_trans hflat (Nat.mul_le_mul_right _ hx)
  | ifLe left right yes no ihyes ihno =>
    simp only [ClauseProgram.emit, ClauseProgram.outputBound]
    split
    · exact Nat.le_trans (ihyes env bound henv) (Nat.le_add_right _ _)
    · exact Nat.le_trans (ihno env bound henv) (Nat.le_add_left _ _)
  | ifInput index empty zero one ihempty ihzero ihone =>
    have he := ihempty env bound henv
    have hz := ihzero env bound henv
    have ho := ihone env bound henv
    simp only [ClauseProgram.emit, ClauseProgram.outputBound]
    split
    · omega
    · omega
    · omega


theorem ClauseProgram.length_emit_le {n : Nat} (program : ClauseProgram n) (input : SAT.Word)
    (env : Env n) (bound : Nat) (henv : ∀ i, env i ≤ bound) :
    (program.emit input env).length ≤ program.outputBound bound :=
  Nat.le_trans (length_le_formulaWeight _) (program.weight_emit_le input env bound henv)

end Complexity.StackTableauEmitter
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackTableauMachineBounds.lean` (module `CobhamLean.Vendor.Complexity.StackTableauMachineBounds`). Core-only source: compatibility preamble. 1 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackTableauMachineBounds.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
@[expose] public section

namespace Complexity.StackTableauEmitterCompile

open StackTableauEmitter
open StackTableauProgram (Command Exec)
open StackMachine (Registers)

/-- Bound on all elementary instructions, including input preservation and the
serialized formula's clause-count header. -/
def machineBudget (program : ClauseProgram 1) (n : Nat) : Nat :=
  11 * n + 20 + bodyCost program (program.envelope n) + 5 * program.outputBound n

theorem machineBudget_polynomial (program : ClauseProgram 1) : PolynomialBound (machineBudget program) :=
  ((((PolynomialBound.constant 11).mul PolynomialBound.identity).add (PolynomialBound.constant 20)).add
    ((polynomialBound_bodyCost program).comp program.envelope_polynomial)).add
    ((PolynomialBound.constant 5).mul program.outputBound_polynomial)

/-- Total execution of the concrete finite compiler, with an actual polynomial
step bound on every binary input and exact serialized output. -/
theorem machine_bounded_correct (program : ClauseProgram 1) (input : SAT.Word) :
    ∃ time out, time ≤ machineBudget program input.length ∧
      StackMachine.runInput (machine program) time input = some (true, out) ∧
      out 0 = SAT.encode (program.emit input (fun _ => input.length)) := by
  let k := 6 + programSpace program
  let r : Registers k := fun j => if j = 0 then input else []
  have hk : 6 ≤ k := by dsimp [k]; omega
  have h01 : register k 0 ≠ register k 1 := register_ne (by omega) (by omega) (by omega)
  have h03 : register k 0 ≠ register k 3 := register_ne (by omega) (by omega) (by omega)
  have h13 : register k 1 ≠ register k 3 := register_ne (by omega) (by omega) (by omega)
  have h15 : register k 1 ≠ register k 5 := register_ne (by omega) (by omega) (by omega)
  have h53 : register k 5 ≠ register k 3 := register_ne (by omega) (by omega) (by omega)
  have hz : register k 0 = 0 := by apply Fin.ext; exact register_val (by omega)
  have hval {a : Nat} (ha : a < k + 1) : (register k a).val = a := register_val ha
  have hr {a : Nat} (ha : a < k + 1) : r (register k a) = if a = 0 then input else [] := by
    simp only [r]
    congr 1
    apply propext
    constructor
    · intro h; have := congrArg Fin.val h; simpa [hval ha] using this
    · intro h; subst a; exact hz
  let copied := StackMachine.set r (register k 1) (r (register k 0))
  have hc : Exec (.copy (register k 0) (register k 1) (register k 3)) r _ (true, copied) :=
    Exec.copy h01 h03 h13 (by rw [hr (by omega)]; rfl)
  let cleared := StackMachine.set copied (register k 0) []
  have hclear : Exec (.clear (register k 0)) copied _ (true, cleared) := Exec.clear _ _
  have hsc : cleared (register k 3) = [] := by
    simp [cleared, copied, Ne.symm h03, Ne.symm h13, hr (a := 3) (by omega)]
  let ready := StackMachine.set cleared (register k 5) (List.replicate (cleared (register k 1)).length true)
  have hlen : Exec (.length (register k 1) (register k 5) (register k 3)) cleared _ (true, ready) :=
    Exec.length h15 h13 h53 hsc
  have hinput : ready (register k 1) = input := by
    simp [ready, cleared, copied, h15, Ne.symm h01, hr (a := 0) (by omega)]
  have henv : ∀ i : Fin 1, ready ((fun _ => register k 5) i) = List.replicate input.length true := by
    intro i
    simp [ready, cleared, copied, Ne.symm h01, hr (a := 0) (by omega)]
  have hsready : ready (register k 3) = [] := by simp [ready, Ne.symm h53, hsc]
  have houtready : ready (register k 0) = [] := by
    simp [ready, cleared, register_ne (k := k) (a := 0) (b := 5) (by omega) (by omega) (by omega)]
  have hcountready : ready (register k 2) = [] := by
    simp [ready, cleared, copied,
      register_ne (k := k) (a := 2) (b := 5) (by omega) (by omega) (by omega),
      register_ne (k := k) (a := 2) (b := 0) (by omega) (by omega) (by omega),
      register_ne (k := k) (a := 2) (b := 1) (by omega) (by omega) (by omega), hr (a := 2) (by omega)]
  let C := program.envelope input.length
  have hnC : input.length ≤ C := program.envelope_ge input.length
  have hwr : WorkBound r C := by
    intro j h0 h2
    have hj : j ≠ 0 := by intro h; subst j; simp at h0
    simp [r, hj]
  have hwcopied : WorkBound copied C := hwr.set _ _ (by rw [hr (by omega)]; simpa using hnC)
  have hwcleared : WorkBound cleared C := hwcopied.set _ _ (by simp)
  have hwready : WorkBound ready C := hwcleared.set _ _ (by
    simp [cleared, copied, Ne.symm h01, hr (a := 0) (by omega)]
    exact hnC)
  obtain ⟨bt, bodyout, bex, bo, bc, bf, hbt, _⟩ := compileBody_bounded_correct program (fun _ => register k 5)
    (fun _ => input.length) 6 input ready (by omega)
    (by intro i; rw [register_val (by omega)] <;> omega) (by dsimp [k]; omega) henv hinput hsready
    C (program.fits_envelope input (fun _ => input.length) input.length (fun _ => Nat.le_refl _)) hwready
  have hbsc : bodyout (register k 3) = [] := (bf.scratch (by omega) (by omega)).trans hsready
  have header := Exec.prependNat
    (register_ne (k := k) (a := 2) (b := 0) (by omega) (by omega) (by omega))
    (register_ne (k := k) (a := 2) (b := 3) (by omega) (by omega) (by omega)) h03 hbsc
  have hex := Exec.seq hc (Exec.seq hclear (Exec.seq hlen (Exec.seq bex header)))
  have hinit1 : (r (register k 1)).length + 5 * (r (register k 0)).length + 6 =
      5 * input.length + 6 := by rw [hr (by omega), hr (by omega)]; simp
  have hinit2 : (copied (register k 0)).length + 2 = input.length + 2 := by
    simp [copied, h01, hr (a := 0) (by omega)]
  have hinit3 : (cleared (register k 5)).length + 5 * (cleared (register k 1)).length + 6 =
      5 * input.length + 6 := by
    simp [cleared, copied, Ne.symm h01,
      register_ne (k := k) (a := 5) (b := 0) (by omega) (by omega) (by omega),
      register_ne (k := k) (a := 5) (b := 1) (by omega) (by omega) (by omega),
      hr (a := 5) (by omega), hr (a := 0) (by omega)]
  have hcount : (bodyout (register k 2)).length ≤ program.outputBound input.length := by
    rw [bc, hcountready]
    simp only [List.append_nil, List.length_replicate]
    exact program.length_emit_le input (fun _ => input.length) input.length (fun _ => Nat.le_refl _)
  refine ⟨_, _, ?_, hex.machine_run, ?_⟩
  · change (r (register k 1)).length + 5 * (r (register k 0)).length + 6 +
      ((copied (register k 0)).length + 2 +
      ((cleared (register k 5)).length + 5 * (cleared (register k 1)).length + 6 +
      (bt + (5 * (bodyout (register k 2)).length + 6)))) ≤ _
    rw [hinit1, hinit2, hinit3]
    dsimp [machineBudget]
    dsimp [C] at hbt
    omega
  · change StackMachine.set bodyout (register k 0)
      (SAT.writeNat (bodyout (register k 2)).length ++ bodyout (register k 0)) (0 : Fin (k + 1)) = _
    rw [← hz]
    simp only [StackMachine.set_same]
    rw [bc, bo, hcountready, houtready]
    simp [SAT.encode, SAT.writeList]

end Complexity.StackTableauEmitterCompile

namespace Complexity.StackTableauEmitter

/-- Every fixed emitter is polynomial-time on the original single-tape model.
This follows from counted execution, not merely a bound on output length. -/
theorem polyTime_emitter (program : ClauseProgram 1) :
    PolyTime (fun input => SAT.encode (program.emit input (fun _ => input.length))) :=
  StackCompile.polyTime_of_stack (StackTableauEmitterCompile.machine program)
    (StackTableauEmitterCompile.machineBudget program)
    (StackTableauEmitterCompile.machineBudget_polynomial program)
    (StackTableauEmitterCompile.machine_bounded_correct program)

end Complexity.StackTableauEmitter
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/ChainThreeSAT.lean` (module `CobhamLean.Vendor.Complexity.ChainThreeSAT`). Core-only source: compatibility preamble. 1 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/ChainThreeSAT.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# The implication-chain SAT-to-3-SAT reduction

Clauses are emitted by prepending, matching the concrete serializer. Each input
literal contributes `z_(i+1) ∨ literal ∨ ¬z_i`; endpoint units force the first
fresh variable true and the last false. All freshness intervals are explicit.
These are semantic and size theorems; runtime is proved by the stack compiler.
-/

@[expose] public section

namespace Complexity.ChainThreeSAT

open Complexity.SAT Complexity.ThreeSAT

def implicationClause (n : Nat) (l : Literal) : Clause := [pos (n + 1), l, neg n]

def chainEnd (n : Nat) : Clause → CNF
  | [] => [[neg n]]
  | l :: rest => chainEnd (n + 1) rest ++ [implicationClause n l]

def chainClause (n : Nat) (c : Clause) : CNF := chainEnd n c ++ [[pos n]]

/-- Each completed chunk is prepended to the preceding chunks. -/
def chainCNF (n : Nat) : CNF → CNF
  | [] => []
  | c :: rest => chainCNF (n + c.length + 1) rest ++ chainClause n c

theorem chainEnd_three (n : Nat) (c : Clause) : IsThreeCNF (chainEnd n c) := by
  induction c generalizing n with
  | nil => simp [chainEnd, IsThreeCNF]
  | cons l c ih =>
    intro d hd
    simp only [chainEnd, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact ih (n + 1) d hd
    · simp [implicationClause]

theorem chainClause_three (n : Nat) (c : Clause) : IsThreeCNF (chainClause n c) := by
  intro d hd
  simp only [chainClause, List.mem_append, List.mem_singleton] at hd
  rcases hd with hd | rfl
  · exact chainEnd_three n c d hd
  · simp

theorem chainCNF_three (n : Nat) (f : CNF) : IsThreeCNF (chainCNF n f) := by
  induction f generalizing n with
  | nil => simp [chainCNF, IsThreeCNF]
  | cons c rest ih =>
    intro d hd
    simp only [chainCNF, List.mem_append] at hd
    rcases hd with hd | hd
    · exact ih _ d hd
    · exact chainClause_three n c d hd

theorem chainEnd_length (n : Nat) (c : Clause) : (chainEnd n c).length = c.length + 1 := by
  induction c generalizing n with
  | nil => rfl
  | cons l c ih => simp [chainEnd, ih, Nat.add_assoc]

theorem chainClause_length (n : Nat) (c : Clause) : (chainClause n c).length = c.length + 2 := by
  simp [chainClause, chainEnd_length, Nat.add_assoc]

theorem chainCNF_length (n : Nat) (f : CNF) : (chainCNF n f).length = formulaSize f + f.length := by
  induction f generalizing n with
  | nil => rfl
  | cons c f ih =>
    simp only [chainCNF, List.length_append, chainClause_length, ih, formulaSize, List.length_cons]
    omega

theorem chainEnd_below (n : Nat) (c : Clause) (hc : ClauseBelow n c) :
    CNFBelow (n + c.length + 1) (chainEnd n c) := by
  induction c generalizing n with
  | nil => simp [chainEnd, CNFBelow, ClauseBelow, neg]
  | cons l c ih =>
    have hl : l.var < n := hc l (by simp)
    have ht : ClauseBelow (n + 1) c := by
      intro x hx
      have h := hc x (by simp [hx])
      omega
    intro d hd
    simp only [chainEnd, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · have hh := ih (n + 1) ht d hd
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
    · intro x hx
      simp only [implicationClause, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [pos, neg] <;> omega

theorem chainClause_below (n : Nat) (c : Clause) (hc : ClauseBelow n c) :
    CNFBelow (n + c.length + 1) (chainClause n c) := by
  intro d hd
  simp only [chainClause, List.mem_append, List.mem_singleton] at hd
  rcases hd with hd | rfl
  · exact chainEnd_below n c hc d hd
  · simp [ClauseBelow, pos] <;> omega

theorem chainEnd_sound (n : Nat) (c : Clause) (a : Assignment)
    (hs : evalCNF a (chainEnd n c) = true) (hn : a n = true) : evalClause a c = true := by
  induction c generalizing n with
  | nil => simp [chainEnd, hn] at hs
  | cons l c ih =>
    have hh : evalCNF a (chainEnd (n + 1) c) = true ∧
        evalClause a (implicationClause n l) = true := by
      simpa [chainEnd, evalCNF_append, Bool.and_eq_true] using hs
    have htail := ih (n + 1) hh.1
    simp only [implicationClause, evalClause_cons, evalClause_nil, eval_pos, eval_neg,
      hn, Bool.not_true, Bool.or_false] at hh
    cases hv : evalLiteral a l with
    | true => simp [hv]
    | false =>
      have hnext : a (n + 1) = true := by simpa [hv] using hh.2
      simp [hv, htail hnext]

theorem chainClause_sound (n : Nat) (c : Clause) (a : Assignment)
    (hs : evalCNF a (chainClause n c) = true) : evalClause a c = true := by
  have hh : evalCNF a (chainEnd n c) = true ∧ a n = true := by
    simpa [chainClause, evalCNF_append, Bool.and_eq_true] using hs
  exact chainEnd_sound n c a hh.1 hh.2

/-- The initial fresh variable records the disjunction of the original clause. -/
theorem chainEnd_complete (n : Nat) (c : Clause) (a : Assignment) (hc : ClauseBelow n c) :
    ∃ b, AgreesBelow n a b ∧ b n = evalClause a c ∧ evalCNF b (chainEnd n c) = true := by
  induction c generalizing n a with
  | nil =>
    let b : Assignment := fun i => if i = n then false else a i
    refine ⟨b, ?_, ?_, ?_⟩
    · intro i hi; simp [b, Nat.ne_of_lt hi]
    · simp [b]
    · simp [chainEnd, b]
  | cons l c ih =>
    have hl : l.var < n := hc l (by simp)
    have ht : ClauseBelow n c := by intro x hx; exact hc x (by simp [hx])
    let a' : Assignment := fun i => if i = n then evalClause a (l :: c) else a i
    have hagree : AgreesBelow n a a' := by
      intro i hi; simp [a', Nat.ne_of_lt hi]
    have ht' : ClauseBelow (n + 1) c := by
      intro x hx; have hh := ht x hx; omega
    obtain ⟨b, hab, hbNext, hbTail⟩ := ih (n + 1) a' ht'
    have hfinalAgree : AgreesBelow n a b := by
      intro i hi; exact (hagree i hi).trans (hab i (by omega))
    have hbStart : b n = evalClause a (l :: c) := by
      rw [← hab n (by omega)]
      simp [a']
    have hbNext' : b (n + 1) = evalClause a c := by
      rw [hbNext, ← evalClause_agrees ht hagree]
    have hbLit : evalLiteral b l = evalLiteral a l := by
      simp [evalLiteral, ← hfinalAgree l.var hl]
    refine ⟨b, hfinalAgree, hbStart, ?_⟩
    have himp : evalClause b (implicationClause n l) = true := by
      simp only [implicationClause, evalClause_cons, evalClause_nil, eval_pos, eval_neg,
        Bool.or_false, hbNext', hbStart, hbLit]
      cases evalLiteral a l <;> cases evalClause a c <;> rfl
    simp [chainEnd, evalCNF_append, hbTail, himp]

theorem chainClause_complete (n : Nat) (c : Clause) (a : Assignment)
    (hc : ClauseBelow n c) (ha : evalClause a c = true) :
    ∃ b, AgreesBelow n a b ∧ evalCNF b (chainClause n c) = true := by
  obtain ⟨b, hab, hb, hs⟩ := chainEnd_complete n c a hc
  refine ⟨b, hab, ?_⟩
  simp [chainClause, evalCNF_append, hs, hb, ha]

theorem chainCNF_below (n : Nat) (f : CNF) (hf : CNFBelow n f) :
    CNFBelow (n + formulaSize f) (chainCNF n f) := by
  induction f generalizing n with
  | nil => simp [chainCNF, CNFBelow]
  | cons c rest ih =>
    have hc : ClauseBelow n c := hf c (by simp)
    have ht : CNFBelow (n + c.length + 1) rest := by
      intro d hd l hl
      have hh := hf d (by simp [hd]) l hl
      omega
    have htail := ih (n + c.length + 1) ht
    have hhead := chainClause_below n c hc
    intro d hd l hl
    simp only [chainCNF, List.mem_append] at hd
    rcases hd with hd | hd
    · have hh := htail d hd l hl
      simp only [formulaSize]
      omega
    · have hh := hhead d hd l hl
      simp only [formulaSize]
      omega

theorem chainCNF_sound (n : Nat) (f : CNF) (a : Assignment)
    (hs : evalCNF a (chainCNF n f) = true) : evalCNF a f = true := by
  induction f generalizing n with
  | nil => rfl
  | cons c rest ih =>
    have hh : evalCNF a (chainCNF (n + c.length + 1) rest) = true ∧
        evalCNF a (chainClause n c) = true := by
      simpa [chainCNF, evalCNF_append, Bool.and_eq_true] using hs
    simp only [evalCNF_cons, Bool.and_eq_true]
    exact ⟨chainClause_sound n c a hh.2, ih _ hh.1⟩

theorem chainCNF_complete (n : Nat) (f : CNF) (a : Assignment)
    (hf : CNFBelow n f) (ha : evalCNF a f = true) :
    ∃ b, AgreesBelow n a b ∧ evalCNF b (chainCNF n f) = true := by
  induction f generalizing n a with
  | nil => exact ⟨a, by intro i hi; rfl, rfl⟩
  | cons c rest ih =>
    have hc : ClauseBelow n c := hf c (by simp)
    have hr : CNFBelow n rest := by intro d hd; exact hf d (by simp [hd])
    have hp : evalClause a c = true ∧ evalCNF a rest = true := by
      simpa only [evalCNF_cons, Bool.and_eq_true] using ha
    obtain ⟨b, hab, hb⟩ := chainClause_complete n c a hc hp.1
    have hrest : evalCNF b rest = true := by
      rw [← evalCNF_agrees hr hab]
      exact hp.2
    have hrnext : CNFBelow (n + c.length + 1) rest := by
      intro d hd l hl
      have hh := hr d hd l hl
      omega
    obtain ⟨d, hbd, hd⟩ := ih (n + c.length + 1) b hrnext hrest
    refine ⟨d, ?_, ?_⟩
    · intro i hi
      exact (hab i hi).trans (hbd i (by omega))
    · have hhead : evalCNF d (chainClause n c) = true := by
        rw [← evalCNF_agrees (chainClause_below n c hc) hbd]
        exact hb
      simp [chainCNF, evalCNF_append, hd, hhead]

theorem chainCNF_equisatisfiable (n : Nat) (f : CNF) (hf : CNFBelow n f) :
    Satisfiable (chainCNF n f) ↔ Satisfiable f := by
  constructor
  · intro ⟨a, ha⟩
    exact ⟨a, chainCNF_sound n f a ha⟩
  · intro ⟨a, ha⟩
    obtain ⟨b, _, hb⟩ := chainCNF_complete n f a hf ha
    exact ⟨b, hb⟩

theorem decoded_below_length {input : Word} {f : CNF} (hd : decode input = some f) :
    CNFBelow input.length f := by
  have hin := (Complexity.SAT.decode_eq_some_iff input f).mp hd
  have hb := SATBounds.variableBound_le_encode_length f
  rw [hin]
  intro c hc l hl
  have hv := input_below_bound f c hc l hl
  omega

/-- Runtime allocates fresh variables beginning at the entire encoded input length. -/
def reduceWord (input : Word) : Word :=
  match decode input with
  | none => encode [[]]
  | some f => encode (chainCNF input.length f)

theorem reduceWord_correct (input : Word) :
    SAT input ↔ SAT.ThreeSAT (reduceWord input) := by
  cases hd : decode input with
  | none =>
    simp [SAT_iff_decode, hd, reduceWord, Satisfiable, evalCNF, evalClause]
  | some f =>
    have hs := chainCNF_equisatisfiable input.length f (decoded_below_length hd)
    simp [SAT_iff_decode, hd, reduceWord, ThreeSAT_encode_iff, chainCNF_three, hs]

theorem formula_length_le_size (f : CNF) : f.length ≤ formulaSize f := by
  induction f with
  | nil => exact Nat.le_refl 0
  | cons c f ih => simp only [List.length_cons, formulaSize]; omega

/-- The concrete unary serialization has a quadratic output-size bound. -/
theorem reduceWord_length (input : Word) :
    (reduceWord input).length ≤ (6 * input.length + 8) * (2 * input.length) + 3 := by
  cases hd : decode input with
  | none => simp [reduceWord, hd, encode, encodeClause, writeList, writeValues, writeNat]
  | some f =>
    have hin := (Complexity.SAT.decode_eq_some_iff input f).mp hd
    have hsize : formulaSize f ≤ input.length := by
      rw [hin]
      exact SATBounds.formulaSize_le_encode_length f
    have hcount := formula_length_le_size f
    have hout := SATBounds.encode_three_length_le (input.length + formulaSize f)
      (chainCNF input.length f) (chainCNF_below input.length f (decoded_below_length hd))
      (chainCNF_three input.length f)
    rw [chainCNF_length] at hout
    have hp := Nat.mul_le_mul (show 3 * (input.length + formulaSize f) + 8 ≤ 6 * input.length + 8 by omega)
      (show formulaSize f + f.length ≤ 2 * input.length by omega)
    simp only [reduceWord, hd]
    omega

end Complexity.ChainThreeSAT
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackThreeSAT.lean` (module `CobhamLean.Vendor.Complexity.StackThreeSAT`). Core-only source: compatibility preamble. 4 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackThreeSAT.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# A polynomial-time finite stack transducer from SAT to 3-SAT

Unary parsing, fresh-variable allocation, clause serialization, and malformed-input
recovery are performed by explicit finite programs. The complete machine halts
on every input within `4096 * (input.length + 1)^4` primitive instructions.
Its equivalence to the implication-chain reduction is proved separately in
`StackThreeSATSemantics`; `StackThreeSATReduction` transfers this runtime to the
original single-tape machine model.
-/
@[expose] public section
namespace Complexity.StackThreeSAT
open StackMachine (Registers set)
open StackProgram StackWords StackParse StackTableauArithmetic
open SAT

/-- Prepend a fixed compile-time word, using one literal push per bit. -/
def prependWord {k : Nat} (output : Fin (k + 1)) (word : Word) :
    Program k (Fin (word.length + 1)) where
  start := ⟨word.length, by omega⟩
  code q := if h : q.val = 0 then .halt true else
    .push output word[q.val - 1] (⟨q.val - 1, by have := q.isLt; omega⟩)

def prependWordEncoding (word : Word) : Encoding (Fin (word.length + 1)) :=
  Encoding.fin word.length

theorem exec_prependWord_aux {k : Nat} (output : Fin (k + 1)) (word : Word)
    (n : Nat) (hn : n ≤ word.length) (r : Registers k) :
    Exec (prependWord output word) ⟨n, by omega⟩ r (n + 1)
      (true, set r output (word.take n ++ r output)) := by
  induction n generalizing r with
  | zero =>
    simpa [set_unchanged] using (Exec.halt (p := prependWord output word)
      (q := (0 : Fin (word.length + 1))) (r := r) (by simp [StackProgram.step, prependWord]))
  | succ n ih =>
    have hlt : n < word.length := by omega
    let r' := set r output (word[n] :: r output)
    have he := ih (by omega) r'
    have hs : StackProgram.step (prependWord output word) ⟨n + 1, by omega⟩ r =
        .inr (⟨n, by omega⟩, r') := by
      simp [StackProgram.step, prependWord, r']
    have h := Exec.next hs he
    have ho : set r' output (word.take n ++ r' output) =
        set r output (word.take (n + 1) ++ r output) := by
      rw [List.take_succ_eq_append_getElem hlt]
      simp only [r', StackMachine.set_same, set_overwrite, List.append_assoc, List.singleton_append]
    simpa only [ho, Nat.add_assoc] using h

theorem exec_prependWord {k : Nat} (output : Fin (k + 1)) (word : Word)
    (r : Registers k) :
    Exec (prependWord output word) (prependWord output word).start r (word.length + 1)
      (true, set r output (word ++ r output)) := by
  simpa [prependWord, List.take_length] using exec_prependWord_aux output word
    word.length (Nat.le_refl _) r

/-- A fixed unary header uses width+2 genuine instructions. -/
def prependHeader {k : Nat} (output : Fin (k + 1)) (width : Nat) :=
  prependWord output (writeNat width)

theorem exec_prependHeader {k : Nat} (output : Fin (k + 1)) (width : Nat)
    (r : Registers k) :
    Exec (prependHeader output width) (prependHeader output width).start r (width + 2)
      (true, set r output (writeNat width ++ r output)) := by
  simpa [prependHeader, SATBounds.writeNat_length, Nat.add_assoc] using
    exec_prependWord output (writeNat width) r

abbrev ReadLiteralLabel := Sum Unit (Sum Unit
  (Sum (Sum Bool (Sum (Sum Bool (Fin 4)) PrependLiteralLabel))
       (Sum Bool (Sum (Sum Bool (Fin 4)) PrependLiteralLabel))))

/-- Consume a literal with known sign; reject a missing variable-index terminator. -/
def readLiteralSign {k : Nat} (source varReg output scratch : Fin (k + 1))
    (sign : Bool) :=
  seq (pop source) (seq (readUnary source varReg)
    (prependLiteral varReg output scratch sign))

def readLiteralSignEncoding :=
  Encoding.bool.sum (readUnaryEncoding.sum prependLiteralEncoding)

/-- Read and prepend one literal. Parsing failure is an actual rejecting halt. -/
def copyLiteral {k : Nat} (source varReg output scratch : Fin (k + 1)) :=
  peekCase source (stop k false)
    (readLiteralSign source varReg output scratch false)
    (readLiteralSign source varReg output scratch true)

def copyLiteralEncoding : Encoding ReadLiteralLabel :=
  Encoding.unit.sum (Encoding.unit.sum (readLiteralSignEncoding.sum readLiteralSignEncoding))

structure LiteralValid {k : Nat} (source varReg output scratch : Fin (k + 1)) : Prop where
  sv : source ≠ varReg
  so : source ≠ output
  ss : source ≠ scratch
  vo : varReg ≠ output
  vs : varReg ≠ scratch
  os : output ≠ scratch

def literalFinish {k : Nat} (source varReg output : Fin (k + 1))
    (r : Registers k) (l : Literal) (rest : Word) : Registers k :=
  set (set (set r source rest) varReg (List.replicate l.var true)) output
    (encodeLiteral l ++ r output)

theorem readLiteralSign_success {k : Nat} (source varReg output scratch : Fin (k + 1))
    (hv : LiteralValid source varReg output scratch) (r : Registers k)
    (hs : r scratch = []) (sign : Bool) (n : Nat) (rest : Word)
    (hi : r source = sign :: (writeNat n ++ rest)) :
    Exec (readLiteralSign source varReg output scratch sign)
      (readLiteralSign source varReg output scratch sign).start r
      ((r varReg).length + 7 * n + 14)
      (true, literalFinish source varReg output r ⟨n, sign⟩ rest) := by
  let r₀ := set r source (writeNat n ++ rest)
  let r₁ := set (set r₀ source rest) varReg (List.replicate n true)
  have hp : Exec (pop source) false r 2 (true, r₀) := by
    simpa [hi, r₀] using exec_pop source r
  have hparse := exec_readUnary_encoded source varReg hv.sv n rest r₀ (by simp [r₀])
  have hscratch : r₁ scratch = [] := by simp [r₁, r₀, Ne.symm hv.vs, Ne.symm hv.ss, hs]
  have hemit := exec_prependLiteral varReg output scratch hv.vo hv.vs hv.os sign r₁ hscratch
  have he := exec_seq (pop source)
    (seq (readUnary source varReg) (prependLiteral varReg output scratch sign)) hp
    (exec_seq (readUnary source varReg) (prependLiteral varReg output scratch sign) hparse hemit)
  have hcost : 2 + ((r₀ varReg).length + 2 * n + 4 +
      (5 * (r₁ varReg).length + 8)) = (r varReg).length + 7 * n + 14 := by
    simp [r₀, r₁, Ne.symm hv.sv]
    omega
  rw [hcost] at he
  simpa [readLiteralSign, seq, pop, literalFinish, r₁, r₀, Ne.symm hv.vo,
    Ne.symm hv.so, set_overwrite] using he

theorem copyLiteral_success {k : Nat} (source varReg output scratch : Fin (k + 1))
    (hv : LiteralValid source varReg output scratch) (r : Registers k)
    (hs : r scratch = []) (l : Literal) (rest : Word)
    (hi : readLiteral (r source) = some (l, rest)) :
    Exec (copyLiteral source varReg output scratch)
      (copyLiteral source varReg output scratch).start r
      ((r varReg).length + 7 * l.var + 15)
      (true, literalFinish source varReg output r l rest) := by
  have hi' := Complexity.SAT.readLiteral_eq_some hi
  cases l with
  | mk n sign =>
    have hh := readLiteralSign_success source varReg output scratch hv r hs sign n rest hi'
    cases sign with
    | false =>
      simpa [copyLiteral, peekCase, Nat.add_assoc] using
        exec_peekCase_zero source (stop k false)
          (readLiteralSign source varReg output scratch false)
          (readLiteralSign source varReg output scratch true) hi' hh
    | true =>
      simpa [copyLiteral, peekCase, Nat.add_assoc] using
        exec_peekCase_one source (stop k false)
          (readLiteralSign source varReg output scratch false)
          (readLiteralSign source varReg output scratch true) hi' hh


theorem copyLiteral_failure {k : Nat} (source varReg output scratch : Fin (k + 1))
    (hv : LiteralValid source varReg output scratch) (r : Registers k)
    (hi : readLiteral (r source) = none) :
    ∃ t out, t ≤ (r varReg).length + 2 * (r source).length + 7 ∧
      Exec (copyLiteral source varReg output scratch)
        (copyLiteral source varReg output scratch).start r t (false, out) := by
  cases hr : r source with
  | nil =>
    refine ⟨2, r, by omega, ?_⟩
    exact exec_peekCase_empty source (stop k false)
      (readLiteralSign source varReg output scratch false)
      (readLiteralSign source varReg output scratch true) hr (exec_stop k false r)
  | cons sign rest =>
    have hp : readNat rest = none := by
      cases hh : readNat rest with
      | none => rfl
      | some value => cases value; simp [readLiteral, hr, hh] at hi
    let r₀ := set r source rest
    let result := set (set r₀ source []) varReg (List.replicate rest.length true)
    have hparse : Exec (readUnary source varReg) (readUnary source varReg).start r₀
        ((r₀ varReg).length + 2 * rest.length + 4) (false, result) :=
      exec_readUnary_malformed source varReg hv.sv rest.length r₀
        (by simpa only [r₀, StackMachine.set_same] using readNat_none_eq hp)
    have hrest := exec_seq_failure (readUnary source varReg)
      (prependLiteral varReg output scratch sign) hparse
    have hpop : Exec (pop source) false r 2 (true, r₀) := by
      simpa [r₀, hr] using exec_pop source r
    have hbody := exec_seq (pop source)
      (seq (readUnary source varReg) (prependLiteral varReg output scratch sign)) hpop hrest
    have hbody' : Exec (readLiteralSign source varReg output scratch sign)
        (readLiteralSign source varReg output scratch sign).start r
        ((r varReg).length + 2 * rest.length + 6) (false, result) := by
      have ht : 2 + ((r₀ varReg).length + 2 * rest.length + 4) =
          (r varReg).length + 2 * rest.length + 6 := by
        simp [r₀, Ne.symm hv.sv]
        omega
      rw [ht] at hbody
      exact hbody
    refine ⟨(r varReg).length + 2 * rest.length + 7, result, by simp <;> omega, ?_⟩
    cases sign with
    | false =>
      simpa [copyLiteral, peekCase, Nat.add_assoc] using
        exec_peekCase_zero source (stop k false)
          (readLiteralSign source varReg output scratch false)
          (readLiteralSign source varReg output scratch true) hr hbody'
    | true =>
      simpa [copyLiteral, peekCase, Nat.add_assoc] using
        exec_peekCase_one source (stop k false)
          (readLiteralSign source varReg output scratch false)
          (readLiteralSign source varReg output scratch true) hr hbody'

abbrev Reg := Fin 8
def input : Reg := 0
def fresh : Reg := 1
def outer : Reg := 2
def inner : Reg := 3
def work : Reg := 4
def scratch : Reg := 5
def output : Reg := 6
def count : Reg := 7

abbrev ChainLiteralLabel := Sum PrependLiteralLabel
  (Sum ReadLiteralLabel (Sum Bool (Sum PrependLiteralLabel (Sum (Fin 5) Bool))))

/-- One original literal produces the implication clause
`z_(i+1) ∨ literal ∨ ¬z_i`, then increments the output-clause count. -/
def chainLiteral : Program 7 ChainLiteralLabel :=
  seq (prependLiteral fresh output scratch false)
    (seq (copyLiteral input work output scratch)
      (seq (increment fresh)
        (seq (prependLiteral fresh output scratch true)
          (seq (prependHeader output 3) (increment count)))))

def chainLiteralEncoding : Encoding ChainLiteralLabel :=
  prependLiteralEncoding.sum (copyLiteralEncoding.sum (Encoding.bool.sum
    (prependLiteralEncoding.sum ((Encoding.fin 4).sum Encoding.bool))))

abbrev implicationClause := ChainThreeSAT.implicationClause

def chainLiteralFinish (r : Registers 7) (l : Literal) (rest : Word) : Registers 7 :=
  set (set (set (set (set r input rest) work (List.replicate l.var true))
    fresh (true :: r fresh)) output
    (encodeClause (implicationClause (r fresh).length l) ++ r output))
    count (true :: r count)

theorem chainLiteral_success (r : Registers 7) (hs : r scratch = [])
    (l : Literal) (rest : Word) (hp : readLiteral (r input) = some (l, rest)) :
    Exec chainLiteral chainLiteral.start r
      ((r work).length + 7 * l.var + 10 * (r fresh).length + 45)
      (true, chainLiteralFinish r l rest) := by
  let r₀ := set r output (encodeLiteral ⟨(r fresh).length, false⟩ ++ r output)
  let r₁ := literalFinish input work output r₀ l rest
  let r₂ := set r₁ fresh (true :: r₁ fresh)
  let r₃ := set r₂ output (encodeLiteral ⟨(r₂ fresh).length, true⟩ ++ r₂ output)
  let r₄ := set r₃ output (writeNat 3 ++ r₃ output)
  have h₀ := exec_prependLiteral fresh output scratch (by decide) (by decide)
    (by decide) false r hs
  have hs₀ : r₀ scratch = [] := by simpa [r₀, scratch, output] using hs
  have hp₀ : readLiteral (r₀ input) = some (l, rest) := by simpa [r₀, input, output] using hp
  have hv : LiteralValid input work output scratch := by constructor <;> decide
  have h₁ := copyLiteral_success input work output scratch hv r₀ hs₀ l rest hp₀
  have h₂ := exec_push fresh true r₁
  have hs₂ : r₂ scratch = [] := by
    simpa [r₂, r₁, r₀, literalFinish, scratch, input, work, output, fresh] using hs
  have h₃ := exec_prependLiteral fresh output scratch (by decide) (by decide)
    (by decide) true r₂ hs₂
  have h₄ := exec_prependHeader output 3 r₃
  have h₅ := exec_push count true r₄
  have he := exec_seq (prependLiteral fresh output scratch false)
    (seq (copyLiteral input work output scratch)
      (seq (increment fresh) (seq (prependLiteral fresh output scratch true)
        (seq (prependHeader output 3) (increment count))))) h₀
    (exec_seq (copyLiteral input work output scratch)
      (seq (increment fresh) (seq (prependLiteral fresh output scratch true)
        (seq (prependHeader output 3) (increment count)))) h₁
      (exec_seq (increment fresh)
        (seq (prependLiteral fresh output scratch true)
          (seq (prependHeader output 3) (increment count))) h₂
        (exec_seq (prependLiteral fresh output scratch true)
          (seq (prependHeader output 3) (increment count)) h₃
          (exec_seq (prependHeader output 3) (increment count) h₄ h₅))))
  have htime : 5 * (r fresh).length + 8 +
      ((r₀ work).length + 7 * l.var + 15 +
        (2 + (5 * (r₂ fresh).length + 8 + (3 + 2 + 2)))) =
      (r work).length + 7 * l.var + 10 * (r fresh).length + 45 := by
    simp [r₂, r₁, r₀, literalFinish, fresh, input, work, output, Nat.mul_add]
    omega
  rw [htime] at he
  have hout : set r₄ count (true :: r₄ count) = chainLiteralFinish r l rest := by
    funext a
    by_cases hc : a = count
    · subst a
      simp [r₄, r₃, r₂, r₁, r₀, chainLiteralFinish, literalFinish, count, output,
        fresh, input, work]
    · by_cases ho : a = output
      · subst a
        simp [r₄, r₃, r₂, r₁, r₀, chainLiteralFinish, literalFinish, implicationClause, ChainThreeSAT.implicationClause,
          encodeClause, writeList, writeValues, ThreeSAT.pos, ThreeSAT.neg,
          output, count, fresh, input, work, List.append_assoc]
      · by_cases hf : a = fresh
        · subst a
          simp [r₄, r₃, r₂, r₁, r₀, chainLiteralFinish, literalFinish,
            fresh, count, output, input, work]
        · by_cases hw : a = work
          · subst a
            simp [r₄, r₃, r₂, r₁, r₀, chainLiteralFinish, literalFinish,
              work, fresh, count, output, input]
          · by_cases hi : a = input
            · subst a
              simp [r₄, r₃, r₂, r₁, r₀, chainLiteralFinish, literalFinish,
                input, work, fresh, count, output]
            · simp [r₄, r₃, r₂, r₁, r₀, chainLiteralFinish, literalFinish,
                StackMachine.set, hc, ho, hf, hw, hi]
  rw [hout] at he
  exact he


theorem chainLiteral_failure (r : Registers 7)
    (hs : r scratch = []) (hp : readLiteral (r input) = none) :
    ∃ t out, t ≤ (r work).length + 2 * (r input).length + 5 * (r fresh).length + 15 ∧
      Exec chainLiteral chainLiteral.start r t (false, out) := by
  let r₀ := set r output (encodeLiteral ⟨(r fresh).length, false⟩ ++ r output)
  have h₀ := exec_prependLiteral fresh output scratch (by decide) (by decide)
    (by decide) false r hs
  have hp₀ : readLiteral (r₀ input) = none := by simpa [r₀, input, output] using hp
  have hv : LiteralValid input work output scratch := by constructor <;> decide
  obtain ⟨t, out, ht, he⟩ := copyLiteral_failure input work output scratch hv r₀ hp₀
  have hfailed := exec_seq_failure (copyLiteral input work output scratch)
    (seq (increment fresh) (seq (prependLiteral fresh output scratch true)
      (seq (prependHeader output 3) (increment count)))) he
  have h := exec_seq (prependLiteral fresh output scratch false)
    (seq (copyLiteral input work output scratch)
      (seq (increment fresh) (seq (prependLiteral fresh output scratch true)
        (seq (prependHeader output 3) (increment count))))) h₀ hfailed
  refine ⟨5 * (r fresh).length + 8 + t, out, ?_, h⟩
  simp only [r₀, StackMachine.set_other _ (by decide : work ≠ output),
    StackMachine.set_other _ (by decide : input ≠ output)] at ht
  omega

@[simp] theorem chainFinish_input (r : Registers 7) (l : Literal) (rest : Word) :
    chainLiteralFinish r l rest input = rest := by
  simp [chainLiteralFinish, input, work, fresh, output, count]

@[simp] theorem chainFinish_work (r : Registers 7) (l : Literal) (rest : Word) :
    chainLiteralFinish r l rest work = List.replicate l.var true := by
  simp [chainLiteralFinish, input, work, fresh, output, count]

@[simp] theorem chainFinish_fresh (r : Registers 7) (l : Literal) (rest : Word) :
    chainLiteralFinish r l rest fresh = true :: r fresh := by
  simp [chainLiteralFinish, input, work, fresh, output, count]

@[simp] theorem chainFinish_output (r : Registers 7) (l : Literal) (rest : Word) :
    chainLiteralFinish r l rest output =
      encodeClause (implicationClause (r fresh).length l) ++ r output := by
  simp [chainLiteralFinish, input, work, fresh, output, count]

@[simp] theorem chainFinish_count (r : Registers 7) (l : Literal) (rest : Word) :
    chainLiteralFinish r l rest count = true :: r count := by
  simp [chainLiteralFinish]

@[simp] theorem chainFinish_inner (r : Registers 7) (l : Literal) (rest : Word) :
    chainLiteralFinish r l rest inner = r inner := by
  simp [chainLiteralFinish, inner, input, work, fresh, output, count]

@[simp] theorem chainFinish_outer (r : Registers 7) (l : Literal) (rest : Word) :
    chainLiteralFinish r l rest outer = r outer := by
  simp [chainLiteralFinish, outer, input, work, fresh, output, count]

@[simp] theorem chainFinish_scratch (r : Registers 7) (l : Literal) (rest : Word) :
    chainLiteralFinish r l rest scratch = r scratch := by
  simp [chainLiteralFinish, scratch, input, work, fresh, output, count]

structure Bounded (bound : Nat) (r : Registers 7) : Prop where
  input_le : (r input).length ≤ bound
  work_le : (r work).length ≤ bound
  scratch_eq : r scratch = []

theorem Bounded.literal {bound : Nat} {r : Registers 7} (h : Bounded bound r)
    (l : Literal) (rest : Word) (hp : readLiteral (r input) = some (l, rest)) :
    Bounded bound (chainLiteralFinish r l rest) := by
  have he := congrArg List.length (Complexity.SAT.readLiteral_eq_some hp)
  simp only [List.length_append, SATBounds.encodeLiteral_length] at he
  have hin := h.input_le
  constructor
  · simp only [chainFinish_input]; omega
  · simp only [chainFinish_work, List.length_replicate]; omega
  · simpa using h.scratch_eq

theorem Bounded.set_inner {bound : Nat} {r : Registers 7} (h : Bounded bound r)
    (xs : Word) : Bounded bound (set r inner xs) := by
  constructor
  · simpa [input, inner] using h.input_le
  · simpa [work, inner] using h.work_le
  · simpa [scratch, inner] using h.scratch_eq

/-- High-level partial semantics for the exact finite loop body. -/
def literalStep (r : Registers 7) : Option (Registers 7) := do
  let (l, rest) ← readLiteral (r input)
  pure (chainLiteralFinish r l rest)

def literalsStep : Nat → Registers 7 → Option (Registers 7)
  | 0, r => some r
  | n + 1, r => do
      let next ← literalStep (set r inner (List.replicate n true))
      literalsStep n next

def Realizes (expected : Option (Registers 7)) (b : Bool) (r : Registers 7) : Prop :=
  match expected with
  | none => b = false
  | some q => b = true ∧ r = q

theorem chainLiteral_runs (bound capacity : Nat) (r : Registers 7)
    (hb : Bounded bound r) (hc : (r fresh).length ≤ capacity) :
    ∃ t b out, t ≤ 8 * bound + 10 * capacity + 45 ∧
      Exec chainLiteral chainLiteral.start r t (b, out) ∧
      Realizes (literalStep r) b out := by
  cases hp : readLiteral (r input) with
  | none =>
    obtain ⟨t, out, ht, he⟩ := chainLiteral_failure r hb.scratch_eq hp
    refine ⟨t, false, out, ?_, he, ?_⟩
    · have hwork := hb.work_le; have hin := hb.input_le
      omega
    · simp [Realizes, literalStep, hp]
  | some pair =>
    obtain ⟨l, rest⟩ := pair
    have hlen := congrArg List.length (Complexity.SAT.readLiteral_eq_some hp)
    simp only [List.length_append, SATBounds.encodeLiteral_length] at hlen
    refine ⟨(r work).length + 7 * l.var + 10 * (r fresh).length + 45,
      true, chainLiteralFinish r l rest, ?_, chainLiteral_success r hb.scratch_eq l rest hp, ?_⟩
    · have hwork := hb.work_le; have hin := hb.input_le
      omega
    · simp [Realizes, literalStep, hp]

theorem literals_runs (bound capacity n : Nat) (r : Registers 7)
    (hb : Bounded bound r) (hr : r inner = List.replicate n true)
    (hc : (r fresh).length + n ≤ capacity) :
    ∃ t b out, t ≤ n * (8 * bound + 10 * capacity + 46) + 2 ∧
      Exec (whileCounter inner chainLiteral) (.inl false) r t (b, out) ∧
      Realizes (literalsStep n r) b out ∧
      (b = true → Bounded bound out ∧ out inner = [] ∧
        (out fresh).length = (r fresh).length + n ∧ out outer = r outer) := by
  induction n generalizing r with
  | zero =>
    refine ⟨2, true, r, by simp, exec_whileCounter_done inner chainLiteral r (by simpa using hr), ?_, ?_⟩
    · simp [Realizes, literalsStep]
    · intro _; exact ⟨hb, by simpa using hr, by omega, rfl⟩
  | succ n ih =>
    let r₀ := set r inner (List.replicate n true)
    have hb₀ := hb.set_inner (List.replicate n true)
    have hf₀ : (r₀ fresh).length = (r fresh).length := by simp [r₀, fresh, inner]
    have hi₀ : r₀ input = r input := by simp [r₀, input, inner]
    have hcons : r inner = true :: List.replicate n true := by simpa [List.replicate_succ] using hr
    obtain ⟨t, b, mid, ht, he, hspec⟩ := chainLiteral_runs bound capacity r₀ hb₀ (by omega)
    cases hp : readLiteral (r input) with
    | none =>
      have hbf : b = false := by simpa [Realizes, literalStep, hi₀, hp] using hspec
      subst b
      refine ⟨t + 1, false, mid, ?_, exec_whileCounter_failure inner chainLiteral hcons he, ?_, by simp⟩
      · have hm := Nat.mul_le_mul_right (8 * bound + 10 * capacity + 46) (Nat.le_succ n)
        rw [Nat.succ_mul]
        omega
      · simp [Realizes, literalsStep, literalStep, hi₀, hp, r₀]
    | some pair =>
      obtain ⟨l, rest⟩ := pair
      have hspec' : b = true ∧ mid = chainLiteralFinish r₀ l rest := by
        simpa [Realizes, literalStep, hi₀, hp] using hspec
      obtain ⟨rfl, rfl⟩ := hspec'
      have hp₀ : readLiteral (r₀ input) = some (l, rest) := by simpa [hi₀] using hp
      have hbm := hb₀.literal l rest hp₀
      have hinner : chainLiteralFinish r₀ l rest inner = List.replicate n true := by simp [r₀]
      have hfm : (chainLiteralFinish r₀ l rest fresh).length = (r fresh).length + 1 := by
        simp [hf₀]
      obtain ⟨s, b, out, hs, he', hspec', hout⟩ := ih (chainLiteralFinish r₀ l rest)
        hbm hinner (by omega)
      refine ⟨t + s + 1, b, out, ?_, exec_whileCounter_next inner chainLiteral hcons he he', ?_, ?_⟩
      · rw [Nat.succ_mul]
        omega
      · simpa [Realizes, literalsStep, literalStep, hi₀, hp, r₀] using hspec'
      · intro htrue
        obtain ⟨hbo, hio, hfo, hoo⟩ := hout htrue
        refine ⟨hbo, hio, by omega, ?_⟩
        rw [chainFinish_outer] at hoo
        simpa [r₀, outer, inner] using hoo


abbrev UnitLabel := Sum PrependLiteralLabel (Sum (Fin 3) Bool)

def emitUnit (sign : Bool) : Program 7 UnitLabel :=
  seq (prependLiteral fresh output scratch sign)
    (seq (prependHeader output 1) (increment count))

def emitUnitEncoding : Encoding UnitLabel :=
  prependLiteralEncoding.sum ((Encoding.fin 2).sum Encoding.bool)

def unitFinish (r : Registers 7) (sign : Bool) : Registers 7 :=
  set (set r output (encodeClause [⟨(r fresh).length, sign⟩] ++ r output))
    count (true :: r count)

theorem emitUnit_runs (sign : Bool) (r : Registers 7) (hs : r scratch = []) :
    Exec (emitUnit sign) (emitUnit sign).start r (5 * (r fresh).length + 13)
      (true, unitFinish r sign) := by
  let r₀ := set r output (encodeLiteral ⟨(r fresh).length, sign⟩ ++ r output)
  let r₁ := set r₀ output (writeNat 1 ++ r₀ output)
  have h₀ := exec_prependLiteral fresh output scratch (by decide) (by decide) (by decide) sign r hs
  have h₁ := exec_prependHeader output 1 r₀
  have h₂ := exec_push count true r₁
  have he := exec_seq (prependLiteral fresh output scratch sign)
    (seq (prependHeader output 1) (increment count)) h₀
    (exec_seq (prependHeader output 1) (increment count) h₁ h₂)
  have ho : set r₁ count (true :: r₁ count) = unitFinish r sign := by
    simp [unitFinish, r₁, r₀, encodeClause, writeList, writeValues, count, output,
      set_overwrite, List.append_assoc]
  rw [ho] at he
  have ht : 5 * (r fresh).length + 8 + (1 + 2 + 2) =
      5 * (r fresh).length + 13 := by omega
  rw [ht] at he
  exact he

@[simp] theorem unitFinish_output (r : Registers 7) (sign : Bool) :
    unitFinish r sign output = encodeClause [⟨(r fresh).length, sign⟩] ++ r output := by
  simp [unitFinish, output, count]

@[simp] theorem unitFinish_count (r : Registers 7) (sign : Bool) :
    unitFinish r sign count = true :: r count := by simp [unitFinish]

theorem unitFinish_frame (r : Registers 7) (sign : Bool) (j : Reg)
    (ho : j ≠ output) (hc : j ≠ count) : unitFinish r sign j = r j := by
  simp [unitFinish, ho, hc]

@[simp] theorem unitFinish_input (r : Registers 7) (sign : Bool) :
    unitFinish r sign input = r input := unitFinish_frame r sign input (by decide) (by decide)
@[simp] theorem unitFinish_fresh (r : Registers 7) (sign : Bool) :
    unitFinish r sign fresh = r fresh := unitFinish_frame r sign fresh (by decide) (by decide)
@[simp] theorem unitFinish_outer (r : Registers 7) (sign : Bool) :
    unitFinish r sign outer = r outer := unitFinish_frame r sign outer (by decide) (by decide)
@[simp] theorem unitFinish_inner (r : Registers 7) (sign : Bool) :
    unitFinish r sign inner = r inner := unitFinish_frame r sign inner (by decide) (by decide)
@[simp] theorem unitFinish_work (r : Registers 7) (sign : Bool) :
    unitFinish r sign work = r work := unitFinish_frame r sign work (by decide) (by decide)
@[simp] theorem unitFinish_scratch (r : Registers 7) (sign : Bool) :
    unitFinish r sign scratch = r scratch := unitFinish_frame r sign scratch (by decide) (by decide)

theorem Bounded.unit {bound : Nat} {r : Registers 7} (h : Bounded bound r)
    (sign : Bool) : Bounded bound (unitFinish r sign) := by
  constructor
  · simpa using h.input_le
  · simpa using h.work_le
  · simpa using h.scratch_eq

theorem Bounded.unary {bound : Nat} {r : Registers 7} (h : Bounded bound r)
    (n : Nat) (rest : Word) (hp : readNat (r input) = some (n, rest)) :
    Bounded bound (set (set r input rest) inner (List.replicate n true)) := by
  have he := congrArg List.length (Complexity.SAT.readNat_eq_some hp)
  simp only [List.length_append, SATBounds.writeNat_length] at he
  have hin := h.input_le
  constructor
  · simp only [StackMachine.set_other _ (by decide : input ≠ inner), StackMachine.set_same]
    omega
  · simpa [work, input, inner] using h.work_le
  · simpa [scratch, input, inner] using h.scratch_eq

theorem Bounded.increment_fresh {bound : Nat} {r : Registers 7} (h : Bounded bound r) :
    Bounded bound (set r fresh (true :: r fresh)) := by
  constructor
  · simpa [input, fresh] using h.input_le
  · simpa [work, fresh] using h.work_le
  · simpa [scratch, fresh] using h.scratch_eq

abbrev ClauseLabel := Sum (Sum Bool (Fin 4))
  (Sum UnitLabel (Sum (Sum Bool ChainLiteralLabel) (Sum UnitLabel Bool)))

def clause : Program 7 ClauseLabel :=
  seq (readUnary input inner) (seq (emitUnit true)
    (seq (whileCounter inner chainLiteral) (seq (emitUnit false) (increment fresh))))

def clauseEncoding : Encoding ClauseLabel :=
  readUnaryEncoding.sum (emitUnitEncoding.sum
    ((Encoding.bool.sum chainLiteralEncoding).sum (emitUnitEncoding.sum Encoding.bool)))

def clauseStep (r : Registers 7) : Option (Registers 7) := do
  let (n, rest) ← readNat (r input)
  let q := unitFinish (set (set r input rest) inner (List.replicate n true)) true
  let out ← literalsStep n q
  pure (set (unitFinish out false) fresh (true :: out fresh))

def clauseBudget (bound capacity : Nat) :=
  bound * (8 * bound + 10 * capacity + 46) + 3 * bound + 10 * capacity + 34

theorem clause_runs (bound capacity : Nat) (r : Registers 7)
    (hb : Bounded bound r) (hi : (r inner).length ≤ bound)
    (hc : (r fresh).length + bound ≤ capacity) :
    ∃ t b out, t ≤ clauseBudget bound capacity ∧
      Exec clause clause.start r t (b, out) ∧ Realizes (clauseStep r) b out ∧
      (b = true → Bounded bound out ∧ out inner = [] ∧
        (out fresh).length ≤ (r fresh).length + bound + 1 ∧ out outer = r outer) := by
  cases hp : readNat (r input) with
  | none =>
    let out := set (set r input []) inner (List.replicate (r input).length true)
    have he : Exec (readUnary input inner) (readUnary input inner).start r
        ((r inner).length + 2 * (r input).length + 4) (false, out) :=
      exec_readUnary_malformed input inner (by decide) (r input).length r (readNat_none_eq hp)
    have hf := exec_seq_failure (readUnary input inner)
      (seq (emitUnit true) (seq (whileCounter inner chainLiteral)
        (seq (emitUnit false) (increment fresh)))) he
    refine ⟨_, false, out, ?_, hf, ?_, by simp⟩
    · have hh := hb.input_le
      unfold clauseBudget
      omega
    · simp [Realizes, clauseStep, hp]
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    have hlen := congrArg List.length (Complexity.SAT.readNat_eq_some hp)
    simp only [List.length_append, SATBounds.writeNat_length] at hlen
    have hn : n ≤ bound := by have h := hb.input_le; omega
    let r₀ := set (set r input rest) inner (List.replicate n true)
    let r₁ := unitFinish r₀ true
    have hb₀ := hb.unary n rest hp
    have hb₁ := hb₀.unit true
    have hinner : r₁ inner = List.replicate n true := by simp [r₁, r₀]
    have hfresh : r₁ fresh = r fresh := by
      simp only [r₁, unitFinish_fresh, r₀,
        StackMachine.set_other _ (by decide : fresh ≠ inner),
        StackMachine.set_other _ (by decide : fresh ≠ input)]
    have houter : r₁ outer = r outer := by
      simp only [r₁, unitFinish_outer, r₀,
        StackMachine.set_other _ (by decide : outer ≠ inner),
        StackMachine.set_other _ (by decide : outer ≠ input)]
    have hread := exec_readUnary_encoded input inner (by decide) n rest r
      (Complexity.SAT.readNat_eq_some hp)
    have hstart := emitUnit_runs true r₀ hb₀.scratch_eq
    obtain ⟨t, b, mid, ht, he, hspec, hsuccess⟩ := literals_runs bound capacity n r₁ hb₁
      hinner (by simpa [hfresh] using Nat.le_trans (Nat.add_le_add_left hn _) hc)
    cases hex : literalsStep n r₁ with
    | none =>
      have hfalse : b = false := by simpa [Realizes, hex] using hspec
      subst b
      have hfailed := exec_seq_failure (whileCounter inner chainLiteral)
        (seq (emitUnit false) (increment fresh)) he
      have hfull := exec_seq (readUnary input inner)
        (seq (emitUnit true) (seq (whileCounter inner chainLiteral)
          (seq (emitUnit false) (increment fresh)))) hread
        (exec_seq (emitUnit true) (seq (whileCounter inner chainLiteral)
          (seq (emitUnit false) (increment fresh))) hstart hfailed)
      refine ⟨_, false, mid, ?_, hfull, ?_, by simp⟩
      · have hm := Nat.mul_le_mul_right (8 * bound + 10 * capacity + 46) hn
        have hf : (r₀ fresh).length ≤ capacity := by
          simp only [r₀, StackMachine.set_other _ (by decide : fresh ≠ inner),
            StackMachine.set_other _ (by decide : fresh ≠ input)]
          omega
        unfold clauseBudget
        omega
      · simp only [clauseStep, hp]
        change Realizes ((literalsStep n r₁).bind _) false mid
        simp [hex, Realizes]
    | some q =>
      have hs : b = true ∧ mid = q := by simpa [Realizes, hex] using hspec
      obtain ⟨rfl, rfl⟩ := hs
      obtain ⟨hbm, him, hfm, hom⟩ := hsuccess rfl
      have hfmcap : (mid fresh).length ≤ capacity := by rw [hfm, hfresh] <;> omega
      let r₂ := unitFinish mid false
      let out := set r₂ fresh (true :: mid fresh)
      have hend := emitUnit_runs false mid hbm.scratch_eq
      have hinc : Exec (increment fresh) (increment fresh).start r₂ 2 (true, out) := by
        change Exec (push fresh true) false r₂ 2 (true, out)
        simpa only [out, r₂, unitFinish_fresh] using exec_push fresh true r₂
      have hfull := exec_seq (readUnary input inner)
        (seq (emitUnit true) (seq (whileCounter inner chainLiteral)
          (seq (emitUnit false) (increment fresh)))) hread
        (exec_seq (emitUnit true) (seq (whileCounter inner chainLiteral)
          (seq (emitUnit false) (increment fresh))) hstart
          (exec_seq (whileCounter inner chainLiteral) (seq (emitUnit false) (increment fresh)) he
            (exec_seq (emitUnit false) (increment fresh) hend hinc)))
      refine ⟨_, true, out, ?_, hfull, ?_, ?_⟩
      · have hm := Nat.mul_le_mul_right (8 * bound + 10 * capacity + 46) hn
        have hf : (r₀ fresh).length ≤ capacity := by
          simp only [r₀, StackMachine.set_other _ (by decide : fresh ≠ inner),
            StackMachine.set_other _ (by decide : fresh ≠ input)]
          omega
        unfold clauseBudget
        omega
      · simp only [clauseStep, hp]
        change Realizes ((literalsStep n r₁).bind _) true out
        simp [hex, Realizes, out, r₂]
      · intro _
        have hbo := (hbm.unit false).increment_fresh
        refine ⟨by simpa [out, r₂] using hbo, ?_, ?_, ?_⟩
        · simpa only [out, StackMachine.set_other _ (by decide : inner ≠ fresh),
            r₂, unitFinish_inner] using him
        · simp only [out, StackMachine.set_same, List.length_cons]
          rw [hfm, hfresh]
          omega
        · simpa only [out, StackMachine.set_other _ (by decide : outer ≠ fresh),
            r₂, unitFinish_outer] using hom.trans houter


def clausesStep : Nat → Registers 7 → Option (Registers 7)
  | 0, r => some r
  | n + 1, r => do
      let next ← clauseStep (set r outer (List.replicate n true))
      clausesStep n next

theorem Bounded.set_outer {bound : Nat} {r : Registers 7} (h : Bounded bound r)
    (xs : Word) : Bounded bound (set r outer xs) := by
  constructor
  · simpa [input, outer] using h.input_le
  · simpa [work, outer] using h.work_le
  · simpa [scratch, outer] using h.scratch_eq

theorem clauses_runs (bound capacity n : Nat) (r : Registers 7)
    (hb : Bounded bound r) (hr : r outer = List.replicate n true)
    (hi : (r inner).length ≤ bound)
    (hc : (r fresh).length + n * (bound + 1) + bound ≤ capacity) :
    ∃ t b out, t ≤ n * (clauseBudget bound capacity + 1) + 2 ∧
      Exec (whileCounter outer clause) (.inl false) r t (b, out) ∧
      Realizes (clausesStep n r) b out ∧
      (b = true → Bounded bound out ∧ out outer = [] ∧
        (out fresh).length ≤ (r fresh).length + n * (bound + 1) ∧
        (out inner).length ≤ bound) := by
  induction n generalizing r with
  | zero =>
    refine ⟨2, true, r, by simp, exec_whileCounter_done outer clause r (by simpa using hr), ?_, ?_⟩
    · simp [Realizes, clausesStep]
    · intro _; exact ⟨hb, by simpa using hr, by omega, hi⟩
  | succ n ih =>
    let r₀ := set r outer (List.replicate n true)
    have hb₀ := hb.set_outer (List.replicate n true)
    have hf₀ : r₀ fresh = r fresh := by simp [r₀, fresh, outer]
    have hi₀ : r₀ inner = r inner := by simp [r₀, inner, outer]
    have hcons : r outer = true :: List.replicate n true := by simpa [List.replicate_succ] using hr
    obtain ⟨t, b, mid, ht, he, hspec, hsuccess⟩ := clause_runs bound capacity r₀ hb₀
      (by simpa [hi₀] using hi) (by simp only [hf₀]; omega)
    cases hp : clauseStep r₀ with
    | none =>
      have hbf : b = false := by simpa [Realizes, hp] using hspec
      subst b
      refine ⟨t + 1, false, mid, ?_, exec_whileCounter_failure outer clause hcons he, ?_, by simp⟩
      · rw [Nat.succ_mul] <;> omega
      · change Realizes ((clauseStep r₀).bind (clausesStep n)) false mid
        simp [Realizes, hp]
    | some q =>
      have hspec' : b = true ∧ mid = q := by simpa [Realizes, hp] using hspec
      obtain ⟨rfl, rfl⟩ := hspec'
      obtain ⟨hbm, him, hfm, hom⟩ := hsuccess rfl
      have houter : mid outer = List.replicate n true := by simpa [r₀] using hom
      have hroom : (mid fresh).length + n * (bound + 1) + bound ≤ capacity := by
        rw [Nat.succ_mul] at hc
        rw [hf₀] at hfm
        omega
      obtain ⟨s, b, out, hs, he', hspec', hout⟩ := ih mid hbm houter (by simp [him]) hroom
      refine ⟨t + s + 1, b, out, ?_, exec_whileCounter_next outer clause hcons he he', ?_, ?_⟩
      · rw [Nat.succ_mul] <;> omega
      · change Realizes ((clauseStep r₀).bind (clausesStep n)) b out
        simpa [Realizes, hp] using hspec'
      · intro htrue
        obtain ⟨hbo, hoo, hfo, hio⟩ := hout htrue
        refine ⟨hbo, hoo, ?_, hio⟩
        rw [Nat.succ_mul]
        rw [hf₀] at hfm
        omega

def testEmpty (j : Reg) : Program 7 (Fin 3) where
  start := 0
  code q := if q = 0 then .peek j 1 2 2
    else if q = 1 then .halt true else .halt false

theorem exec_testEmpty (j : Reg) (r : Registers 7) :
    Exec (testEmpty j) 0 r 2 ((r j).isEmpty, r) := by
  cases hr : r j with
  | nil =>
    apply Exec.next (q' := 1) (r' := r)
    · simp [StackProgram.step, testEmpty, hr, StackMachine.branch]
    · exact .halt (by simp [StackProgram.step, testEmpty])
  | cons b rest =>
    apply Exec.next (q' := 2) (r' := r)
    · cases b <;> simp [StackProgram.step, testEmpty, hr, StackMachine.branch]
    · exact .halt (by simp [StackProgram.step, testEmpty])

abbrev ParseCNFLabel := Sum (Sum Bool (Fin 4)) (Sum (Sum Bool ClauseLabel) (Fin 3))

def parseCNF : Program 7 ParseCNFLabel :=
  seq (readUnary input outer) (seq (whileCounter outer clause) (testEmpty input))

def parseCNFEncoding : Encoding ParseCNFLabel :=
  readUnaryEncoding.sum ((Encoding.bool.sum clauseEncoding).sum (Encoding.fin 2))

def parseCNFStep (r : Registers 7) : Option (Registers 7) := do
  let (n, rest) ← readNat (r input)
  let out ← clausesStep n (set (set r input rest) outer (List.replicate n true))
  if (out input).isEmpty then some out else none

def parseBudget (bound capacity : Nat) :=
  bound * (clauseBudget bound capacity + 1) + 3 * bound + 8

theorem parseCNF_runs (bound capacity : Nat) (r : Registers 7)
    (hb : Bounded bound r) (hi : (r inner).length ≤ bound) (ho : (r outer).length ≤ bound)
    (hc : (r fresh).length + bound * (bound + 1) + bound ≤ capacity) :
    ∃ t b out, t ≤ parseBudget bound capacity ∧
      Exec parseCNF parseCNF.start r t (b, out) ∧ Realizes (parseCNFStep r) b out ∧
      (b = true → Bounded bound out ∧ out input = []) := by
  cases hp : readNat (r input) with
  | none =>
    let out := set (set r input []) outer (List.replicate (r input).length true)
    have he : Exec (readUnary input outer) (readUnary input outer).start r
        ((r outer).length + 2 * (r input).length + 4) (false, out) :=
      exec_readUnary_malformed input outer (by decide) (r input).length r (readNat_none_eq hp)
    have hf := exec_seq_failure (readUnary input outer)
      (seq (whileCounter outer clause) (testEmpty input)) he
    refine ⟨_, false, out, ?_, hf, ?_, by simp⟩
    · have hh := hb.input_le
      unfold parseBudget
      omega
    · simp [Realizes, parseCNFStep, hp]
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    have hlen := congrArg List.length (Complexity.SAT.readNat_eq_some hp)
    simp only [List.length_append, SATBounds.writeNat_length] at hlen
    have hn : n ≤ bound := by have h := hb.input_le; omega
    let r₀ := set (set r input rest) outer (List.replicate n true)
    have hb₀ : Bounded bound r₀ := by
      constructor
      · simp only [r₀, StackMachine.set_other _ (by decide : input ≠ outer), StackMachine.set_same]
        have hh := hb.input_le; omega
      · simpa [r₀, work, input, outer] using hb.work_le
      · simpa [r₀, scratch, input, outer] using hb.scratch_eq
    have hi₀ : (r₀ inner).length ≤ bound := by simpa [r₀, inner, input, outer] using hi
    have hf₀ : r₀ fresh = r fresh := by simp [r₀, fresh, input, outer]
    have hc₀ : (r₀ fresh).length + n * (bound + 1) + bound ≤ capacity := by
      rw [hf₀]
      have hm := Nat.mul_le_mul_right (bound + 1) hn
      omega
    have hread := exec_readUnary_encoded input outer (by decide) n rest r
      (Complexity.SAT.readNat_eq_some hp)
    obtain ⟨t, b, mid, ht, he, hspec, hsuccess⟩ := clauses_runs bound capacity n r₀ hb₀
      (by simp [r₀]) hi₀ hc₀
    cases hex : clausesStep n r₀ with
    | none =>
      have hfalse : b = false := by simpa [Realizes, hex] using hspec
      subst b
      have hfailed := exec_seq_failure (whileCounter outer clause) (testEmpty input) he
      have hfull := exec_seq (readUnary input outer)
        (seq (whileCounter outer clause) (testEmpty input)) hread hfailed
      refine ⟨_, false, mid, ?_, hfull, ?_, by simp⟩
      · have hm := Nat.mul_le_mul_right (clauseBudget bound capacity + 1) hn
        unfold parseBudget
        omega
      · simp only [parseCNFStep, hp]
        change Realizes ((clausesStep n r₀).bind _) false mid
        simp [hex, Realizes]
    | some q =>
      have hs : b = true ∧ mid = q := by simpa [Realizes, hex] using hspec
      obtain ⟨rfl, rfl⟩ := hs
      obtain ⟨hbm, _, _, _⟩ := hsuccess rfl
      have hend := exec_testEmpty input mid
      have hfull := exec_seq (readUnary input outer)
        (seq (whileCounter outer clause) (testEmpty input)) hread
        (exec_seq (whileCounter outer clause) (testEmpty input) he hend)
      refine ⟨_, (mid input).isEmpty, mid, ?_, hfull, ?_, ?_⟩
      · have hm := Nat.mul_le_mul_right (clauseBudget bound capacity + 1) hn
        unfold parseBudget
        omega
      · simp only [parseCNFStep, hp]
        change Realizes ((clausesStep n r₀).bind _) (mid input).isEmpty mid
        simp only [hex, Option.bind_some]
        cases hh : (mid input).isEmpty <;> simp [Realizes]
      · intro hh
        exact ⟨hbm, List.isEmpty_iff.mp hh⟩


/-- Send each terminal decision to an explicit finite continuation. -/
def branchResult {k : Nat} {A B C : Type} (p : Program k A)
    (yes : Program k B) (no : Program k C) : Program k (Sum A (Sum B C)) where
  start := .inl p.start
  code q := match q with
    | .inl a => mapOp Sum.inl
        (fun b => if b then .goto (.inr (.inl yes.start)) else .goto (.inr (.inr no.start))) (p.code a)
    | .inr (.inl b) => mapOp (fun b => .inr (.inl b)) Op.halt (yes.code b)
    | .inr (.inr c) => mapOp (fun c => .inr (.inr c)) Op.halt (no.code c)

theorem branchResult_step {k : Nat} {A B C : Type} (p : Program k A)
    (yes : Program k B) (no : Program k C) (q : A) (r : Registers k) :
    StackProgram.step (branchResult p yes no) (.inl q) r =
      match StackProgram.step p q r with
      | .inl (b, out) => .inr ((if b then .inr (.inl yes.start) else .inr (.inr no.start)), out)
      | .inr (next, out) => .inr (.inl next, out) := by
  cases hp : p.code q with
  | halt b => cases b <;> simp [StackProgram.step, branchResult, mapOp, hp]
  | goto a => simp [StackProgram.step, branchResult, mapOp, hp]
  | push j b a => simp [StackProgram.step, branchResult, mapOp, hp]
  | pop j a b c => simp [StackProgram.step, branchResult, mapOp, hp, branch_map]
  | peek j a b c => simp [StackProgram.step, branchResult, mapOp, hp, branch_map]

theorem exec_branchResult_true {k : Nat} {A B C : Type} (p : Program k A)
    (yes : Program k B) (no : Program k C) {q r t middle s result}
    (he : Exec p q r t (true, middle)) (hy : Exec yes yes.start middle s result) :
    Exec (branchResult p yes no) (.inl q) r (t + s) result := by
  apply exec_link p (branchResult p yes no) Sum.inl he
  · intro a r a' r' hh
    rw [branchResult_step, hh]
  · intro a r hh
    have hr : r = middle := by
      cases hp : p.code a <;> simp [StackProgram.step, hp] at hh
      exact hh.2
    subst r
    apply Exec.next (q' := .inr (.inl yes.start)) (r' := middle)
    · simp [branchResult_step, hh]
    · exact exec_embed yes (branchResult p yes no) (fun b => .inr (.inl b))
        (by intro b; rfl) hy

theorem exec_branchResult_false {k : Nat} {A B C : Type} (p : Program k A)
    (yes : Program k B) (no : Program k C) {q r t middle s result}
    (he : Exec p q r t (false, middle)) (hn : Exec no no.start middle s result) :
    Exec (branchResult p yes no) (.inl q) r (t + s) result := by
  apply exec_link p (branchResult p yes no) Sum.inl he
  · intro a r a' r' hh
    rw [branchResult_step, hh]
  · intro a r hh
    have hr : r = middle := by
      cases hp : p.code a <;> simp [StackProgram.step, hp] at hh
      exact hh.2
    subst r
    apply Exec.next (q' := .inr (.inr no.start)) (r' := middle)
    · simp [branchResult_step, hh]
    · exact exec_embed no (branchResult p yes no) (fun c => .inr (.inr c))
        (by intro c; rfl) hn

abbrev SuccessLabel := Sum PrependNatLabel (Sum Bool (Sum (Fin 4) (Fin 6)))
def finishSuccess : Program 7 SuccessLabel :=
  seq (prependNat count output scratch) (copy output input scratch)
def finishSuccessEncoding : Encoding SuccessLabel := prependNatEncoding.sum copyMapEncoding

def successFinish (r : Registers 7) : Registers 7 :=
  set (set r output (writeNat (r count).length ++ r output)) input
    (writeNat (r count).length ++ r output)

def successTime (r : Registers 7) :=
  (r input).length + 10 * (r count).length + 5 * (r output).length + 17

theorem finishSuccess_runs (r : Registers 7) (hs : r scratch = []) :
    Exec finishSuccess finishSuccess.start r (successTime r) (true, successFinish r) := by
  let r₀ := set r output (writeNat (r count).length ++ r output)
  have h₀ := exec_prependNat count output scratch (by decide) (by decide) (by decide) r hs
  have hs₀ : r₀ scratch = [] := by simpa [r₀, scratch, output] using hs
  have h₁ := exec_copy output input scratch (by decide) (by decide) (by decide) r₀ hs₀
  have he := exec_seq (prependNat count output scratch) (copy output input scratch) h₀ h₁
  have ht : 5 * (r count).length + 6 +
      ((r₀ input).length + 5 * (r₀ output).length + 6) = successTime r := by
    simp [r₀, input, output, successTime, SATBounds.writeNat_length, Nat.mul_add]
    omega
  rw [ht] at he
  exact he

abbrev FailureLabel := Sum Bool (Fin 4)
def finishFailure : Program 7 FailureLabel :=
  seq (clear input) (prependWord input (encode [[]]))
def finishFailureEncoding : Encoding FailureLabel := Encoding.bool.sum (Encoding.fin 3)

theorem finishFailure_runs (r : Registers 7) :
    Exec finishFailure finishFailure.start r ((r input).length + 6)
      (true, set r input (encode [[]])) := by
  have he := exec_seq (clear input) (prependWord input (encode [[]]))
    (exec_clear input r) (exec_prependWord input (encode [[]]) (set r input []))
  have ho : set (set r input []) input (encode [[]] ++ (set r input []) input) =
      set r input (encode [[]]) := by simp [set_overwrite]
  rw [ho] at he
  have ht : (r input).length + 2 + ((encode [[]]).length + 1) =
      (r input).length + 6 := by rfl
  rw [ht] at he
  exact he

abbrev TransformLabel := Sum ParseCNFLabel (Sum SuccessLabel FailureLabel)
def transform : Program 7 TransformLabel := branchResult parseCNF finishSuccess finishFailure
def transformEncoding : Encoding TransformLabel :=
  parseCNFEncoding.sum (finishSuccessEncoding.sum finishFailureEncoding)

def transformedWord (r : Registers 7) : Word :=
  match parseCNFStep r with
  | none => encode [[]]
  | some out => writeNat (out count).length ++ out output

theorem exec_length_le {k : Nat} {L : Type} (p : Program k L) (e : Encoding L)
    {q r t result} (he : Exec p q r t result) (bound : Nat)
    (hb : ∀ j, (r j).length ≤ bound) : ∀ j, (result.2 j).length ≤ bound + t :=
  StackMachine.run_length_le (compile p e) t ⟨e.encode q, r⟩ result
    (compile_exec e he) bound hb

def transformBudget (bound capacity : Nat) := 16 * parseBudget bound capacity + 15 * bound + 17

theorem transform_runs (bound capacity : Nat) (r : Registers 7)
    (hs : r scratch = []) (hb : ∀ j, (r j).length ≤ bound)
    (hc : (r fresh).length + bound * (bound + 1) + bound ≤ capacity) :
    ∃ t out, t ≤ transformBudget bound capacity ∧
      Exec transform transform.start r t (true, out) ∧ out input = transformedWord r := by
  have hbounded : Bounded bound r := ⟨hb input, hb work, hs⟩
  obtain ⟨t, b, mid, ht, he, hspec, hsuccess⟩ := parseCNF_runs bound capacity r hbounded
    (hb inner) (hb outer) hc
  have hsize := exec_length_le parseCNF parseCNFEncoding he bound hb
  cases hp : parseCNFStep r with
  | none =>
    have hfalse : b = false := by simpa [Realizes, hp] using hspec
    subst b
    have hfull := exec_branchResult_false parseCNF finishSuccess finishFailure he (finishFailure_runs mid)
    refine ⟨t + ((mid input).length + 6), set mid input (encode [[]]), ?_, hfull, ?_⟩
    · have hi := hsize input
      change (mid input).length ≤ bound + t at hi
      unfold transformBudget
      omega
    · simp [transformedWord, hp]
  | some q =>
    have hs : b = true ∧ mid = q := by simpa [Realizes, hp] using hspec
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨hbm, him⟩ := hsuccess rfl
    have hfull := exec_branchResult_true parseCNF finishSuccess finishFailure he
      (finishSuccess_runs mid hbm.scratch_eq)
    refine ⟨t + successTime mid, successFinish mid, ?_, hfull, ?_⟩
    · have hn := hsize count
      have ho := hsize output
      change (mid count).length ≤ bound + t at hn
      change (mid output).length ≤ bound + t at ho
      simp only [successTime, him, List.length_nil, Nat.zero_add]
      unfold transformBudget
      omega
    · simp [successFinish, transformedWord, hp]

abbrev ReducerLabel := Sum (Sum Bool (Sum (Fin 4) (Fin 6))) TransformLabel

def reducer : Program 7 ReducerLabel := seq (length input fresh scratch) transform

def reducerEncoding : Encoding ReducerLabel := copyMapEncoding.sum transformEncoding

def initialRegisters (word : Word) : Registers 7 := fun j => if j = input then word else []

def preparedRegisters (word : Word) : Registers 7 :=
  set (initialRegisters word) fresh (List.replicate word.length true)

def reduceWord (word : Word) : Word := transformedWord (preparedRegisters word)

def capacity (n : Nat) := n + n * (n + 1) + n

def reducerBudget (n : Nat) := 5 * n + 6 + transformBudget n (capacity n)

theorem reducer_runs (word : Word) :
    ∃ t out, t ≤ reducerBudget word.length ∧
      Exec reducer reducer.start (initialRegisters word) t (true, out) ∧
      out input = reduceWord word := by
  have hs : initialRegisters word scratch = [] := by simp [initialRegisters, scratch, input]
  have hinit := exec_length input fresh scratch (by decide) (by decide) (by decide)
    (initialRegisters word) hs
  have ht : ((initialRegisters word) fresh).length + 5 * ((initialRegisters word) input).length + 6 =
      5 * word.length + 6 := by simp [initialRegisters, fresh, input]
  rw [ht] at hinit
  have hinit' : Exec (length input fresh scratch) (length input fresh scratch).start
      (initialRegisters word) (5 * word.length + 6) (true, preparedRegisters word) := by
    change Exec (length input fresh scratch) (.inl false)
      (initialRegisters word) (5 * word.length + 6) (true, preparedRegisters word)
    simpa [preparedRegisters, initialRegisters, input] using hinit
  have hs' : preparedRegisters word scratch = [] := by
    simp [preparedRegisters, initialRegisters, scratch, fresh, input]
  have hbound : ∀ j, (preparedRegisters word j).length ≤ word.length := by
    intro j
    by_cases hf : j = fresh
    · subst j; simp [preparedRegisters]
    · by_cases hi : j = input
      · subst j; simp [preparedRegisters, initialRegisters, input, fresh]
      · simp [preparedRegisters, initialRegisters, hf, hi]
  have hcap : ((preparedRegisters word) fresh).length + word.length * (word.length + 1) + word.length ≤
      capacity word.length := by simp [preparedRegisters, capacity]
  obtain ⟨t, out, ht, he, ho⟩ := transform_runs word.length (capacity word.length)
    (preparedRegisters word) hs' hbound hcap
  refine ⟨5 * word.length + 6 + t, out, ?_, exec_seq (length input fresh scratch) transform hinit' he, ho⟩
  unfold reducerBudget
  omega


theorem reducerBudget_polynomial (n : Nat) : reducerBudget n ≤ 4096 * (n + 1) ^ 4 := by
  simp only [reducerBudget, transformBudget, parseBudget, clauseBudget, capacity,
    Nat.pow_succ, Nat.pow_zero, Nat.mul_one, Nat.mul_add, Nat.add_mul, Nat.one_mul,
    Nat.add_assoc, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  simp only [← Nat.mul_assoc, Nat.reduceMul]
  omega

def machine : StackMachine.Machine := compile reducer reducerEncoding

theorem machine_runs (word : Word) :
    ∃ out, StackMachine.runInput machine (4096 * (word.length + 1) ^ 4) word =
      some (true, out) ∧ StackMachine.output out = reduceWord word := by
  obtain ⟨t, out, ht, he, ho⟩ := reducer_runs word
  have hr := compile_exec reducerEncoding he
  have hbound := Nat.le_trans ht (reducerBudget_polynomial word.length)
  have hm := StackMachine.run_mono machine hbound
    ⟨reducerEncoding.encode reducer.start, initialRegisters word⟩ (true, out) hr
  refine ⟨out, ?_, ?_⟩
  · exact hm
  · exact ho

end Complexity.StackThreeSAT
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackThreeSATSemantics.lean` (module `CobhamLean.Vendor.Complexity.StackThreeSATSemantics`). Core-only source: compatibility preamble. 17 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackThreeSATSemantics.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-! The checked stack parser's exact register semantics implements the proved
implication-chain reduction, including rejection of malformed encoded inputs. -/

@[expose] public section

namespace Complexity.StackThreeSATSemantics

open Complexity.SAT Complexity.ThreeSAT
open Complexity.StackThreeSAT
open Complexity.StackMachine (Registers set)

theorem writeValues_append {α : Type} (enc : α → Word) (xs ys : List α) :
    writeValues enc (xs ++ ys) = writeValues enc xs ++ writeValues enc ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [writeValues, ih, List.append_assoc]

def implications (n : Nat) : Clause → CNF
  | [] => []
  | l :: rest => implications (n + 1) rest ++ [ChainThreeSAT.implicationClause n l]

theorem chainEnd_eq (n : Nat) (c : Clause) :
    ChainThreeSAT.chainEnd n c = [[neg (n + c.length)]] ++ implications n c := by
  induction c generalizing n with
  | nil => simp [ChainThreeSAT.chainEnd, implications]
  | cons l c ih =>
    simp [ChainThreeSAT.chainEnd, implications, ih, Nat.add_left_comm, Nat.add_comm]

theorem literalsStep_failure (n : Nat) (r : Registers 7)
    (hp : readMany readLiteral n (r input) = none) : literalsStep n r = none := by
  induction n generalizing r with
  | zero => simp [readMany] at hp
  | succ n ih =>
    cases hl : readLiteral (r input) with
    | none => simp [literalsStep, literalStep, input, StackThreeSAT.inner, hl] at *
    | some pair =>
      obtain ⟨l, tail⟩ := pair
      let r' := chainLiteralFinish (set r StackThreeSAT.inner (List.replicate n true)) l tail
      have hin : r' input = tail := by simp [r']
      have ht : readMany readLiteral n tail = none := by
        cases hm : readMany readLiteral n tail with
        | none => rfl
        | some result => obtain ⟨c, rest⟩ := result; simp [readMany, hl, hm] at hp
      have hi := ih r' (by simpa [hin] using ht)
      simpa [literalsStep, literalStep, r', StackMachine.set_other _ (by decide : input ≠ StackThreeSAT.inner), hl] using hi

theorem literalsStep_success (n : Nat) (r : Registers 7) (c : Clause) (rest : Word)
    (hp : readMany readLiteral n (r input) = some (c, rest)) :
    ∃ out, literalsStep n r = some out ∧ out input = rest ∧
      (out fresh).length = (r fresh).length + c.length ∧
      (out count).length = (r count).length + c.length ∧
      out output = writeValues encodeClause (implications (r fresh).length c) ++ r output := by
  induction n generalizing r c rest with
  | zero =>
    have hc : c = [] ∧ rest = r input := by
      simpa [readMany, Prod.mk.injEq, eq_comm] using hp
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨r, rfl, rfl, by simp, by simp, by simp [implications, writeValues]⟩
  | succ n ih =>
    cases hl : readLiteral (r input) with
    | none => simp [readMany, hl] at hp
    | some pair =>
      obtain ⟨l, tail⟩ := pair
      cases hm : readMany readLiteral n tail with
      | none => simp [readMany, hl, hm] at hp
      | some result =>
        obtain ⟨cs, final⟩ := result
        have hc : c = l :: cs ∧ rest = final := by
          simpa [readMany, hl, hm, Prod.mk.injEq, eq_comm] using hp
        obtain ⟨rfl, rfl⟩ := hc
        let r' := chainLiteralFinish (set r StackThreeSAT.inner (List.replicate n true)) l tail
        have hin : r' input = tail := by simp [r']
        obtain ⟨out, he, hi, hf, hk, ho⟩ := ih r' cs _ (by simpa [hin] using hm)
        refine ⟨out, ?_, hi, ?_, ?_, ?_⟩
        · simpa [literalsStep, literalStep, r', StackMachine.set_other _ (by decide : input ≠ StackThreeSAT.inner), hl] using he
        · simp only [r', chainFinish_fresh, StackMachine.set_other _ (by decide : fresh ≠ StackThreeSAT.inner), List.length_cons] at hf
          simp only [List.length_cons]
          omega
        · simp only [r', chainFinish_count, StackMachine.set_other _ (by decide : count ≠ StackThreeSAT.inner), List.length_cons] at hk
          simp only [List.length_cons]
          omega
        · simp only [r', chainFinish_output, chainFinish_fresh,
            StackMachine.set_other _ (by decide : fresh ≠ StackThreeSAT.inner),
            StackMachine.set_other _ (by decide : output ≠ StackThreeSAT.inner), List.length_cons] at ho
          simpa [implications, writeValues_append, writeValues, implicationClause, List.append_assoc] using ho

theorem clauseStep_failure (r : Registers 7) (hp : readClause (r input) = none) :
    clauseStep r = none := by
  cases hn : readNat (r input) with
  | none => simp [clauseStep, hn]
  | some pair =>
    obtain ⟨n, tail⟩ := pair
    have hm : readMany readLiteral n tail = none := by simpa [readClause, readList, hn] using hp
    let q := unitFinish (set (set r input tail) StackThreeSAT.inner (List.replicate n true)) true
    have hq : q input = tail := by
      simp only [q, unitFinish_input, StackMachine.set_other _ (by decide : input ≠ StackThreeSAT.inner), StackMachine.set_same]
    have he := literalsStep_failure n q (by simpa [hq] using hm)
    simp only [clauseStep, hn, Option.bind_eq_bind, Option.bind_some]
    change (literalsStep n q).bind _ = none
    rw [he]
    rfl

theorem clauseStep_success (r : Registers 7) (c : Clause) (rest : Word)
    (hp : readClause (r input) = some (c, rest)) :
    ∃ out, clauseStep r = some out ∧ out input = rest ∧
      (out fresh).length = (r fresh).length + c.length + 1 ∧
      (out count).length = (r count).length + c.length + 2 ∧
      out output = writeValues encodeClause (ChainThreeSAT.chainClause (r fresh).length c) ++ r output := by
  cases hn : readNat (r input) with
  | none => simp [readClause, readList, hn] at hp
  | some pair =>
    obtain ⟨n, tail⟩ := pair
    have hm : readMany readLiteral n tail = some (c, rest) := by simpa [readClause, readList, hn] using hp
    let q := unitFinish (set (set r input tail) StackThreeSAT.inner (List.replicate n true)) true
    have hq : q input = tail := by
      simp only [q, unitFinish_input, StackMachine.set_other _ (by decide : input ≠ StackThreeSAT.inner), StackMachine.set_same]
    obtain ⟨mid, he, hi, hf, hk, ho⟩ := literalsStep_success n q c rest (by simpa [hq] using hm)
    let out := set (unitFinish mid false) fresh (true :: mid fresh)
    have hqFresh : q fresh = r fresh := by
      simp only [q, unitFinish_fresh, StackMachine.set_other _ (by decide : fresh ≠ StackThreeSAT.inner),
        StackMachine.set_other _ (by decide : fresh ≠ input)]
    have hqCount : q count = true :: r count := by
      simp only [q, unitFinish_count, StackMachine.set_other _ (by decide : count ≠ StackThreeSAT.inner),
        StackMachine.set_other _ (by decide : count ≠ input)]
    have hqOutput : q output = encodeClause [pos (r fresh).length] ++ r output := by
      simp only [q, unitFinish_output, StackMachine.set_other _ (by decide : fresh ≠ StackThreeSAT.inner),
        StackMachine.set_other _ (by decide : fresh ≠ input), StackMachine.set_other _ (by decide : output ≠ StackThreeSAT.inner),
        StackMachine.set_other _ (by decide : output ≠ input), pos]
    refine ⟨out, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [clauseStep, hn, Option.bind_eq_bind, Option.bind_some]
      change (literalsStep n q).bind _ = some out
      rw [he]
      rfl
    · simpa only [out, StackMachine.set_other _ (by decide : input ≠ fresh), unitFinish_input] using hi
    · simp only [out, StackMachine.set_same, List.length_cons]
      rw [hf, hqFresh]
    · simp only [out, StackMachine.set_other _ (by decide : count ≠ fresh), unitFinish_count, List.length_cons]
      rw [hk, hqCount]
      simp only [List.length_cons]
      omega
    · simp only [out, StackMachine.set_other _ (by decide : output ≠ fresh), unitFinish_output]
      rw [ho, hf, hqFresh, hqOutput]
      simp [ChainThreeSAT.chainClause, chainEnd_eq, writeValues_append, writeValues,
        pos, neg, List.append_assoc]

theorem clausesStep_failure (n : Nat) (r : Registers 7)
    (hp : readMany readClause n (r input) = none) : clausesStep n r = none := by
  induction n generalizing r with
  | zero => simp [readMany] at hp
  | succ n ih =>
    let r₀ := set r outer (List.replicate n true)
    have hin : r₀ input = r input := by simp [r₀, input, outer]
    cases hc : readClause (r input) with
    | none =>
      have he := clauseStep_failure r₀ (by simpa [hin] using hc)
      simp only [clausesStep]
      change (clauseStep r₀).bind _ = none
      rw [he]
      rfl
    | some pair =>
      obtain ⟨c, tail⟩ := pair
      have ht : readMany readClause n tail = none := by
        cases hm : readMany readClause n tail with
        | none => rfl
        | some result => obtain ⟨f, rest⟩ := result; simp [readMany, hc, hm] at hp
      obtain ⟨mid, hm, hi, _, _, _⟩ := clauseStep_success r₀ c tail (by simpa [hin] using hc)
      have hr := ih mid (by simpa [hi] using ht)
      simp only [clausesStep]
      change (clauseStep r₀).bind _ = none
      rw [hm]
      exact hr

theorem clausesStep_success (n : Nat) (r : Registers 7) (f : CNF) (rest : Word)
    (hp : readMany readClause n (r input) = some (f, rest)) :
    ∃ out, clausesStep n r = some out ∧ out input = rest ∧
      (out fresh).length = (r fresh).length + formulaSize f ∧
      (out count).length = (r count).length + (formulaSize f + f.length) ∧
      out output = writeValues encodeClause (ChainThreeSAT.chainCNF (r fresh).length f) ++ r output := by
  induction n generalizing r f rest with
  | zero =>
    have hc : f = [] ∧ rest = r input := by
      simpa [readMany, Prod.mk.injEq, eq_comm] using hp
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨r, rfl, rfl, by simp [formulaSize], by simp [formulaSize],
      by simp [ChainThreeSAT.chainCNF, writeValues]⟩
  | succ n ih =>
    let r₀ := set r outer (List.replicate n true)
    have hin : r₀ input = r input := by simp [r₀, input, outer]
    have hfresh : r₀ fresh = r fresh := by simp [r₀, fresh, outer]
    have hcount : r₀ count = r count := by simp [r₀, count, outer]
    have hout : r₀ output = r output := by simp [r₀, output, outer]
    cases hc : readClause (r input) with
    | none => simp [readMany, hc] at hp
    | some pair =>
      obtain ⟨c, tail⟩ := pair
      cases hm : readMany readClause n tail with
      | none => simp [readMany, hc, hm] at hp
      | some result =>
        obtain ⟨fs, final⟩ := result
        have heq : f = c :: fs ∧ rest = final := by
          simpa [readMany, hc, hm, Prod.mk.injEq, eq_comm] using hp
        obtain ⟨rfl, rfl⟩ := heq
        obtain ⟨mid, hms, hmi, hmf, hmk, hmo⟩ := clauseStep_success r₀ c tail (by simpa [hin] using hc)
        rw [hfresh] at hmf hmo
        rw [hcount] at hmk
        rw [hout] at hmo
        obtain ⟨out, he, hi, hf, hk, ho⟩ := ih mid fs _ (by simpa [hmi] using hm)
        refine ⟨out, ?_, hi, ?_, ?_, ?_⟩
        · simp only [clausesStep]
          change (clauseStep r₀).bind _ = some out
          rw [hms]
          exact he
        · rw [hf, hmf]
          simp [formulaSize, Nat.add_assoc]
        · rw [hk, hmk]
          simp only [formulaSize, List.length_cons]
          omega
        · rw [ho, hmf, hmo]
          simp [ChainThreeSAT.chainCNF, writeValues_append, List.append_assoc]

theorem parseCNFStep_failure (r : Registers 7) (hp : decode (r input) = none) :
    parseCNFStep r = none := by
  cases hn : readNat (r input) with
  | none => simp [parseCNFStep, hn]
  | some pair =>
    obtain ⟨n, tail⟩ := pair
    let r₀ := set (set r input tail) outer (List.replicate n true)
    have hin : r₀ input = tail := by simp [r₀, input, outer]
    cases hm : readMany readClause n tail with
    | none =>
      have he := clausesStep_failure n r₀ (by simpa [hin] using hm)
      simp only [parseCNFStep, hn, Option.bind_eq_bind, Option.bind_some]
      change (clausesStep n r₀).bind _ = none
      rw [he]
      rfl
    | some result =>
      obtain ⟨f, rest⟩ := result
      obtain ⟨out, he, hi, _, _, _⟩ := clausesStep_success n r₀ f rest (by simpa [hin] using hm)
      cases rest with
      | nil => simp [decode, readCNF, readList, hn, hm] at hp
      | cons b rest =>
        simp only [parseCNFStep, hn, Option.bind_eq_bind, Option.bind_some]
        change (clausesStep n r₀).bind _ = none
        rw [he]
        simp [hi]

theorem parseCNFStep_success (r : Registers 7) (f : CNF) (hp : decode (r input) = some f) :
    ∃ out, parseCNFStep r = some out ∧ out input = [] ∧
      (out fresh).length = (r fresh).length + formulaSize f ∧
      (out count).length = (r count).length + (formulaSize f + f.length) ∧
      out output = writeValues encodeClause (ChainThreeSAT.chainCNF (r fresh).length f) ++ r output := by
  cases hn : readNat (r input) with
  | none => simp [decode, readCNF, readList, hn] at hp
  | some pair =>
    obtain ⟨n, tail⟩ := pair
    let r₀ := set (set r input tail) outer (List.replicate n true)
    have hin : r₀ input = tail := by simp [r₀, input, outer]
    cases hm : readMany readClause n tail with
    | none => simp [decode, readCNF, readList, hn, hm] at hp
    | some result =>
      obtain ⟨g, rest⟩ := result
      cases rest with
      | cons b rest => simp [decode, readCNF, readList, hn, hm] at hp
      | nil =>
        have hg : g = f := by simpa [decode, readCNF, readList, hn, hm] using hp
        subst g
        obtain ⟨out, he, hi, hf, hk, ho⟩ := clausesStep_success n r₀ f [] (by simpa [hin] using hm)
        refine ⟨out, ?_, hi, ?_, ?_, ?_⟩
        · simp only [parseCNFStep, hn, Option.bind_eq_bind, Option.bind_some]
          change (clausesStep n r₀).bind _ = some out
          rw [he]
          simp [hi]
        · simpa [r₀, fresh, input, outer] using hf
        · simpa [r₀, count, input, outer] using hk
        · have hr : r₀ fresh = r fresh := by simp [r₀, fresh, input, outer]
          have ho₀ : r₀ output = r output := by simp [r₀, output, input, outer]
          simpa [hr, ho₀] using ho

theorem parseCNFStep_formatted (r : Registers 7) (f : CNF)
    (hp : decode (r input) = some f) (hcount : r count = []) (houtput : r output = []) :
    ∃ out, parseCNFStep r = some out ∧
      writeNat (out count).length ++ out output = encode (ChainThreeSAT.chainCNF (r fresh).length f) := by
  obtain ⟨out, he, _, _, hc, ho⟩ := parseCNFStep_success r f hp
  refine ⟨out, he, ?_⟩
  rw [hc, ho, hcount, houtput]
  simp [encode, writeList, ChainThreeSAT.chainCNF_length]

/-- Final formatting used by the runtime wrapper, including its malformed-input result. -/
def formattedResult (r : Registers 7) : Word :=
  match parseCNFStep r with
  | none => encode [[]]
  | some out => writeNat (out count).length ++ out output

theorem formattedResult_eq_reduceWord (r : Registers 7)
    (hfresh : (r fresh).length = (r input).length)
    (hcount : r count = []) (houtput : r output = []) :
    formattedResult r = ChainThreeSAT.reduceWord (r input) := by
  cases hp : decode (r input) with
  | none => simp [formattedResult, parseCNFStep_failure r hp, ChainThreeSAT.reduceWord, hp]
  | some f =>
    obtain ⟨out, he, ho⟩ := parseCNFStep_formatted r f hp hcount houtput
    simp [formattedResult, he, ho, hfresh, ChainThreeSAT.reduceWord, hp]

theorem formattedResult_correct (r : Registers 7)
    (hfresh : (r fresh).length = (r input).length)
    (hcount : r count = []) (houtput : r output = []) :
    SAT (r input) ↔ SAT.ThreeSAT (formattedResult r) := by
  rw [formattedResult_eq_reduceWord r hfresh hcount houtput]
  exact ChainThreeSAT.reduceWord_correct (r input)

theorem reduceWord_eq (word : Word) :
    StackThreeSAT.reduceWord word = ChainThreeSAT.reduceWord word := by
  have hin : preparedRegisters word input = word := by
    simp [preparedRegisters, initialRegisters, input, fresh]
  have hf : (preparedRegisters word fresh).length = (preparedRegisters word input).length := by
    rw [hin]
    simp [preparedRegisters]
  have hc : preparedRegisters word count = [] := by
    simp [preparedRegisters, initialRegisters, count, fresh, input]
  have ho : preparedRegisters word output = [] := by
    simp [preparedRegisters, initialRegisters, output, fresh, input]
  change formattedResult (preparedRegisters word) = ChainThreeSAT.reduceWord word
  simpa only [hin] using formattedResult_eq_reduceWord (preparedRegisters word) hf hc ho

theorem reduceWord_correct (word : Word) :
    SAT word ↔ SAT.ThreeSAT (StackThreeSAT.reduceWord word) := by
  rw [reduceWord_eq]
  exact ChainThreeSAT.reduceWord_correct word

end Complexity.StackThreeSATSemantics
end
end

end
