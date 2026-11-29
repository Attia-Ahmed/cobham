/-
Copyright (c) 2026 Attia Ahmed.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import Mathlib

/-!
# Generated library, part 1 of 6

Source files CobhamLean/Vendor/Complexity/Machine.lean to CobhamLean/Vendor/Complexity/EmitterTools.lean of the generated library (see `CobhamLean.Library` for the bundle notes, licences and the full list), in dependency order; this part imports the previous one, so every source file sees all earlier ones.
-/

@[expose] public section

/-! ## Source file `CobhamLean/Vendor/Complexity/Machine.lean` (module `CobhamLean.Vendor.Complexity.Machine`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Machine.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
A concrete deterministic one-tape Turing machine. Each `run` step executes one
finite-control instruction. The tape is infinite in both directions, with an
implicit blank beyond each stored list. The output convention is the consecutive
bits beginning at the final head position, ending at the first non-bit symbol.
-/

@[expose] public section

namespace Complexity

/-- Tape symbols: the blank, the two bits, and a separator `sep` (a work symbol). -/
inductive Symbol where
  | blank | bit (value : Bool) | sep
  deriving DecidableEq, Repr

/-- A head movement: one cell left, none, or one cell right. -/
inductive Move where
  | left | stay | right
  deriving DecidableEq, Repr

/-- A two-way infinite tape: `right` is the scanned cell and the cells to its right,
`left` the cells to its left, nearest first; all other cells are blank. -/
structure Tape where
  left : List Symbol
  right : List Symbol
  deriving DecidableEq, Repr

namespace Tape

/-- The scanned symbol (blank beyond the stored cells). -/
def read (t : Tape) : Symbol := t.right.headD .blank

/-- Overwrite the scanned cell with `a`. -/
def write (a : Symbol) (t : Tape) : Tape :=
  { t with right := a :: t.right.drop 1 }

/-- Move the head by `d`, storing a blank cell when it moves past the stored cells. -/
def move (d : Move) (t : Tape) : Tape :=
  match d with
  | .stay => t
  | .left =>
    match t.left with
    | [] => ⟨[], .blank :: t.right⟩
    | a :: rest => ⟨rest, a :: t.right⟩
  | .right =>
    match t.right with
    | [] => ⟨.blank :: t.left, []⟩
    | a :: rest => ⟨a :: t.left, rest⟩

/-- The tape holding `input` as bits, head on its first cell, blank elsewhere. -/
def ofInput (input : List Bool) : Tape := ⟨[], input.map Symbol.bit⟩

/-- The longest prefix of a symbol list made of bits, as a binary word. -/
def bits : List Symbol → List Bool
  | .bit b :: rest => b :: bits rest
  | _ => []

/-- The output: the bits from the head rightwards, up to the first non-bit cell. -/
def output (t : Tape) : List Bool := bits t.right

/-- Number of explicitly represented cells; this includes stored blank cells. -/
def size (t : Tape) : Nat := t.left.length + t.right.length

@[simp] theorem read_write (a : Symbol) (t : Tape) :
    (write a t).read = a := by
  simp [read, write]

@[simp] theorem size_ofInput (input : List Bool) :
    (ofInput input).size = input.length := by
  simp [ofInput, size]

theorem bits_length_le (xs : List Symbol) : (bits xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih =>
    cases x <;> simp [bits] <;> omega

theorem output_length_le (t : Tape) : t.output.length ≤ t.size := by
  have h := bits_length_le t.right
  simp only [output, size]
  omega

theorem write_size_le (a : Symbol) (t : Tape) :
    (t.write a).size ≤ t.size + 1 := by
  cases t with
  | mk left right =>
    cases right <;> simp [write, size] <;> omega

theorem move_size_le (d : Move) (t : Tape) :
    (t.move d).size ≤ t.size + 1 := by
  cases t with
  | mk left right =>
    cases d with
    | stay => simp [move]
    | left => cases left <;> simp [move, size] <;> omega
    | right => cases right <;> simp [move, size] <;> omega

theorem move_write_size_le (a : Symbol) (d : Move) (t : Tape) :
    ((t.write a).move d).size ≤ t.size + 2 := by
  have hw := write_size_le a t
  have hm := move_size_le d (t.write a)
  omega

end Tape

/-- An instruction: `halt b` (`true` accepts), or write, move, and enter state `next`. -/
inductive Instruction (states : Nat) where
  | halt (decision : Bool)
  | step (write : Symbol) (move : Move) (next : Fin states)
  deriving DecidableEq, Repr

/-- Relabel finite-control states, leaving every physical tape operation and
the Boolean halting result unchanged. -/
def Instruction.mapState {n m : Nat} (rename : Fin n → Fin m) :
    Instruction n → Instruction m
  | .halt b => .halt b
  | .step a d q => .step a d (rename q)

/-- A deterministic single-tape Turing machine: control states `Fin (states + 1)`,
a start state, and an instruction for every control state and scanned symbol. -/
structure Machine where
  states : Nat
  start : Fin (states + 1)
  code : Fin (states + 1) → Symbol → Instruction (states + 1)

/-- A configuration of `M`: control state and tape (with head). -/
structure Config (M : Machine) where
  state : Fin (M.states + 1)
  tape : Tape

/-- The initial configuration on `input`: start state, input tape (`Tape.ofInput`). -/
def initial (M : Machine) (input : List Bool) : Config M :=
  ⟨M.start, Tape.ofInput input⟩

/-- One step from `c`: `.inl (b, tape)` on `halt b`, else the next configuration. -/
def step (M : Machine) (c : Config M) : (Bool × Tape) ⊕ Config M :=
  match M.code c.state c.tape.read with
  | .halt b => .inl (b, c.tape)
  | .step a d q => .inr ⟨q, (c.tape.write a).move d⟩

/-- `run M fuel c` executes at most `fuel` steps from `c`. It is `some (b, t)` if
the machine executes `halt b` within these steps (halting counts as a step),
`t` being the final tape, and `none` if it has not halted after `fuel` steps. -/
def run (M : Machine) : Nat → Config M → Option (Bool × Tape)
  | 0, _ => none
  | fuel + 1, c =>
    match M.code c.state c.tape.read with
    | .halt b => some (b, c.tape)
    | .step a d q => run M fuel ⟨q, (c.tape.write a).move d⟩

/-- `run` from the initial configuration on `input`. -/
def runInput (M : Machine) (fuel : Nat) (input : List Bool) :
    Option (Bool × Tape) := run M fuel (initial M input)

/-- The fuel interpreter executes precisely one local instruction at a time. -/
theorem run_succ (M : Machine) (fuel : Nat) (c : Config M) :
    run M (fuel + 1) c =
      match step M c with
      | .inl result => some result
      | .inr next => run M fuel next := by
  cases h : M.code c.state c.tape.read <;> simp [run, step, h]

/-- A state relabelling preserving every transition simulates a machine with
exactly the same fuel. This includes nonhalting computations and the final tape;
there is no unproved instruction-cost abstraction. -/
theorem run_rename (M N : Machine)
    (rename : Fin (M.states + 1) → Fin (N.states + 1))
    (hcode : ∀ q a, N.code (rename q) a = (M.code q a).mapState rename)
    (fuel : Nat) (c : Config M) :
    run N fuel ⟨rename c.state, c.tape⟩ = run M fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    simp only [run, hcode]
    cases hc : M.code c.state c.tape.read with
    | halt b => rfl
    | step a d q => exact ih ⟨q, (c.tape.write a).move d⟩

/-- Additional fuel preserves an already observed halt and its complete tape. -/
theorem run_add (M : Machine) (fuel extra : Nat) (c : Config M)
    (result : Bool × Tape) (h : run M fuel c = some result) :
    run M (fuel + extra) c = some result := by
  induction fuel generalizing c with
  | zero => simp [run] at h
  | succ fuel ih =>
    cases hc : M.code c.state c.tape.read with
    | halt b =>
      simpa [run, hc, Nat.succ_add] using h
    | step a d q =>
      simp only [run, hc] at h
      simpa [run, hc, Nat.succ_add] using ih _ h

/-- Fuel monotonicity in its usual order formulation. -/
theorem run_mono (M : Machine) {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    (c : Config M) (result : Bool × Tape)
    (h : run M fuel c = some result) : run M fuel' c = some result := by
  have heq : fuel + (fuel' - fuel) = fuel' := by omega
  rw [← heq]
  exact run_add M fuel (fuel' - fuel) c result h

/-- Two halting observations of one initial configuration agree, even when
they use different time bounds. -/
theorem run_deterministic (M : Machine) {fuel fuel' : Nat} (c : Config M)
    {result result' : Bool × Tape}
    (h : run M fuel c = some result) (h' : run M fuel' c = some result') :
    result = result' := by
  have h₁ := run_mono M (Nat.le_max_left fuel fuel') c result h
  have h₂ := run_mono M (Nat.le_max_right fuel fuel') c result' h'
  exact Option.some.inj (h₁.symm.trans h₂)

/-- A run can store at most two additional cells per executed instruction.
This deliberately loose bound follows directly from local tape operations. -/
theorem run_size_le (M : Machine) (fuel : Nat) (c : Config M)
    (result : Bool × Tape) (h : run M fuel c = some result) :
    result.2.size ≤ c.tape.size + 2 * fuel := by
  induction fuel generalizing c with
  | zero => simp [run] at h
  | succ fuel ih =>
    cases hc : M.code c.state c.tape.read with
    | halt b =>
      simp only [run, hc, Option.some.injEq] at h
      rw [← h]
      simp
    | step a d q =>
      simp only [run, hc] at h
      have hr := ih _ h
      have hs := c.tape.move_write_size_le a d
      simp only at hr
      omega

/-- Every returned output has linear size in input length plus elapsed time. -/
theorem runInput_output_length_le (M : Machine) (fuel : Nat) (input : List Bool)
    (result : Bool × Tape) (h : runInput M fuel input = some result) :
    result.2.output.length ≤ input.length + 2 * fuel := by
  have hr := run_size_le M fuel (initial M input) result h
  have ho := result.2.output_length_le
  simp only [initial, Tape.size_ofInput] at hr
  omega

end Complexity
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackMachine.lean` (module `CobhamLean.Vendor.Complexity.StackMachine`). 20 standalone occurrence(s) of ['stacks', 'variables'] written with guillemets. Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackMachine.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Finite Boolean stack machines

All registers contain lists of bits. Each instruction inspects or changes at
most one stack cell; local control is finite. This model is an intermediate
programming language, not a replacement definition of polynomial time.
-/

@[expose] public section

namespace Complexity.StackMachine

abbrev Word := List Bool
abbrev Registers («stacks» : Nat) := Fin («stacks» + 1) → Word

inductive Instruction («stacks» states : Nat) where
  | halt (decision : Bool)
  | goto (next : Fin (states + 1))
  | push (register : Fin («stacks» + 1)) (value : Bool) (next : Fin (states + 1))
  | pop (register : Fin («stacks» + 1)) (empty zero one : Fin (states + 1))
  | peek (register : Fin («stacks» + 1)) (empty zero one : Fin (states + 1))
  deriving DecidableEq, Repr

structure Machine where
  «stacks» : Nat
  states : Nat
  start : Fin (states + 1)
  code : Fin (states + 1) → Instruction «stacks» states

structure Config (M : Machine) where
  state : Fin (M.states + 1)
  registers : Registers M.stacks

def set {«stacks» : Nat} (r : Registers «stacks») (k : Fin («stacks» + 1))
    (value : Word) : Registers «stacks» :=
  fun j => if j = k then value else r j

@[simp] theorem set_same {«stacks» : Nat} (r : Registers «stacks»)
    (k : Fin («stacks» + 1)) (value : Word) : set r k value k = value := by
  simp [set]

@[simp] theorem set_other {«stacks» : Nat} (r : Registers «stacks»)
    {j k : Fin («stacks» + 1)} (h : j ≠ k) (value : Word) : set r k value j = r j := by
  simp [set, h]

def branch {α : Type} (xs : Word) (empty zero one : α) : α :=
  match xs with
  | [] => empty
  | false :: _ => zero
  | true :: _ => one

def initial (M : Machine) (input : Word) : Config M :=
  ⟨M.start, fun j => if j = 0 then input else []⟩

def output {«stacks» : Nat} (r : Registers «stacks») : Word := r 0

/-- One unit of fuel pays for one elementary finite-control instruction. -/
def run (M : Machine) : Nat → Config M → Option (Bool × Registers M.stacks)
  | 0, _ => none
  | fuel + 1, c =>
    match M.code c.state with
    | .halt b => some (b, c.registers)
    | .goto q => run M fuel ⟨q, c.registers⟩
    | .push k b q => run M fuel ⟨q, set c.registers k (b :: c.registers k)⟩
    | .pop k e z o =>
      run M fuel ⟨branch (c.registers k) e z o,
        set c.registers k (c.registers k).tail⟩
    | .peek k e z o => run M fuel ⟨branch (c.registers k) e z o, c.registers⟩

def runInput (M : Machine) (fuel : Nat) (input : Word) :
    Option (Bool × Registers M.stacks) := run M fuel (initial M input)

theorem run_add (M : Machine) (fuel extra : Nat) (c : Config M)
    (result : Bool × Registers M.stacks) (h : run M fuel c = some result) :
    run M (fuel + extra) c = some result := by
  induction fuel generalizing c with
  | zero => simp [run] at h
  | succ fuel ih =>
    cases hc : M.code c.state <;>
      simp only [run, hc] at h <;>
      simp only [Nat.succ_add, run, hc]
    · exact h
    all_goals exact ih _ h

theorem run_mono (M : Machine) {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    (c : Config M) (result : Bool × Registers M.stacks)
    (h : run M fuel c = some result) : run M fuel' c = some result := by
  have heq : fuel + (fuel' - fuel) = fuel' := by omega
  rw [← heq]
  exact run_add M fuel (fuel' - fuel) c result h

theorem run_deterministic (M : Machine) {fuel fuel' : Nat} (c : Config M)
    {result result' : Bool × Registers M.stacks}
    (h : run M fuel c = some result) (h' : run M fuel' c = some result') :
    result = result' := by
  have h₁ := run_mono M (Nat.le_max_left fuel fuel') c result h
  have h₂ := run_mono M (Nat.le_max_right fuel fuel') c result' h'
  exact Option.some.inj (h₁.symm.trans h₂)

/-- An individual stack can gain at most one bit per instruction. -/
theorem run_length_le (M : Machine) (fuel : Nat) (c : Config M)
    (result : Bool × Registers M.stacks) (h : run M fuel c = some result)
    (bound : Nat) (hb : ∀ k, (c.registers k).length ≤ bound) :
    ∀ k, (result.2 k).length ≤ bound + fuel := by
  induction fuel generalizing c bound with
  | zero => simp [run] at h
  | succ fuel ih =>
    cases hc : M.code c.state with
    | halt b =>
      simp only [run, hc, Option.some.injEq] at h
      rw [← h]
      intro k
      have hk := hb k
      simp only
      omega
    | goto q =>
      simp only [run, hc] at h
      intro k
      have hk := ih _ h bound hb k
      omega
    | push j b q =>
      simp only [run, hc] at h
      have hb' : ∀ k, (set c.registers j (b :: c.registers j) k).length ≤ bound + 1 := by
        intro k
        by_cases hk : k = j
        · subst k
          simpa using Nat.add_le_add_right (hb j) 1
        · simpa [hk] using Nat.le_trans (hb k) (Nat.le_succ bound)
      intro k
      have hk := ih _ h (bound + 1) hb' k
      omega
    | pop j e z o =>
      simp only [run, hc] at h
      have hb' : ∀ k, (set c.registers j (c.registers j).tail k).length ≤ bound := by
        intro k
        by_cases hk : k = j
        · subst k
          simp only [set_same, List.length_tail]
          have hj := hb j
          omega
        · simpa [hk] using hb k
      intro k
      have hk := ih _ h bound hb' k
      omega
    | peek j e z o =>
      simp only [run, hc] at h
      intro k
      have hk := ih _ h bound hb k
      omega

theorem runInput_length_le (M : Machine) (fuel : Nat) (input : Word)
    (result : Bool × Registers M.stacks) (h : runInput M fuel input = some result) :
    ∀ k, (result.2 k).length ≤ input.length + fuel := by
  apply run_length_le M fuel (initial M input) result h input.length
  intro k
  simp [initial]
  split <;> simp

end Complexity.StackMachine
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackProgram.lean` (module `CobhamLean.Vendor.Complexity.StackProgram`). 7 standalone occurrence(s) of ['stacks', 'variables'] written with guillemets. Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackProgram.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# A finite-control stack-program algebra

Control labels may be structured types, but compilation requires an explicit
encoding into a finite set.  The instruction syntax contains only halt, jump,
one-bit push, pop, and peek.  In particular it has no instruction executing an
arbitrary function on words or natural numbers.

Sequential composition and feedback below construct finite instruction graphs.
Their counted semantics includes every instruction, including jumps and halts.
-/

@[expose] public section

namespace Complexity.StackProgram

open Complexity.StackMachine (Registers set branch)

inductive Op («stacks» : Nat) (Label : Type) where
  | halt (decision : Bool)
  | goto (next : Label)
  | push (register : Fin («stacks» + 1)) (value : Bool) (next : Label)
  | pop (register : Fin («stacks» + 1)) (empty zero one : Label)
  | peek (register : Fin («stacks» + 1)) (empty zero one : Label)

structure Program («stacks» : Nat) (Label : Type) where
  start : Label
  code : Label → Op «stacks» Label

/-- An explicit finite representation of all source control labels. -/
structure Encoding (Label : Type) where
  states : Nat
  encode : Label → Fin (states + 1)
  decode : Fin (states + 1) → Label
  decode_encode : ∀ q, decode (encode q) = q

def Encoding.unit : Encoding Unit where
  states := 0
  encode := fun _ => 0
  decode := fun _ => ()
  decode_encode := by intro q; cases q; rfl

def Encoding.fin (n : Nat) : Encoding (Fin (n + 1)) where
  states := n
  encode := id
  decode := id
  decode_encode := by intro q; rfl

def Encoding.bool : Encoding Bool where
  states := 1
  encode := fun b => if b then 1 else 0
  decode := fun q => q.val == 1
  decode_encode := by intro q; cases q <;> rfl

def Encoding.sum {A B : Type} (a : Encoding A) (b : Encoding B) : Encoding (Sum A B) where
  states := a.states + b.states + 1
  encode := fun q => match q with
    | .inl x => ⟨(a.encode x).val, by have := (a.encode x).isLt; omega⟩
    | .inr y => ⟨a.states + 1 + (b.encode y).val, by have := (b.encode y).isLt; omega⟩
  decode := fun q => if h : q.val < a.states + 1 then
      .inl (a.decode ⟨q.val, h⟩)
    else .inr (b.decode ⟨q.val - (a.states + 1), by have := q.isLt; omega⟩)
  decode_encode := by
    intro q
    cases q with
    | inl x => simp [a.decode_encode]
    | inr y =>
      have hn : ¬ a.states + 1 + (b.encode y).val < a.states + 1 := by omega
      simp [hn, b.decode_encode]

def step {k : Nat} {L : Type} (p : Program k L) (q : L) (r : Registers k) :
    Sum (Bool × Registers k) (L × Registers k) :=
  match p.code q with
  | .halt b => .inl (b, r)
  | .goto q' => .inr (q', r)
  | .push j b q' => .inr (q', set r j (b :: r j))
  | .pop j e z o => .inr (branch (r j) e z o, set r j (r j).tail)
  | .peek j e z o => .inr (branch (r j) e z o, r)

/-- Every constructor accounts for exactly one primitive instruction. -/
inductive Exec {k : Nat} {L : Type} (p : Program k L) :
    L → Registers k → Nat → (Bool × Registers k) → Prop where
  | halt {q r result} (h : step p q r = .inl result) : Exec p q r 1 result
  | next {q r q' r' t result}
      (h : step p q r = .inr (q', r')) (rest : Exec p q' r' t result) :
      Exec p q r (t + 1) result

def run {k : Nat} {L : Type} (p : Program k L) :
    Nat → L → Registers k → Option (Bool × Registers k)
  | 0, _, _ => none
  | fuel + 1, q, r => match step p q r with
    | .inl result => some result
    | .inr (q', r') => run p fuel q' r'

theorem Exec.run {k : Nat} {L : Type} {p : Program k L} {q r t result}
    (h : Exec p q r t result) : run p t q r = some result := by
  induction h with
  | halt hs => simp [StackProgram.run, hs]
  | next hs _ ih => simp [StackProgram.run, hs, ih]

theorem run_exists_exec {k : Nat} {L : Type} (p : Program k L)
    (fuel : Nat) (q : L) (r : Registers k) (result : Bool × Registers k)
    (h : run p fuel q r = some result) :
    ∃ t, t ≤ fuel ∧ Exec p q r t result := by
  induction fuel generalizing q r with
  | zero => simp [run] at h
  | succ fuel ih =>
    cases hs : step p q r with
    | inl out =>
      have heq : out = result := by simpa [run, hs] using h
      subst out
      exact ⟨1, by omega, .halt hs⟩
    | inr next =>
      obtain ⟨q', r'⟩ := next
      have hr : run p fuel q' r' = some result := by simpa [run, hs] using h
      obtain ⟨t, ht, he⟩ := ih q' r' hr
      exact ⟨t + 1, by omega, .next hs he⟩

def compileOp {k : Nat} {L : Type} (e : Encoding L) :
    Op k L → Complexity.StackMachine.Instruction k e.states
  | .halt b => .halt b
  | .goto q => .goto (e.encode q)
  | .push j b q => .push j b (e.encode q)
  | .pop j a b c => .pop j (e.encode a) (e.encode b) (e.encode c)
  | .peek j a b c => .peek j (e.encode a) (e.encode b) (e.encode c)

def compile {k : Nat} {L : Type} (p : Program k L) (e : Encoding L) :
    Complexity.StackMachine.Machine where
  «stacks» := k
  states := e.states
  start := e.encode p.start
  code := fun q => compileOp e (p.code (e.decode q))

theorem branch_map {A B : Type} (f : A → B) (xs : List Bool) (e z o : A) :
    branch xs (f e) (f z) (f o) = f (branch xs e z o) := by
  cases xs with
  | nil => rfl
  | cons b xs => cases b <;> rfl

/-- Compilation preserves the exact fuelled interpreter, not just eventual acceptance. -/
theorem compile_run {k : Nat} {L : Type} (p : Program k L) (e : Encoding L)
    (fuel : Nat) (q : L) (r : Registers k) :
    Complexity.StackMachine.run (compile p e) fuel ⟨e.encode q, r⟩ = run p fuel q r := by
  induction fuel generalizing q r with
  | zero => rfl
  | succ fuel ih =>
    cases hc : p.code q <;>
      simp [Complexity.StackMachine.run, compile, e.decode_encode, compileOp,
        run, step, hc, branch_map]
    all_goals exact ih _ _

theorem compile_exec {k : Nat} {L : Type} {p : Program k L} (e : Encoding L)
    {q r t result} (h : Exec p q r t result) :
    Complexity.StackMachine.run (compile p e) t ⟨e.encode q, r⟩ = some result := by
  rw [compile_run]
  exact h.run

/-- Relabel finite control and replace terminal instructions by explicit handlers. -/
def mapOp {k : Nat} {A B : Type} (f : A → B) (onHalt : Bool → Op k B) : Op k A → Op k B
  | .halt b => onHalt b
  | .goto q => .goto (f q)
  | .push j b q => .push j b (f q)
  | .pop j e z o => .pop j (f e) (f z) (f o)
  | .peek j e z o => .peek j (f e) (f z) (f o)

/-- Success returns into the second program; failure returns immediately. -/
def seq {k : Nat} {A B : Type} (p : Program k A) (q : Program k B) : Program k (Sum A B) where
  start := .inl p.start
  code := fun label => match label with
    | .inl a => mapOp Sum.inl (fun b => if b then .goto (.inr q.start) else .halt false) (p.code a)
    | .inr b => mapOp Sum.inr Op.halt (q.code b)

theorem step_seq_left {k : Nat} {A B : Type} (p : Program k A) (q : Program k B)
    (a : A) (r : Registers k) :
    step (seq p q) (.inl a) r = match step p a r with
      | .inl (true, out) => .inr (.inr q.start, out)
      | .inl (false, out) => .inl (false, out)
      | .inr (a', out) => .inr (.inl a', out) := by
  cases hc : p.code a with
  | halt b => cases b <;> simp [step, seq, hc, mapOp]
  | goto a' => simp [step, seq, hc, mapOp]
  | push j b a' => simp [step, seq, hc, mapOp]
  | pop j e z o => simp [step, seq, hc, mapOp, branch_map]
  | peek j e z o => simp [step, seq, hc, mapOp, branch_map]

theorem step_seq_right {k : Nat} {A B : Type} (p : Program k A) (q : Program k B)
    (b : B) (r : Registers k) :
    step (seq p q) (.inr b) r = match step q b r with
      | .inl result => .inl result
      | .inr (b', out) => .inr (.inr b', out) := by
  cases hc : q.code b <;> simp [step, seq, hc, mapOp, branch_map]

theorem exec_seq_right {k : Nat} {A B : Type} (p : Program k A) (q : Program k B)
    {b r t result} (h : Exec q b r t result) : Exec (seq p q) (.inr b) r t result := by
  induction h with
  | halt hs => exact .halt (by rw [step_seq_right, hs])
  | next hs _ ih => exact .next (by rw [step_seq_right, hs]) ih

/-- A control-flow simulation with an explicitly counted terminal continuation. -/
theorem exec_link {k : Nat} {A B : Type} (p : Program k A) (q : Program k B)
    (f : A → B) {a r t result s target} (h : Exec p a r t result)
    (hstep : ∀ a r a' r', step p a r = .inr (a', r') →
      step q (f a) r = .inr (f a', r'))
    (hhalt : ∀ a r, step p a r = .inl result → Exec q (f a) r (s + 1) target) :
    Exec q (f a) r (t + s) target := by
  induction h with
  | halt hs => simpa [Nat.add_comm] using hhalt _ _ hs
  | next hs _ ih =>
    have hh := Exec.next (hstep _ _ _ _ hs) (ih hhalt)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

theorem exec_seq_failure {k : Nat} {A B : Type} (p : Program k A) (q : Program k B)
    {a r t out} (h : Exec p a r t (false, out)) :
    Exec (seq p q) (.inl a) r t (false, out) := by
  have hh := exec_link p (seq p q) Sum.inl (s := 0) h
    (by intro a r a' r' hs; rw [step_seq_left, hs])
    (by intro a r hs; exact .halt (by rw [step_seq_left, hs]))
  simpa using hh

/-- Sequential composition adds exact instruction counts, including its connecting jump. -/
theorem exec_seq {k : Nat} {A B : Type} (p : Program k A) (q : Program k B)
    {a r t middle s result} (hp : Exec p a r t (true, middle))
    (hq : Exec q q.start middle s result) :
    Exec (seq p q) (.inl a) r (t + s) result := by
  apply exec_link p (seq p q) Sum.inl hp
  · intro a r a' r' hs
    rw [step_seq_left, hs]
  · intro a r hs
    exact .next (by rw [step_seq_left, hs]) (exec_seq_right p q hq)

/-- Repeat a guarded body: true means repeat, false means return successfully. -/
def loop {k : Nat} {L : Type} (p : Program k L) : Program k L where
  start := p.start
  code := fun a => mapOp id (fun b => if b then .goto p.start else .halt true) (p.code a)

theorem step_loop {k : Nat} {L : Type} (p : Program k L) (a : L) (r : Registers k) :
    step (loop p) a r = match step p a r with
      | .inl (true, out) => .inr (p.start, out)
      | .inl (false, out) => .inl (true, out)
      | .inr next => .inr next := by
  cases hc : p.code a with
  | halt b => cases b <;> simp [step, loop, hc, mapOp]
  | goto a' => simp [step, loop, hc, mapOp]
  | push j b a' => simp [step, loop, hc, mapOp]
  | pop j e z o => simp [step, loop, hc, mapOp]
  | peek j e z o => simp [step, loop, hc, mapOp]

theorem exec_loop_exit {k : Nat} {L : Type} (p : Program k L)
    {a r t out} (h : Exec p a r t (false, out)) : Exec (loop p) a r t (true, out) := by
  have hh := exec_link p (loop p) id (s := 0) (target := (true, out)) h
    (by intro a r a' r' hs; simp only [id_eq, step_loop, hs])
    (by intro a r hs; exact .halt (by simp only [id_eq, step_loop, hs]))
  simpa using hh

theorem exec_loop_next {k : Nat} {L : Type} (p : Program k L)
    {a r t middle s result} (hp : Exec p a r t (true, middle))
    (hq : Exec (loop p) p.start middle s result) :
    Exec (loop p) a r (t + s) result := by
  apply exec_link p (loop p) id hp
  · intro a r a' r' hs
    simp only [id_eq, step_loop, hs]
  · intro a r hs
    exact .next (by simp only [id_eq, step_loop, hs]) hq

/-- A one-instruction terminating program. -/
def stop (k : Nat) (b : Bool) : Program k Unit where
  start := ()
  code := fun _ => .halt b

theorem exec_stop (k : Nat) (b : Bool) (r : Registers k) :
    Exec (stop k b) () r 1 (b, r) := .halt rfl

/-- Push one bit, then return successfully: exactly two instructions. -/
def push {k : Nat} (j : Fin (k + 1)) (b : Bool) : Program k Bool where
  start := false
  code := fun q => if q then .halt true else .push j b true

theorem exec_push {k : Nat} (j : Fin (k + 1)) (b : Bool) (r : Registers k) :
    Exec (push j b) false r 2 (true, set r j (b :: r j)) :=
  .next rfl (.halt rfl)

/-- Discard the top bit if any, then return successfully. -/
def pop {k : Nat} (j : Fin (k + 1)) : Program k Bool where
  start := false
  code := fun q => if q then .halt true else .pop j true true true

theorem exec_pop {k : Nat} (j : Fin (k + 1)) (r : Registers k) :
    Exec (pop j) false r 2 (true, set r j (r j).tail) := by
  apply Exec.next (q' := true) (r' := set r j (r j).tail)
  · simp [step, pop, branch]
    cases r j with
    | nil => rfl
    | cons b rest => cases b <;> rfl
  · exact .halt rfl

theorem step_embed {k : Nat} {A B : Type} (p : Program k A) (q : Program k B)
    (f : A → B) (hc : ∀ a, q.code (f a) = mapOp f Op.halt (p.code a))
    (a : A) (r : Registers k) :
    step q (f a) r = match step p a r with
      | .inl result => .inl result
      | .inr (a', out) => .inr (f a', out) := by
  cases hp : p.code a <;> simp [step, hc, hp, mapOp, branch_map]

/-- Relabeling finite control costs no extra instructions. -/
theorem exec_embed {k : Nat} {A B : Type} (p : Program k A) (q : Program k B)
    (f : A → B) (hc : ∀ a, q.code (f a) = mapOp f Op.halt (p.code a))
    {a r t result} (h : Exec p a r t result) : Exec q (f a) r t result := by
  induction h with
  | halt hs => exact .halt (by rw [step_embed p q f hc, hs])
  | next hs _ ih => exact .next (by rw [step_embed p q f hc, hs]) ih

/-- Peek once, then enter the empty, false, or true branch without changing any stack. -/
def peekCase {k : Nat} {A B C : Type} (j : Fin (k + 1))
    (empty : Program k A) (zero : Program k B) (one : Program k C) :
    Program k (Sum Unit (Sum A (Sum B C))) where
  start := .inl ()
  code := fun q => match q with
    | .inl _ => .peek j (.inr (.inl empty.start))
        (.inr (.inr (.inl zero.start))) (.inr (.inr (.inr one.start)))
    | .inr (.inl a) => mapOp (fun x => .inr (.inl x)) Op.halt (empty.code a)
    | .inr (.inr (.inl b)) => mapOp (fun x => .inr (.inr (.inl x))) Op.halt (zero.code b)
    | .inr (.inr (.inr c)) => mapOp (fun x => .inr (.inr (.inr x))) Op.halt (one.code c)

theorem exec_peekCase_empty {k : Nat} {A B C : Type} (j : Fin (k + 1))
    (empty : Program k A) (zero : Program k B) (one : Program k C)
    {r t result} (hr : r j = []) (h : Exec empty empty.start r t result) :
    Exec (peekCase j empty zero one) (.inl ()) r (t + 1) result := by
  apply Exec.next (q' := .inr (.inl empty.start)) (r' := r)
  · simp [step, peekCase, hr, branch]
  · exact exec_embed empty (peekCase j empty zero one)
      (fun a => .inr (.inl a)) (by intro a; rfl) h

theorem exec_peekCase_zero {k : Nat} {A B C : Type} (j : Fin (k + 1))
    (empty : Program k A) (zero : Program k B) (one : Program k C)
    {r tail t result} (hr : r j = false :: tail) (h : Exec zero zero.start r t result) :
    Exec (peekCase j empty zero one) (.inl ()) r (t + 1) result := by
  apply Exec.next (q' := .inr (.inr (.inl zero.start))) (r' := r)
  · simp [step, peekCase, hr, branch]
  · exact exec_embed zero (peekCase j empty zero one)
      (fun a => .inr (.inr (.inl a))) (by intro a; rfl) h

theorem exec_peekCase_one {k : Nat} {A B C : Type} (j : Fin (k + 1))
    (empty : Program k A) (zero : Program k B) (one : Program k C)
    {r tail t result} (hr : r j = true :: tail) (h : Exec one one.start r t result) :
    Exec (peekCase j empty zero one) (.inl ()) r (t + 1) result := by
  apply Exec.next (q' := .inr (.inr (.inr one.start))) (r' := r)
  · simp [step, peekCase, hr, branch]
  · exact exec_embed one (peekCase j empty zero one)
      (fun a => .inr (.inr (.inr a))) (by intro a; rfl) h

/-- A finite number of guarded iterations, with the actual sum of instruction costs. -/
inductive LoopExec {k : Nat} {L : Type} (p : Program k L) : Registers k → Nat → Registers k → Prop where
  | exit {r t out} (h : Exec p p.start r t (false, out)) : LoopExec p r t out
  | next {r t middle s out} (h : Exec p p.start r t (true, middle))
      (rest : LoopExec p middle s out) : LoopExec p r (t + s) out

theorem loop_exec {k : Nat} {L : Type} (p : Program k L) {r t out}
    (h : LoopExec p r t out) : Exec (loop p) p.start r t (true, out) := by
  induction h with
  | exit hs => exact exec_loop_exit p hs
  | next hs _ ih => exact exec_loop_next p hs ih

/-- Pop one counter cell per iteration. Empty means success; body failure propagates. -/
def whileCounter {k : Nat} {L : Type} (j : Fin (k + 1)) (body : Program k L) :
    Program k (Sum Bool L) where
  start := .inl false
  code := fun q => match q with
    | .inl false => .pop j (.inl true) (.inr body.start) (.inr body.start)
    | .inl true => .halt true
    | .inr a => mapOp Sum.inr
        (fun b => if b then .goto (.inl false) else .halt false) (body.code a)

theorem step_whileCounter_body {k : Nat} {L : Type} (j : Fin (k + 1))
    (body : Program k L) (a : L) (r : Registers k) :
    step (whileCounter j body) (.inr a) r = match step body a r with
      | .inl (true, out) => .inr (.inl false, out)
      | .inl (false, out) => .inl (false, out)
      | .inr (a', out) => .inr (.inr a', out) := by
  cases hc : body.code a with
  | halt b => cases b <;> simp [step, whileCounter, hc, mapOp]
  | goto a' => simp [step, whileCounter, hc, mapOp]
  | push j b a' => simp [step, whileCounter, hc, mapOp]
  | pop j e z o => simp [step, whileCounter, hc, mapOp, branch_map]
  | peek j e z o => simp [step, whileCounter, hc, mapOp, branch_map]

theorem exec_whileCounter_done {k : Nat} {L : Type} (j : Fin (k + 1))
    (body : Program k L) (r : Registers k) (hr : r j = []) :
    Exec (whileCounter j body) (.inl false) r 2 (true, r) := by
  have hset : set r j [] = r := by
    funext a
    by_cases ha : a = j
    · subst a; simp [hr]
    · simp [StackMachine.set, ha]
  apply Exec.next (q' := .inl true) (r' := r)
  · simp [step, whileCounter, hr, branch, hset]
  · exact .halt rfl

theorem exec_whileCounter_next {k : Nat} {L : Type} (j : Fin (k + 1))
    (body : Program k L) {r b tail t middle s result} (hr : r j = b :: tail)
    (hb : Exec body body.start (set r j tail) t (true, middle))
    (hrest : Exec (whileCounter j body) (.inl false) middle s result) :
    Exec (whileCounter j body) (.inl false) r (t + s + 1) result := by
  apply Exec.next (q' := .inr body.start) (r' := set r j tail)
  · cases b <;> simp [step, whileCounter, hr, branch]
  · apply exec_link body (whileCounter j body) Sum.inr hb
    · intro a r a' r' hs
      rw [step_whileCounter_body, hs]
    · intro a r hs
      exact .next (by rw [step_whileCounter_body, hs]) hrest

theorem exec_whileCounter_failure {k : Nat} {L : Type} (j : Fin (k + 1))
    (body : Program k L) {r b tail t out} (hr : r j = b :: tail)
    (hb : Exec body body.start (set r j tail) t (false, out)) :
    Exec (whileCounter j body) (.inl false) r (t + 1) (false, out) := by
  apply Exec.next (q' := .inr body.start) (r' := set r j tail)
  · cases b <;> simp [step, whileCounter, hr, branch]
  · have hh := exec_link body (whileCounter j body) Sum.inr (s := 0)
        (target := (false, out)) hb
        (by intro a r a' r' hs; rw [step_whileCounter_body, hs])
        (by intro a r hs; exact .halt (by rw [step_whileCounter_body, hs]))
    simpa using hh

end Complexity.StackProgram
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackCompiler.lean` (module `CobhamLean.Vendor.Complexity.StackCompiler`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackCompiler.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Elementary tape macros for a stack-machine compiler

These are concrete finite transition tables in `Complexity.Machine`, with
proved instruction counts. They are building blocks for a compiler; this file
does not yet assert a general stack-to-tape simulation.
-/

@[expose] public section

namespace Complexity.StackCompiler

def symbolState : Symbol → Fin 5
  | .blank => 0
  | .bit false => 1
  | .bit true => 2
  | .sep => 3

def stateSymbol (q : Fin 5) : Symbol :=
  if q = 0 then .blank else if q = 1 then .bit false else
    if q = 2 then .bit true else .sep

@[simp] theorem stateSymbol_symbolState (a : Symbol) :
    stateSymbol (symbolState a) = a := by
  cases a with
  | blank => rfl
  | bit b => cases b <;> rfl
  | sep => rfl

@[simp] theorem symbolState_ne_halt (a : Symbol) : symbolState a ≠ (4 : Fin 5) := by
  cases a with
  | blank => decide
  | bit b => cases b <;> decide
  | sep => decide

/-- Carry one symbol rightward, shifting every nonblank symbol one cell right.
The first blank is filled, and the machine halts on that final cell. -/
def insertMachine (first : Symbol) : Machine where
  states := 4
  start := symbolState first
  code q a :=
    if q = 4 then .halt true
    else if a = .blank then .step (stateSymbol q) .stay 4
    else .step (stateSymbol q) .right (symbolState a)

/-- The exact final tape of the right-shifting insertion macro. -/
def insertedTape (carry : Symbol) (left : List Symbol) : List Symbol → Tape
  | [] => ⟨left, [carry]⟩
  | a :: rest => insertedTape a (carry :: left) rest

/-- Inserting one cell into a nonblank suffix takes its length plus two
instructions, including the terminal halt instruction. -/
theorem insert_run (first carry : Symbol) (left right : List Symbol)
    (h : ∀ a ∈ right, a ≠ .blank) :
    run (insertMachine first) (right.length + 2)
      ⟨symbolState carry, ⟨left, right⟩⟩ =
        some (true, insertedTape carry left right) := by
  induction right generalizing carry left with
  | nil =>
    simp [run, insertMachine, Tape.read, Tape.write, Tape.move, insertedTape]
  | cons a rest ih =>
    have ha : a ≠ .blank := h a (by simp)
    have hr : ∀ b ∈ rest, b ≠ .blank := by
      intro b hb
      exact h b (by simp [hb])
    simpa [run, insertMachine, Tape.read, Tape.write, Tape.move, insertedTape,
      ha, Nat.add_assoc] using ih a (carry :: left) hr

theorem insertedTape_size (carry : Symbol) (left right : List Symbol) :
    (insertedTape carry left right).size = left.length + right.length + 1 := by
  induction right generalizing carry left with
  | nil => simp [insertedTape, Tape.size]
  | cons a rest ih =>
    simp only [insertedTape, ih, List.length_cons]
    omega

/-- The insertion macro preserves the linear tape contents and adds its carry
at the original head position. Only the final head position changes. -/
theorem insertedTape_contents (carry : Symbol) (left right : List Symbol) :
    (insertedTape carry left right).left.reverse ++
        (insertedTape carry left right).right = left.reverse ++ carry :: right := by
  induction right generalizing carry left with
  | nil => simp [insertedTape]
  | cons a rest ih =>
    simpa [insertedTape, List.reverse_cons, List.append_assoc] using
      ih a (carry :: left)

/-- Return to the left end of a contiguous nonblank region. -/
def rewindMachine : Machine where
  states := 1
  start := 0
  code q a :=
    if q = 1 then .halt true
    else if a = .blank then .step .blank .right 1
    else .step a .left 0

@[simp] theorem rewind_code_scan (a : Symbol) :
    rewindMachine.code 0 a =
      (if a = .blank then .step .blank .right 1 else .step a .left 0) := rfl

@[simp] theorem rewind_code_halt (a : Symbol) :
    rewindMachine.code 1 a = .halt true := rfl

theorem rewind_run (left : List Symbol) (head : Symbol) (right : List Symbol)
    (hh : head ≠ .blank) (hl : ∀ a ∈ left, a ≠ .blank) :
    run rewindMachine (left.length + 3) ⟨0, ⟨left, head :: right⟩⟩ =
      some (true, ⟨[.blank], left.reverse ++ head :: right⟩) := by
  induction left generalizing head right with
  | nil =>
    simp [run, Tape.read, Tape.write, Tape.move, hh]
  | cons a rest ih =>
    have ha : a ≠ .blank := hl a (by simp)
    have hr : ∀ b ∈ rest, b ≠ .blank := by
      intro b hb
      exact hl b (by simp [hb])
    simpa [run, Tape.read, Tape.write, Tape.move, hh,
      List.reverse_cons, List.append_assoc, Nat.add_assoc] using
      ih a (head :: right) ha hr

/-- The same rewind contract when the left boundary blank is explicitly
represented; cells beyond that boundary are retained. -/
theorem rewind_boundary_run (left : List Symbol) (head : Symbol)
    (right back : List Symbol) (hh : head ≠ .blank)
    (hl : ∀ a ∈ left, a ≠ .blank) :
    run rewindMachine (left.length + 3)
      ⟨0, ⟨left ++ .blank :: back, head :: right⟩⟩ =
      some (true, ⟨.blank :: back, left.reverse ++ head :: right⟩) := by
  induction left generalizing head right with
  | nil => simp [run, Tape.read, Tape.write, Tape.move, hh]
  | cons a rest ih =>
    have ha : a ≠ .blank := hl a (by simp)
    have hr : ∀ b ∈ rest, b ≠ .blank := by
      intro b hb
      exact hl b (by simp [hb])
    simpa [run, Tape.read, Tape.write, Tape.move, hh,
      List.reverse_cons, List.append_assoc, Nat.add_assoc] using
      ih a (head :: right) ha hr

theorem insertedTape_left_length (carry : Symbol) (left right : List Symbol) :
    (insertedTape carry left right).left.length = left.length + right.length := by
  induction right generalizing carry left with
  | nil => simp [insertedTape]
  | cons a rest ih => simp [insertedTape, ih, Nat.add_comm, Nat.add_left_comm]

theorem insertedTape_append_left (carry : Symbol) (left right back : List Symbol) :
    insertedTape carry (left ++ back) right =
      ⟨(insertedTape carry left right).left ++ back,
        (insertedTape carry left right).right⟩ := by
  induction right generalizing carry left with
  | nil => rfl
  | cons a rest ih => simpa [insertedTape] using ih a (carry :: left)

theorem insertedTape_nonblank (carry : Symbol) (left right : List Symbol)
    (hc : carry ≠ .blank) (hl : ∀ a ∈ left, a ≠ .blank)
    (hr : ∀ a ∈ right, a ≠ .blank) :
    (∀ a ∈ (insertedTape carry left right).left, a ≠ .blank) ∧
      ∃ a, a ≠ .blank ∧ (insertedTape carry left right).right = [a] := by
  induction right generalizing carry left with
  | nil => exact ⟨hl, carry, hc, rfl⟩
  | cons a rest ih =>
    apply ih a (carry :: left) (hr a (by simp))
    · intro b hb
      rcases List.mem_cons.mp hb with hb | hb
      · simpa [hb] using hc
      · exact hl b hb
    · intro b hb
      exact hr b (by simp [hb])

def deleteCarryState : Symbol → Fin 9
  | .blank => 5
  | .bit false => 6
  | .bit true => 7
  | .sep => 8

def deleteCarrySymbol (q : Fin 9) : Symbol :=
  if q = 5 then .blank else if q = 6 then .bit false else
    if q = 7 then .bit true else .sep

/-- Remove the current cell by shifting the subsequent nonblank suffix left.
The machine finishes on the newly blank final cell. -/
def deleteMachine : Machine where
  states := 8
  start := 0
  code q a :=
    if q = 0 then .step a .right 1
    else if q = 1 then
      if a = .blank then .step .blank .left 3
      else .step a .left (deleteCarryState a)
    else if q = 2 then .step a .right 1
    else if q = 3 then .step .blank .stay 4
    else if q = 4 then .halt true
    else .step (deleteCarrySymbol q) .right 2

@[simp] theorem delete_code_start (a : Symbol) :
    deleteMachine.code 0 a = .step a .right 1 := rfl

@[simp] theorem delete_code_read (a : Symbol) :
    deleteMachine.code 1 a =
      (if a = .blank then .step .blank .left 3
        else .step a .left (deleteCarryState a)) := rfl

@[simp] theorem delete_code_advance (a : Symbol) :
    deleteMachine.code 2 a = .step a .right 1 := rfl

@[simp] theorem delete_code_clear (a : Symbol) :
    deleteMachine.code 3 a = .step .blank .stay 4 := rfl

@[simp] theorem delete_code_halt (a : Symbol) :
    deleteMachine.code 4 a = .halt true := rfl

@[simp] theorem delete_code_carry (carry a : Symbol) :
    deleteMachine.code (deleteCarryState carry) a = .step carry .right 2 := by
  cases carry with
  | blank => rfl
  | bit b => cases b <;> rfl
  | sep => rfl

theorem delete_shift_run (placeholder : Symbol) (left right : List Symbol)
    (h : ∀ a ∈ right, a ≠ .blank) :
    run deleteMachine (3 * right.length + 3) ⟨1, ⟨placeholder :: left, right⟩⟩ =
      some (true, ⟨right.reverse ++ left, [.blank, .blank]⟩) := by
  induction right generalizing placeholder left with
  | nil => simp [run, Tape.read, Tape.write, Tape.move]
  | cons a rest ih =>
    have ha : a ≠ .blank := h a (by simp)
    have hr : ∀ b ∈ rest, b ≠ .blank := by
      intro b hb
      exact h b (by simp [hb])
    simpa [run, Tape.read, Tape.write, Tape.move, ha, Nat.mul_add,
      List.reverse_cons, List.append_assoc, Nat.add_assoc] using
      ih a (a :: left) hr

/-- Exact execution time for deleting a cell before a nonblank suffix. -/
theorem delete_run (head : Symbol) (left right : List Symbol)
    (h : ∀ a ∈ right, a ≠ .blank) :
    run deleteMachine (3 * right.length + 4) ⟨0, ⟨left, head :: right⟩⟩ =
      some (true, ⟨right.reverse ++ left, [.blank, .blank]⟩) := by
  simpa [run, Tape.read, Tape.write, Tape.move, Nat.add_assoc] using
    delete_shift_run head left right h

theorem write_read_of_nonempty (t : Tape) (h : t.right ≠ []) :
    t.write t.read = t := by
  cases t with
  | mk left right =>
    cases right with
    | nil => simp at h
    | cons a rest => rfl

/-- Redirect successful termination to another finite control state; every
redirect is one genuine tape instruction. -/
def continueInstruction {m n : Nat} (rename : Fin m → Fin n)
    (next : Fin n) (read : Symbol) : Instruction m → Instruction n
  | .halt true => .step read .stay next
  | .halt false => .halt false
  | .step a d q => .step a d (rename q)

/-- Link a successful macro execution to a continuation without altering its
tape. A represented head cell is required because writing an implicit blank
materializes that blank in this tape representation. -/
theorem run_continue (M N : Machine)
    (rename : Fin (M.states + 1) → Fin (N.states + 1))
    (next : Fin (N.states + 1))
    (hcode : ∀ q a, N.code (rename q) a =
      continueInstruction rename next a (M.code q a))
    (fuel : Nat) (c : Config M) (t : Tape)
    (hrun : run M fuel c = some (true, t)) (ht : t.right ≠ [])
    (nextFuel : Nat) (result : Bool × Tape)
    (hnext : run N nextFuel ⟨next, t⟩ = some result) :
    run N (fuel + nextFuel) ⟨rename c.state, c.tape⟩ = some result := by
  induction fuel generalizing c with
  | zero => simp [run] at hrun
  | succ fuel ih =>
    cases hc : M.code c.state c.tape.read with
    | halt decision =>
      cases decision with
      | false => simp [run, hc] at hrun
      | true =>
        have hct : c.tape = t := by simpa [run, hc] using hrun
        have hw : c.tape.write c.tape.read = t := by
          rw [hct]
          exact write_read_of_nonempty t ht
        have hext := run_mono N (Nat.le_add_left nextFuel fuel) ⟨next, t⟩ result hnext
        simpa [Nat.succ_add, run, hcode, hc, continueInstruction, hw, Tape.move] using hext
    | step a d q =>
      simp only [run, hc] at hrun
      simpa [Nat.succ_add, run, hcode, hc, continueInstruction] using
        ih ⟨q, (c.tape.write a).move d⟩ hrun

def sequenceLeft (M N : Machine) (q : Fin (M.states + 1)) :
    Fin (M.states + N.states + 1 + 1) :=
  ⟨q.val, by have := q.isLt; omega⟩

def sequenceRight (M N : Machine) (q : Fin (N.states + 1)) :
    Fin (M.states + N.states + 1 + 1) :=
  ⟨M.states + 1 + q.val, by have := q.isLt; omega⟩

/-- A concrete finite machine that runs `M`, then starts `N` on `M`'s final
tape if `M` succeeds. A rejecting halt of `M` is preserved. -/
def sequenceMachine (M N : Machine) : Machine where
  states := M.states + N.states + 1
  start := sequenceLeft M N M.start
  code q a :=
    if h : q.val < M.states + 1 then
      continueInstruction (sequenceLeft M N) (sequenceRight M N N.start) a
        (M.code ⟨q.val, h⟩ a)
    else
      (N.code ⟨q.val - (M.states + 1), by have := q.isLt; omega⟩ a).mapState
        (sequenceRight M N)

theorem sequence_code_left (M N : Machine) (q : Fin (M.states + 1)) (a : Symbol) :
    (sequenceMachine M N).code (sequenceLeft M N q) a =
      continueInstruction (sequenceLeft M N) (sequenceRight M N N.start) a (M.code q a) := by
  simp [sequenceMachine, sequenceLeft, q.isLt]

theorem sequence_code_right (M N : Machine) (q : Fin (N.states + 1)) (a : Symbol) :
    (sequenceMachine M N).code (sequenceRight M N q) a =
      (N.code q a).mapState (sequenceRight M N) := by
  have h : ¬ M.states + 1 + q.val < M.states + 1 := by omega
  simp [sequenceMachine, sequenceRight, h]

/-- Sequential composition with an additive instruction budget. -/
theorem sequence_run (M N : Machine) (fuel nextFuel : Nat) (c : Config M)
    (t : Tape) (result : Bool × Tape)
    (hrun : run M fuel c = some (true, t)) (ht : t.right ≠ [])
    (hnext : run N nextFuel ⟨N.start, t⟩ = some result) :
    run (sequenceMachine M N) (fuel + nextFuel)
      ⟨sequenceLeft M N c.state, c.tape⟩ = some result := by
  apply run_continue M (sequenceMachine M N) (sequenceLeft M N)
    (sequenceRight M N N.start) (sequence_code_left M N) fuel c t hrun ht nextFuel result
  rw [run_rename N (sequenceMachine M N) (sequenceRight M N)
    (sequence_code_right M N) nextFuel ⟨N.start, t⟩]
  exact hnext

def insertRewindMachine (carry : Symbol) : Machine :=
  sequenceMachine (insertMachine carry) rewindMachine

/-- A linked insertion-and-rewind machine, starting inside a nonblank region
whose left boundary blank is represented explicitly. -/
theorem insert_rewind_run (carry : Symbol) (left right back : List Symbol)
    (hc : carry ≠ .blank) (hl : ∀ a ∈ left, a ≠ .blank)
    (hr : ∀ a ∈ right, a ≠ .blank) :
    run (insertRewindMachine carry)
      ((right.length + 2) + (left.length + right.length + 3))
      ⟨(insertRewindMachine carry).start, ⟨left ++ .blank :: back, right⟩⟩ =
      some (true, ⟨.blank :: back, left.reverse ++ carry :: right⟩) := by
  let t := insertedTape carry left right
  obtain ⟨htleft, a, ha, htright⟩ := insertedTape_nonblank carry left right hc hl hr
  have hins := insert_run carry carry (left ++ .blank :: back) right hr
  rw [insertedTape_append_left] at hins
  have hrew := rewind_boundary_run t.left a [] back ha htleft
  have hcontents : t.left.reverse ++ [a] = left.reverse ++ carry :: right := by
    rw [← htright]
    exact insertedTape_contents carry left right
  rw [hcontents] at hrew
  have hlen : t.left.length = left.length + right.length :=
    insertedTape_left_length carry left right
  rw [hlen, ← htright] at hrew
  exact sequence_run (insertMachine carry) rewindMachine (right.length + 2)
    (left.length + right.length + 3) ⟨symbolState carry, ⟨left ++ .blank :: back, right⟩⟩
    ⟨t.left ++ .blank :: back, t.right⟩ _ hins (by simp [t, htright]) hrew

/-- Skip a fixed number of separators, retaining only a finite counter. -/
@[reducible] def seekMachine (register : Nat) : Machine where
  states := register + 1
  start := ⟨register + 1, by omega⟩
  code q a :=
    if q.val = 0 then .halt true
    else match a with
    | .blank => .halt false
    | .bit b => .step (.bit b) .right q
    | .sep => .step .sep .right ⟨q.val - 1, by have := q.isLt; omega⟩

theorem seek_code_bit (register : Nat) (q : Fin (register + 1 + 1))
    (hq : q ≠ 0) (b : Bool) :
      (seekMachine register).code q (.bit b) = .step (.bit b) .right q := by
  have hv : q.val ≠ 0 := fun h => hq (Fin.ext h)
  simp [seekMachine, hv]

@[simp] theorem seek_code_halt (register : Nat) (a : Symbol) :
    (seekMachine register).code 0 a = .halt true := by
  simp [seekMachine]

theorem seek_code_separator (register : Nat) (q : Fin (register + 1 + 1))
    (hq : q ≠ 0) :
    (seekMachine register).code q .sep =
      .step .sep .right (⟨q.val - 1, by have := q.isLt; omega⟩ : Fin (register + 1 + 1)) := by
  have hv : q.val ≠ 0 := fun h => hq (Fin.ext h)
  simp [seekMachine, hv]

theorem seek_separator_run (register : Nat) (q : Fin (register + 1 + 1))
    (hq : q ≠ 0) (left right : List Symbol) (fuel : Nat) :
    run (seekMachine register) (fuel + 1) ⟨q, ⟨left, .sep :: right⟩⟩ =
    run (seekMachine register) fuel
      ⟨⟨q.val - 1, by change q.val - 1 < register + 1 + 1; have := q.isLt; omega⟩,
        ⟨.sep :: left, right⟩⟩ := by
  simp [run, Tape.read, Tape.write, Tape.move, hq]

/-- Scanning a run of bits preserves the finite separator counter and costs
one machine instruction per bit. -/
theorem seek_bits_run (register : Nat) (q : Fin (register + 1 + 1))
    (hq : q ≠ 0) (bits : List Bool) (left right : List Symbol) (fuel : Nat) :
    run (seekMachine register) (bits.length + fuel)
      ⟨q, ⟨left, bits.map Symbol.bit ++ right⟩⟩ =
    run (seekMachine register) fuel
      ⟨q, ⟨(bits.map Symbol.bit).reverse ++ left, right⟩⟩ := by
  induction bits generalizing left with
  | nil => simp
  | cons b rest ih =>
    simpa [Nat.succ_add, run, Tape.read, Tape.write, Tape.move,
      hq, List.reverse_cons, List.append_assoc] using
      ih (Symbol.bit b :: left)

/-- The region preceding a chosen stack: each earlier stack has a separator
followed by its bits. The chosen stack's separator follows this region. -/
def stackPrefix : List (List Bool) → List Symbol
  | [] => []
  | bits :: rest => .sep :: (bits.map Symbol.bit ++ stackPrefix rest)

theorem seek_run (register : Nat) (before : List (List Bool))
    (hbound : before.length + 1 < register + 1 + 1)
    (left right : List Symbol) :
    run (seekMachine register) ((stackPrefix before).length + 2)
      ⟨⟨before.length + 1, hbound⟩, ⟨left, stackPrefix before ++ .sep :: right⟩⟩ =
      some (true, ⟨.sep :: ((stackPrefix before).reverse ++ left), right⟩) := by
  induction before generalizing left with
  | nil =>
    simp [stackPrefix, run, Tape.read, Tape.write, Tape.move]
  | cons bits rest ih =>
    have hrest : rest.length + 1 < register + 1 + 1 := by simp at hbound; omega
    have hq : (⟨rest.length + 1, hrest⟩ : Fin (register + 1 + 1)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have hq' : (⟨(bits :: rest).length + 1, hbound⟩ : Fin (register + 1 + 1)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have hskip := seek_bits_run register ⟨rest.length + 1, hrest⟩ hq bits
      (.sep :: left) (stackPrefix rest ++ .sep :: right) ((stackPrefix rest).length + 2)
    have hresult := hskip.trans (ih hrest ((bits.map Symbol.bit).reverse ++ .sep :: left))
    have htime : (stackPrefix (bits :: rest)).length + 2 =
        (bits.length + ((stackPrefix rest).length + 2)) + 1 := by
      simp [stackPrefix]
      omega
    rw [htime]
    simp only [stackPrefix, List.cons_append, List.append_assoc]
    rw [seek_separator_run register _ hq']
    simpa [stackPrefix, List.reverse_cons, List.reverse_append, List.append_assoc] using hresult

theorem stackPrefix_nonblank (before : List (List Bool)) :
    ∀ a ∈ stackPrefix before, a ≠ .blank := by
  induction before with
  | nil => simp [stackPrefix]
  | cons bits rest ih =>
    intro a ha
    simp only [stackPrefix, List.mem_cons, List.mem_append, List.mem_map] at ha
    rcases ha with ha | ⟨b, _, hb⟩ | ha
    · subst a
      simp
    · subst a
      simp
    · exact ih a ha

/-- Push one bit onto a specified stack in the separator-delimited tape
representation, then return to its left boundary. -/
def pushMachine (register : Nat) (value : Bool) : Machine :=
  sequenceMachine (seekMachine register) (insertRewindMachine (.bit value))

theorem push_register_run_general (capacity : Nat) (before : List (List Bool))
    (hcapacity : before.length ≤ capacity) (value : Bool)
    (right : List Symbol) (hr : ∀ a ∈ right, a ≠ .blank) (hne : right ≠ []) :
    run (pushMachine capacity value)
      (2 * ((stackPrefix before).length + 1 + right.length) + 6)
      ⟨sequenceLeft (seekMachine capacity) (insertRewindMachine (.bit value))
          ⟨before.length + 1, by change before.length + 1 < capacity + 1 + 1; omega⟩,
        ⟨[.blank], stackPrefix before ++ .sep :: right⟩⟩ =
      some (true, ⟨[.blank], stackPrefix before ++ .sep :: .bit value :: right⟩) := by
  have hseek := seek_run capacity before (by omega) [.blank] right
  have hl : ∀ a ∈ .sep :: (stackPrefix before).reverse, a ≠ .blank := by
    intro a ha
    rcases List.mem_cons.mp ha with ha | ha
    · subst a
      decide
    · exact stackPrefix_nonblank before a (by simpa using ha)
  have hins := insert_rewind_run (.bit value) (.sep :: (stackPrefix before).reverse)
    right [] (by simp) hl hr
  have hnext :
      run (insertRewindMachine (.bit value))
        ((right.length + 2) + ((stackPrefix before).length + 1 + right.length + 3))
        ⟨(insertRewindMachine (.bit value)).start,
          ⟨.sep :: ((stackPrefix before).reverse ++ [.blank]), right⟩⟩ =
      some (true, ⟨[.blank], stackPrefix before ++ .sep :: .bit value :: right⟩) := by
    simpa [List.reverse_cons, List.append_assoc] using hins
  have hseq := sequence_run (seekMachine capacity) (insertRewindMachine (.bit value))
    ((stackPrefix before).length + 2)
    ((right.length + 2) + ((stackPrefix before).length + 1 + right.length + 3))
    ⟨⟨before.length + 1, by change before.length + 1 < capacity + 1 + 1; omega⟩,
      ⟨[.blank], stackPrefix before ++ .sep :: right⟩⟩
    ⟨.sep :: ((stackPrefix before).reverse ++ [.blank]), right⟩ _ hseek hne hnext
  have htime : (stackPrefix before).length + 2 +
      (right.length + 2 + ((stackPrefix before).length + 1 + right.length + 3)) =
      2 * ((stackPrefix before).length + 1 + right.length) + 6 := by omega
  rw [htime] at hseq
  exact hseq

theorem push_register_run (before : List (List Bool)) (value : Bool)
    (right : List Symbol) (hr : ∀ a ∈ right, a ≠ .blank) (hne : right ≠ []) :
    run (pushMachine before.length value)
      (2 * ((stackPrefix before).length + 1 + right.length) + 6)
      ⟨(pushMachine before.length value).start,
        ⟨[.blank], stackPrefix before ++ .sep :: right⟩⟩ =
      some (true, ⟨[.blank], stackPrefix before ++ .sep :: .bit value :: right⟩) :=
  push_register_run_general before.length before (Nat.le_refl _) value right hr hne

end Complexity.StackCompiler
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/TapeEquiv.lean` (module `CobhamLean.Vendor.Complexity.TapeEquiv`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/TapeEquiv.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
The zipper representation permits redundant trailing blank cells. This module
identifies representations having the same blank-padded symbols at every offset
from the head. Every machine operation and bounded run respects this relation.
-/

@[expose] public section

namespace Complexity

/-- Equality of finite lists regarded as infinite blank-padded symbol streams. -/
def BlankEq (xs ys : List Symbol) : Prop :=
  ∀ n, xs.getD n .blank = ys.getD n .blank

namespace BlankEq

theorem refl (xs : List Symbol) : BlankEq xs xs := fun _ => rfl

theorem symm {xs ys : List Symbol} (h : BlankEq xs ys) : BlankEq ys xs :=
  fun n => (h n).symm

theorem trans {xs ys zs : List Symbol} (h : BlankEq xs ys) (h' : BlankEq ys zs) :
    BlankEq xs zs := fun n => (h n).trans (h' n)

theorem head {xs ys : List Symbol} (h : BlankEq xs ys) :
    xs.headD .blank = ys.headD .blank := by
  simpa only [List.headD_eq_getD] using h 0

theorem drop_one {xs ys : List Symbol} (h : BlankEq xs ys) :
    BlankEq (xs.drop 1) (ys.drop 1) := by
  intro n
  have hn := h (n + 1)
  cases xs <;> cases ys
  · rfl
  · simpa [List.getD_cons_succ] using hn
  · simpa [List.getD_cons_succ] using hn
  · simpa [List.getD_cons_succ] using hn

theorem cons {xs ys : List Symbol} (h : BlankEq xs ys) (a : Symbol) :
    BlankEq (a :: xs) (a :: ys) := by
  intro n
  cases n with
  | zero => rfl
  | succ n => simpa only [List.getD_cons_succ] using h n

theorem replicate_blank (n : Nat) : BlankEq (List.replicate n .blank) [] := by
  induction n with
  | zero => exact refl []
  | succ n ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      simpa only [List.replicate_succ, List.getD_cons_succ, List.getD_nil]
        using ih i

theorem append_blanks (xs : List Symbol) (n : Nat) :
    BlankEq (xs ++ List.replicate n .blank) xs := by
  induction xs with
  | nil => exact replicate_blank n
  | cons a xs ih => exact ih.cons a

theorem bits {xs ys : List Symbol} (h : BlankEq xs ys) :
    Tape.bits xs = Tape.bits ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hh : Symbol.blank = y := by
        simpa only [List.getD_nil, List.getD_cons_zero] using h 0
      subst y
      rfl
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hh : x = Symbol.blank := by
        simpa only [List.getD_nil, List.getD_cons_zero] using h 0
      subst x
      rfl
    | cons y ys =>
      have hh : x = y := by
        simpa only [List.getD_cons_zero] using h 0
      subst y
      have ht : BlankEq xs ys := by
        intro n
        simpa only [List.getD_cons_succ] using h (n + 1)
      cases x with
      | blank => rfl
      | sep => rfl
      | bit b => exact congrArg (List.cons b) (ih ht)

end BlankEq

namespace Tape

/-- The tapes agree at every offset from their heads; explicit trailing blanks
and implicit trailing blanks have the same meaning. -/
def Equivalent (t u : Tape) : Prop :=
  BlankEq t.left u.left ∧ BlankEq t.right u.right

/-- Materialize additional blank cells at the far end of each tape half. -/
def pad (t : Tape) (leftPadding rightPadding : Nat) : Tape :=
  ⟨t.left ++ List.replicate leftPadding .blank,
   t.right ++ List.replicate rightPadding .blank⟩

theorem pad_equivalent (t : Tape) (leftPadding rightPadding : Nat) :
    (t.pad leftPadding rightPadding).Equivalent t :=
  ⟨BlankEq.append_blanks _ _, BlankEq.append_blanks _ _⟩

namespace Equivalent

theorem refl (t : Tape) : Equivalent t t := ⟨BlankEq.refl _, BlankEq.refl _⟩

theorem symm {t u : Tape} (h : Equivalent t u) : Equivalent u t :=
  ⟨h.1.symm, h.2.symm⟩

theorem trans {t u v : Tape} (h : Equivalent t u) (h' : Equivalent u v) :
    Equivalent t v := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem read {t u : Tape} (h : Equivalent t u) : t.read = u.read := h.2.head

theorem write {t u : Tape} (h : Equivalent t u) (a : Symbol) :
    Equivalent (t.write a) (u.write a) :=
  ⟨h.1, h.2.drop_one.cons a⟩

end Equivalent

theorem move_left_eq (t : Tape) :
    t.move .left = ⟨t.left.drop 1, t.left.headD .blank :: t.right⟩ := by
  cases t with
  | mk left right => cases left <;> rfl

theorem move_right_eq (t : Tape) :
    t.move .right = ⟨t.right.headD .blank :: t.left, t.right.drop 1⟩ := by
  cases t with
  | mk left right => cases right <;> rfl

namespace Equivalent

theorem move {t u : Tape} (h : Equivalent t u) (d : Move) :
    Equivalent (t.move d) (u.move d) := by
  cases d with
  | stay => exact h
  | left =>
    rw [move_left_eq, move_left_eq]
    refine ⟨h.1.drop_one, ?_⟩
    change BlankEq (t.left.headD .blank :: t.right) (u.left.headD .blank :: u.right)
    rw [h.1.head]
    exact h.2.cons _
  | right =>
    rw [move_right_eq, move_right_eq]
    refine ⟨?_, h.2.drop_one⟩
    change BlankEq (t.right.headD .blank :: t.left) (u.right.headD .blank :: u.left)
    rw [h.2.head]
    exact h.1.cons _

theorem output {t u : Tape} (h : Equivalent t u) : t.output = u.output := h.2.bits

end Equivalent

end Tape

/-- Agreement of bounded-run observations, including exhaustion of the bound,
the Boolean halting decision, and the contents of the infinite tape. -/
def ResultEquivalent : Option (Bool × Tape) → Option (Bool × Tape) → Prop
  | none, none => True
  | some (b, t), some (b', t') => b = b' ∧ t.Equivalent t'
  | _, _ => False

/-- Replacing explicit trailing blanks by implicit blanks does not affect any
bounded computation, and does not alter the instruction count. -/
theorem run_equivalent (M : Machine) (fuel : Nat) (q : Fin (M.states + 1))
    (t u : Tape) (h : t.Equivalent u) :
    ResultEquivalent (run M fuel ⟨q, t⟩) (run M fuel ⟨q, u⟩) := by
  induction fuel generalizing q t u with
  | zero => trivial
  | succ fuel ih =>
    simp only [run]
    rw [← h.read]
    cases hcode : M.code q t.read with
    | halt b => exact ⟨rfl, h⟩
    | step a d q' => exact ih q' _ _ ((h.write a).move d)

/-- A halting run on one representation also halts on an equivalent
representation within the identical bound, with the same decision and output. -/
theorem run_some_of_equivalent (M : Machine) (fuel : Nat)
    (q : Fin (M.states + 1)) (t u : Tape) (h : t.Equivalent u)
    (b : Bool) (t' : Tape) (hrun : run M fuel ⟨q, t⟩ = some (b, t')) :
    ∃ u', run M fuel ⟨q, u⟩ = some (b, u') ∧ t'.Equivalent u' := by
  have hres := run_equivalent M fuel q t u h
  rw [hrun] at hres
  cases hu : run M fuel ⟨q, u⟩ with
  | none => simp [hu, ResultEquivalent] at hres
  | some result =>
    obtain ⟨b', u'⟩ := result
    have hh : b = b' ∧ t'.Equivalent u' := by
      simpa only [hu, ResultEquivalent] using hres
    obtain ⟨rfl, heq⟩ := hh
    exact ⟨u', rfl, heq⟩

end Complexity
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackPop.lean` (module `CobhamLean.Vendor.Complexity.StackPop`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackPop.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Concrete deletion and return-to-boundary macros for the stack-machine compiler.
The controller inspects the stack's top cell before entering these macros, so
the removed bit and the continuation branch are already in finite control.
-/

@[expose] public section

namespace Complexity.StackCompiler

set_option backward.isDefEq.respectTransparency false

@[simp] theorem sequenceMachine_start (M N : Machine) :
    (sequenceMachine M N).start = sequenceLeft M N M.start := rfl

@[simp] theorem deleteMachine_start : deleteMachine.start = 0 := rfl

@[simp] theorem rewindMachine_start : rewindMachine.start = 0 := rfl

/-- Move one cell left, preserving the scanned cell, then halt successfully. -/
def moveLeftMachine : Machine where
  states := 1
  start := 0
  code q a := if q = 0 then .step a .left 1 else .halt true

theorem moveLeft_run (head previous : Symbol) (left right : List Symbol) :
    run moveLeftMachine 2 ⟨moveLeftMachine.start, ⟨previous :: left, head :: right⟩⟩ =
      some (true, ⟨left, previous :: head :: right⟩) := by
  simp [moveLeftMachine, run, Tape.read, Tape.write, Tape.move]

/-- From the first blank after a nonblank region, return to its beginning. -/
def rewindFromBlankMachine : Machine := sequenceMachine moveLeftMachine rewindMachine

theorem rewind_from_blank_run (beforeCells back right : List Symbol)
    (hp : beforeCells ≠ []) (hn : ∀ a ∈ beforeCells, a ≠ .blank) :
    run rewindFromBlankMachine (beforeCells.length + 4)
      ⟨rewindFromBlankMachine.start, ⟨beforeCells ++ .blank :: back, .blank :: right⟩⟩ =
      some (true, ⟨.blank :: back, beforeCells.reverse ++ .blank :: right⟩) := by
  cases beforeCells with
  | nil => simp at hp
  | cons a rest =>
    have ha := hn a (by simp)
    have hr : ∀ b ∈ rest, b ≠ .blank := fun b hb => hn b (by simp [hb])
    have hm := moveLeft_run .blank a (rest ++ .blank :: back) right
    have hw := rewind_boundary_run rest a (.blank :: right) back ha hr
    have hs := sequence_run moveLeftMachine rewindMachine 2 (rest.length + 3)
      ⟨moveLeftMachine.start, ⟨a :: (rest ++ .blank :: back), .blank :: right⟩⟩
      ⟨rest ++ .blank :: back, a :: .blank :: right⟩ _ hm (by simp) hw
    simpa [rewindFromBlankMachine, List.reverse_cons, List.append_assoc,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs

/-- Delete one cell, shift the suffix left, and return to the boundary. -/
def deleteRewindMachine : Machine := sequenceMachine deleteMachine rewindFromBlankMachine

/-- The exact tape after deletion has two explicit trailing blanks. Its
nonblank contents are precisely the original contents with the head removed. -/
theorem delete_rewind_run (head : Symbol) (beforeCells suffix : List Symbol)
    (hp : beforeCells ≠ []) (hbeforeCells : ∀ a ∈ beforeCells, a ≠ .blank)
    (hsuffix : ∀ a ∈ suffix, a ≠ .blank) :
    run deleteRewindMachine (beforeCells.length + 4 * suffix.length + 8)
      ⟨deleteRewindMachine.start, ⟨beforeCells ++ [.blank], head :: suffix⟩⟩ =
      some (true, ⟨[.blank], beforeCells.reverse ++ suffix ++ [.blank, .blank]⟩) := by
  have hd := delete_run head (beforeCells ++ [.blank]) suffix hsuffix
  rw [← deleteMachine_start] at hd
  have hn : ∀ a ∈ suffix.reverse ++ beforeCells, a ≠ .blank := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hsuffix a (by simpa using ha)
    · exact hbeforeCells a ha
  have hne : suffix.reverse ++ beforeCells ≠ [] := by
    intro h
    exact hp (List.append_eq_nil_iff.mp h).2
  have hw := rewind_from_blank_run (suffix.reverse ++ beforeCells) [] [.blank] hne hn
  have hs := sequence_run deleteMachine rewindFromBlankMachine
    (3 * suffix.length + 4) ((suffix.reverse ++ beforeCells).length + 4)
    ⟨deleteMachine.start, ⟨beforeCells ++ [.blank], head :: suffix⟩⟩
    ⟨suffix.reverse ++ (beforeCells ++ [.blank]), [.blank, .blank]⟩ _ hd (by simp)
    (by simpa only [List.append_assoc] using hw)
  have htime : (3 * suffix.length + 4) + ((suffix.reverse ++ beforeCells).length + 4) =
      beforeCells.length + 4 * suffix.length + 8 := by
    simp only [List.length_append, List.length_reverse]
    omega
  rw [htime] at hs
  simpa only [deleteRewindMachine, sequenceMachine_start, List.reverse_append, List.reverse_reverse,
    List.append_assoc] using hs

/-- Explicit trailing blanks in the macro's output are semantically invisible. -/
theorem delete_rewind_equivalent (beforeCells suffix : List Symbol) :
    (⟨[.blank], beforeCells.reverse ++ suffix ++ [.blank, .blank]⟩ : Tape).Equivalent
      ⟨[.blank], beforeCells.reverse ++ suffix⟩ := by
  exact ⟨BlankEq.refl _, BlankEq.append_blanks _ 2⟩

/-- A deletion from any equivalent tape representation has the same bounded
behavior and returns a tape equivalent to the canonical updated encoding. -/
theorem delete_rewind_of_equivalent (head : Symbol) (beforeCells suffix : List Symbol)
    (hp : beforeCells ≠ []) (hbeforeCells : ∀ a ∈ beforeCells, a ≠ .blank)
    (hsuffix : ∀ a ∈ suffix, a ≠ .blank) (t : Tape)
    (ht : (⟨beforeCells ++ [.blank], head :: suffix⟩ : Tape).Equivalent t) :
    ∃ out, run deleteRewindMachine (beforeCells.length + 4 * suffix.length + 8)
      ⟨deleteRewindMachine.start, t⟩ = some (true, out) ∧
      out.Equivalent ⟨[.blank], beforeCells.reverse ++ suffix⟩ := by
  obtain ⟨out, hr, he⟩ := run_some_of_equivalent deleteRewindMachine
    (beforeCells.length + 4 * suffix.length + 8) deleteRewindMachine.start
    ⟨beforeCells ++ [.blank], head :: suffix⟩ t ht true
    ⟨[.blank], beforeCells.reverse ++ suffix ++ [.blank, .blank]⟩
    (delete_rewind_run head beforeCells suffix hp hbeforeCells hsuffix)
  exact ⟨out, hr, he.symm.trans (delete_rewind_equivalent beforeCells suffix)⟩

/-- Returning after a peek or an empty-stack test leaves the register encoding
unchanged. The current head may be a bit or the next separator. -/
theorem rewind_register_run (before : List (List Bool)) (head : Symbol)
    (right : List Symbol) (hh : head ≠ .blank) :
    run rewindMachine ((stackPrefix before).length + 4)
      ⟨rewindMachine.start,
        ⟨.sep :: ((stackPrefix before).reverse ++ [.blank]), head :: right⟩⟩ =
      some (true, ⟨[.blank], stackPrefix before ++ .sep :: head :: right⟩) := by
  have hn : ∀ a ∈ .sep :: (stackPrefix before).reverse, a ≠ .blank := by
    intro a ha
    rcases List.mem_cons.mp ha with ha | ha
    · subst a
      decide
    · exact stackPrefix_nonblank before a (by simpa using ha)
  have h := rewind_boundary_run (.sep :: (stackPrefix before).reverse) head right [] hh hn
  simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc, rewindMachine] using h

/-- Specialization of deletion to a nonempty stack immediately after seeking
its separator. All earlier stacks are restored unchanged. -/
theorem pop_register_run (before : List (List Bool)) (bit : Bool)
    (suffix : List Symbol) (hsuffix : ∀ a ∈ suffix, a ≠ .blank) :
    run deleteRewindMachine ((stackPrefix before).length + 4 * suffix.length + 9)
      ⟨deleteRewindMachine.start,
        ⟨.sep :: ((stackPrefix before).reverse ++ [.blank]), .bit bit :: suffix⟩⟩ =
      some (true,
        ⟨[.blank], stackPrefix before ++ .sep :: (suffix ++ [.blank, .blank])⟩) := by
  have hn : ∀ a ∈ .sep :: (stackPrefix before).reverse, a ≠ .blank := by
    intro a ha
    rcases List.mem_cons.mp ha with ha | ha
    · subst a
      decide
    · exact stackPrefix_nonblank before a (by simpa using ha)
  have h := delete_rewind_run (.bit bit) (.sep :: (stackPrefix before).reverse)
    suffix (by simp) hn hsuffix
  have htime : (.sep :: (stackPrefix before).reverse).length + 4 * suffix.length + 8 =
      (stackPrefix before).length + 4 * suffix.length + 9 := by
    simp only [List.length_cons, List.length_reverse]
    omega
  rw [htime] at h
  simpa only [List.reverse_cons, List.reverse_reverse, List.singleton_append,
    List.cons_append, List.append_assoc, List.nil_append] using h

theorem push_register_of_equivalent (before : List (List Bool)) (value : Bool)
    (right : List Symbol) (hr : ∀ a ∈ right, a ≠ .blank) (hne : right ≠ [])
    (t : Tape)
    (ht : (⟨[.blank], stackPrefix before ++ .sep :: right⟩ : Tape).Equivalent t) :
    ∃ out, run (pushMachine before.length value)
      (2 * ((stackPrefix before).length + 1 + right.length) + 6)
      ⟨(pushMachine before.length value).start, t⟩ = some (true, out) ∧
      out.Equivalent ⟨[.blank], stackPrefix before ++ .sep :: .bit value :: right⟩ := by
  obtain ⟨out, hrun, he⟩ := run_some_of_equivalent (pushMachine before.length value)
    (2 * ((stackPrefix before).length + 1 + right.length) + 6)
    (pushMachine before.length value).start
    ⟨[.blank], stackPrefix before ++ .sep :: right⟩ t ht true
    ⟨[.blank], stackPrefix before ++ .sep :: .bit value :: right⟩
    (push_register_run before value right hr hne)
  exact ⟨out, hrun, he.symm⟩

theorem rewind_register_of_equivalent (before : List (List Bool)) (head : Symbol)
    (right : List Symbol) (hh : head ≠ .blank) (t : Tape)
    (ht : (⟨.sep :: ((stackPrefix before).reverse ++ [.blank]), head :: right⟩ : Tape).Equivalent t) :
    ∃ out, run rewindMachine ((stackPrefix before).length + 4)
      ⟨rewindMachine.start, t⟩ = some (true, out) ∧
      out.Equivalent ⟨[.blank], stackPrefix before ++ .sep :: head :: right⟩ := by
  obtain ⟨out, hrun, he⟩ := run_some_of_equivalent rewindMachine
    ((stackPrefix before).length + 4) rewindMachine.start
    ⟨.sep :: ((stackPrefix before).reverse ++ [.blank]), head :: right⟩ t ht true
    ⟨[.blank], stackPrefix before ++ .sep :: head :: right⟩
    (rewind_register_run before head right hh)
  exact ⟨out, hrun, he.symm⟩

theorem pop_register_of_equivalent (before : List (List Bool)) (bit : Bool)
    (suffix : List Symbol) (hsuffix : ∀ a ∈ suffix, a ≠ .blank) (t : Tape)
    (ht : (⟨.sep :: ((stackPrefix before).reverse ++ [.blank]), .bit bit :: suffix⟩ : Tape).Equivalent t) :
    ∃ out, run deleteRewindMachine ((stackPrefix before).length + 4 * suffix.length + 9)
      ⟨deleteRewindMachine.start, t⟩ = some (true, out) ∧
      out.Equivalent ⟨[.blank], stackPrefix before ++ .sep :: suffix⟩ := by
  obtain ⟨out, hrun, he⟩ := run_some_of_equivalent deleteRewindMachine
    ((stackPrefix before).length + 4 * suffix.length + 9) deleteRewindMachine.start
    ⟨.sep :: ((stackPrefix before).reverse ++ [.blank]), .bit bit :: suffix⟩ t ht true
    ⟨[.blank], stackPrefix before ++ .sep :: (suffix ++ [.blank, .blank])⟩
    (pop_register_run before bit suffix hsuffix)
  have hblank : (⟨[.blank], stackPrefix before ++ .sep :: (suffix ++ [.blank, .blank])⟩ : Tape).Equivalent
      ⟨[.blank], stackPrefix before ++ .sep :: suffix⟩ := by
    have hb := BlankEq.append_blanks (stackPrefix before ++ .sep :: suffix) 2
    exact ⟨BlankEq.refl _, by simpa [List.append_assoc] using hb⟩
  exact ⟨out, hrun, he.symm.trans hblank⟩

end Complexity.StackCompiler
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackEncoding.lean` (module `CobhamLean.Vendor.Complexity.StackEncoding`). 75 standalone occurrence(s) of ['stacks', 'variables'] written with guillemets. Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackEncoding.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
@[expose] public section
namespace Complexity.StackEncoding
open StackCompiler
open StackMachine (Registers)

def registersList {«stacks» : Nat} (r : Registers «stacks») := List.ofFn r

def before {«stacks» : Nat} (r : Registers «stacks») (k : Fin («stacks» + 1)) :=
  (registersList r).take k.val

def after {«stacks» : Nat} (r : Registers «stacks») (k : Fin («stacks» + 1)) :=
  (registersList r).drop (k.val + 1)

def tail {«stacks» : Nat} (r : Registers «stacks») (k : Fin («stacks» + 1)) :=
  stackPrefix (after r k) ++ [.sep]

def suffix {«stacks» : Nat} (r : Registers «stacks») (k : Fin («stacks» + 1)) :=
  (r k).map Symbol.bit ++ tail r k

def encodeRegisters {«stacks» : Nat} (r : Registers «stacks») :=
  stackPrefix (registersList r) ++ [.sep]

def homeTape {«stacks» : Nat} (r : Registers «stacks») : Tape :=
  ⟨[.blank], encodeRegisters r⟩

@[simp] theorem registersList_length {«stacks» : Nat} (r : Registers «stacks») :
    (registersList r).length = «stacks» + 1 := by simp [registersList]

@[simp] theorem before_length {«stacks» : Nat} (r : Registers «stacks»)
    (k : Fin («stacks» + 1)) : (before r k).length = k.val := by
  simp [before, Nat.min_eq_left (Nat.le_of_lt k.isLt)]

theorem registersList_split {«stacks» : Nat} (r : Registers «stacks»)
    (k : Fin («stacks» + 1)) :
    registersList r = before r k ++ r k :: after r k := by
  have hk : k.val < (registersList r).length := by simp
  have he : (registersList r)[k.val]'hk = r k := by
    exact List.getElem_ofFn hk
  change registersList r = (registersList r).take k.val ++ r k ::
    (registersList r).drop (k.val + 1)
  rw [← he, List.getElem_cons_drop]
  exact (List.take_append_drop _ _).symm

theorem registersList_set {«stacks» : Nat} (r : Registers «stacks»)
    (k : Fin («stacks» + 1)) (value : List Bool) :
    registersList (StackMachine.set r k value) = (registersList r).set k.val value := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [registersList, List.getElem_ofFn, List.getElem_set, StackMachine.set]
    split <;> rename_i h
    · have hv : i = k.val := congrArg Fin.val h
      simp [hv]
    · have hv : k.val ≠ i := by
        intro he
        apply h
        exact Fin.ext he.symm
      simp [hv]

@[simp] theorem before_set {«stacks» : Nat} (r : Registers «stacks»)
    (k : Fin («stacks» + 1)) (value : List Bool) :
    before (StackMachine.set r k value) k = before r k := by
  simp only [before, registersList_set, List.take_set]
  apply List.set_eq_of_length_le
  simp

@[simp] theorem after_set {«stacks» : Nat} (r : Registers «stacks»)
    (k : Fin («stacks» + 1)) (value : List Bool) :
    after (StackMachine.set r k value) k = after r k := by
  simp [after, registersList_set, List.drop_set]

theorem stackPrefix_append (xs ys : List (List Bool)) :
    stackPrefix (xs ++ ys) = stackPrefix xs ++ stackPrefix ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [stackPrefix, ih, List.append_assoc]

theorem encodeRegisters_split {«stacks» : Nat} (r : Registers «stacks»)
    (k : Fin («stacks» + 1)) :
    encodeRegisters r = stackPrefix (before r k) ++ .sep :: suffix r k := by
  unfold encodeRegisters
  rw [registersList_split r k, stackPrefix_append]
  simp [stackPrefix, suffix, tail, List.append_assoc]

theorem encodeRegisters_set {«stacks» : Nat} (r : Registers «stacks»)
    (k : Fin («stacks» + 1)) (value : List Bool) :
    encodeRegisters (StackMachine.set r k value) =
      stackPrefix (before r k) ++ .sep :: (value.map Symbol.bit ++ tail r k) := by
  rw [encodeRegisters_split _ k]
  simp [suffix, tail]

@[simp] theorem tail_ne_nil {«stacks» : Nat} (r : Registers «stacks»)
    (k : Fin («stacks» + 1)) : tail r k ≠ [] := by simp [tail]

@[simp] theorem suffix_ne_nil {«stacks» : Nat} (r : Registers «stacks»)
    (k : Fin («stacks» + 1)) : suffix r k ≠ [] := by simp [suffix]

theorem tail_nonblank {«stacks» : Nat} (r : Registers «stacks»)
    (k : Fin («stacks» + 1)) : ∀ a ∈ tail r k, a ≠ .blank := by
  intro a ha
  simp only [tail, List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | rfl
  · exact stackPrefix_nonblank _ a ha
  · decide

theorem suffix_nonblank {«stacks» : Nat} (r : Registers «stacks»)
    (k : Fin («stacks» + 1)) : ∀ a ∈ suffix r k, a ≠ .blank := by
  intro a ha
  simp only [suffix, List.mem_append, List.mem_map] at ha
  rcases ha with ⟨b, _, rfl⟩ | ha
  · simp
  · exact tail_nonblank r k a ha

theorem encodeRegisters_nonblank {«stacks» : Nat} (r : Registers «stacks») :
    ∀ a ∈ encodeRegisters r, a ≠ .blank := by
  intro a ha
  simp only [encodeRegisters, List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | rfl
  · exact stackPrefix_nonblank _ a ha
  · decide

@[simp] theorem encodeRegisters_ne_nil {«stacks» : Nat} (r : Registers «stacks») :
    encodeRegisters r ≠ [] := by simp [encodeRegisters]

@[simp] theorem homeTape_read {«stacks» : Nat} (r : Registers «stacks») :
    (homeTape r).read = .sep := by
  simp [homeTape, encodeRegisters, registersList, List.ofFn_succ, stackPrefix, Tape.read]

theorem stackPrefix_length_le (xs : List (List Bool)) (bound : Nat)
    (hb : ∀ x ∈ xs, x.length ≤ bound) :
    (stackPrefix xs).length ≤ xs.length * (bound + 1) := by
  induction xs with
  | nil => simp [stackPrefix]
  | cons x xs ih =>
    have hx := hb x (by simp)
    have hr := ih (fun y hy => hb y (by simp [hy]))
    simp only [stackPrefix, List.length_cons, List.length_append, List.length_map]
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem encodeRegisters_length_le {«stacks» : Nat} (r : Registers «stacks») (bound : Nat)
    (hb : ∀ k, (r k).length ≤ bound) :
    (encodeRegisters r).length ≤ («stacks» + 1) * (bound + 1) + 1 := by
  have h := stackPrefix_length_le (registersList r) bound (by
    intro x hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
    exact hb k)
  simpa [encodeRegisters] using Nat.add_le_add_right h 1

theorem bits_map_append_sep (bits : List Bool) (right : List Symbol) :
    Tape.bits (bits.map Symbol.bit ++ .sep :: right) = bits := by
  induction bits with
  | nil => rfl
  | cons b rest ih => simp [Tape.bits, ih]

theorem stackPrefix_append_sep_starts (xs : List (List Bool)) :
    ∃ rest, stackPrefix xs ++ [.sep] = .sep :: rest := by
  cases xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs => exact ⟨x.map Symbol.bit ++ (stackPrefix xs ++ [.sep]), by simp [stackPrefix]⟩

theorem tail_eq_cons {«stacks» : Nat} (r : Registers «stacks»)
    (k : Fin («stacks» + 1)) : ∃ rest, tail r k = .sep :: rest :=
  stackPrefix_append_sep_starts (after r k)

@[simp] theorem tail_head {«stacks» : Nat} (r : Registers «stacks»)
    (k : Fin («stacks» + 1)) : (tail r k).headD .blank = .sep := by
  obtain ⟨rest, hr⟩ := tail_eq_cons r k
  simp [hr]

@[simp] theorem output_move_right {«stacks» : Nat} (r : Registers «stacks») :
    ((homeTape r).move .right).output = r 0 := by
  have hs := stackPrefix_append_sep_starts (List.ofFn (fun i : Fin «stacks» => r i.succ))
  obtain ⟨rest, hr⟩ := hs
  simp only [homeTape, encodeRegisters, registersList, List.ofFn_succ, stackPrefix,
    List.cons_append, List.append_assoc, Tape.move, Tape.output]
  rw [hr, bits_map_append_sep]


theorem stackPrefix_empty_ofFn (n : Nat) :
    stackPrefix (List.ofFn (fun _ : Fin n => ([] : List Bool))) =
      List.replicate n .sep := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.ofFn_succ, stackPrefix, ih, List.replicate_succ]

theorem encodeRegisters_initial («stacks» : Nat) (input : List Bool) :
    encodeRegisters (fun j : Fin («stacks» + 1) => if j = 0 then input else []) =
      .sep :: (input.map Symbol.bit ++ List.replicate («stacks» + 1) .sep) := by
  simp only [encodeRegisters, registersList, List.ofFn_succ, ↓reduceIte,
    Fin.succ_ne_zero, stackPrefix, List.cons_append, List.append_assoc]
  rw [stackPrefix_empty_ofFn, ← List.replicate_succ']

theorem homeTape_initial (M : StackMachine.Machine) (input : List Bool) :
    homeTape (StackMachine.initial M input).registers =
      ⟨[.blank], .sep :: (input.map Symbol.bit ++ List.replicate (M.stacks + 1) .sep)⟩ := by
  simp only [homeTape, StackMachine.initial, encodeRegisters_initial]

end Complexity.StackEncoding
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackSimulation.lean` (module `CobhamLean.Vendor.Complexity.StackSimulation`). 29 standalone occurrence(s) of ['stacks', 'variables'] written with guillemets. Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackSimulation.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Finite control for stack-to-tape compilation

This module develops the explicit finite controller and its timed simulation.
Every target instruction is one of the original single-tape machine's local
instructions; finite label encodings affect control only.
-/

@[expose] public section

namespace Complexity.StackProgram

def Encoding.prod {A B : Type} (a : Encoding A) (b : Encoding B) : Encoding (A × B) where
  states := (a.states + 1) * (b.states + 1)
  encode q := ⟨(a.encode q.1).val * (b.states + 1) + (b.encode q.2).val, by
    have ha := (a.encode q.1).isLt
    have hb := (b.encode q.2).isLt
    have hm := Nat.mul_le_mul_right (b.states + 1) (Nat.succ_le_of_lt ha)
    have hlt : (a.encode q.1).val * (b.states + 1) + (b.encode q.2).val <
        ((a.encode q.1).val + 1) * (b.states + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hlt) hm)⟩
  decode q :=
    (a.decode ⟨q.val / (b.states + 1) % (a.states + 1), Nat.mod_lt _ (by omega)⟩,
     b.decode ⟨q.val % (b.states + 1), Nat.mod_lt _ (by omega)⟩)
  decode_encode := by
    intro ⟨x, y⟩
    have ha := (a.encode x).isLt
    have hb := (b.encode y).isLt
    have hd : ((a.encode x).val * (b.states + 1) + (b.encode y).val) /
        (b.states + 1) = (a.encode x).val := by
      rw [Nat.mul_comm (a.encode x).val (b.states + 1), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt hb, Nat.add_zero]
    have hm : ((a.encode x).val * (b.states + 1) + (b.encode y).val) %
        (b.states + 1) = (b.encode y).val := Nat.mul_add_mod_of_lt hb
    simp only [hd, hm, Nat.mod_eq_of_lt ha, a.decode_encode, b.decode_encode]

end Complexity.StackProgram

namespace Complexity.StackSimulation

open Complexity.StackProgram (Encoding)

inductive Op (Label : Type) where
  | halt (decision : Bool)
  | step (write : Symbol) (move : Move) (next : Label)

structure Program (Label : Type) where
  start : Label
  code : Label → Symbol → Op Label

def run {L : Type} (p : Program L) : Nat → L → Tape → Option (Bool × Tape)
  | 0, _, _ => none
  | fuel + 1, q, t => match p.code q t.read with
    | .halt b => some (b, t)
    | .step a d q' => run p fuel q' ((t.write a).move d)

def compileOp {L : Type} (e : Encoding L) : Op L → Instruction (e.states + 1)
  | .halt b => .halt b
  | .step a d q => .step a d (e.encode q)

def compile {L : Type} (p : Program L) (e : Encoding L) : Machine where
  states := e.states
  start := e.encode p.start
  code q a := compileOp e (p.code (e.decode q) a)

theorem compile_code {L : Type} (p : Program L) (e : Encoding L)
    (q : L) (a : Symbol) :
    (compile p e).code (e.encode q) a = compileOp e (p.code q a) := by
  simp [compile, e.decode_encode]

theorem compile_run {L : Type} (p : Program L) (e : Encoding L)
    (fuel : Nat) (q : L) (t : Tape) :
    Complexity.run (compile p e) fuel ⟨e.encode q, t⟩ = run p fuel q t := by
  induction fuel generalizing q t with
  | zero => rfl
  | succ fuel ih =>
    simp only [Complexity.run, compile, e.decode_encode]
    cases hc : p.code q t.read with
    | halt b => simp [compileOp, run, hc]
    | step a d q' =>
      simp only [run, hc]
      exact ih q' ((t.write a).move d)

open Complexity.StackCompiler

inductive Control (M : StackMachine.Machine) where
  | main (source : Fin (M.states + 1))
  | seek (source : Fin (M.states + 1)) (counter : Fin (M.stacks + 2))
  | inspect (source : Fin (M.states + 1))
  | push (next : Fin (M.states + 1)) (value : Bool) (phase : Fin (M.stacks + 9))
  | delete (next : Fin (M.states + 1)) (phase : Fin 13)
  | rewind (next : Fin (M.states + 1)) (phase : Fin 2)
  | finish (decision : Bool)

abbrev ControlSum (M : StackMachine.Machine) :=
  Sum (Fin (M.states + 1))
    (Sum (Fin (M.states + 1) × Fin (M.stacks + 2))
      (Sum (Fin (M.states + 1))
        (Sum (Fin (M.states + 1) × (Bool × Fin (M.stacks + 9)))
          (Sum (Fin (M.states + 1) × Fin 13)
            (Sum (Fin (M.states + 1) × Fin 2) Bool)))))

def Control.toSum {M : StackMachine.Machine} : Control M → ControlSum M
  | .main q => .inl q
  | .seek q c => .inr (.inl (q, c))
  | .inspect q => .inr (.inr (.inl q))
  | .push q b p => .inr (.inr (.inr (.inl (q, b, p))))
  | .delete q p => .inr (.inr (.inr (.inr (.inl (q, p)))))
  | .rewind q p => .inr (.inr (.inr (.inr (.inr (.inl (q, p))))))
  | .finish b => .inr (.inr (.inr (.inr (.inr (.inr b)))))

def Control.ofSum {M : StackMachine.Machine} : ControlSum M → Control M
  | .inl q => .main q
  | .inr (.inl (q, c)) => .seek q c
  | .inr (.inr (.inl q)) => .inspect q
  | .inr (.inr (.inr (.inl (q, b, p)))) => .push q b p
  | .inr (.inr (.inr (.inr (.inl (q, p))))) => .delete q p
  | .inr (.inr (.inr (.inr (.inr (.inl (q, p)))))) => .rewind q p
  | .inr (.inr (.inr (.inr (.inr (.inr b))))) => .finish b

@[simp] theorem Control.ofSum_toSum {M : StackMachine.Machine} (q : Control M) :
    Control.ofSum q.toSum = q := by
  cases q <;> rfl

def controlSumEncoding (M : StackMachine.Machine) : Encoding (ControlSum M) :=
  let q := Encoding.fin M.states
  Encoding.sum q (Encoding.sum (Encoding.prod q (Encoding.fin (M.stacks + 1)))
    (Encoding.sum q (Encoding.sum (Encoding.prod q (Encoding.prod Encoding.bool
      (Encoding.fin (M.stacks + 8)))) (Encoding.sum (Encoding.prod q (Encoding.fin 12))
        (Encoding.sum (Encoding.prod q (Encoding.fin 1)) Encoding.bool)))))

def controlEncoding (M : StackMachine.Machine) : Encoding (Control M) where
  states := (controlSumEncoding M).states
  encode q := (controlSumEncoding M).encode q.toSum
  decode q := Control.ofSum ((controlSumEncoding M).decode q)
  decode_encode q := by simp [(controlSumEncoding M).decode_encode]

def liftMacro {n : Nat} {L : Type} (rename : Fin n → L)
    (onHalt : Bool → Op L) : Instruction n → Op L
  | .halt b => onHalt b
  | .step a d q => .step a d (rename q)

def readBranch {L : Type} (a : Symbol) (empty zero one : L) : L :=
  match a with
  | .bit false => zero
  | .bit true => one
  | _ => empty

def pushStart (M : StackMachine.Machine) (k : Fin (M.stacks + 1)) (b : Bool) :
    Fin (M.stacks + 9) :=
  sequenceLeft (seekMachine M.stacks) (insertRewindMachine (.bit b))
    ⟨k.val + 1, by change k.val + 1 < M.stacks + 1 + 1; have := k.isLt; omega⟩

/-- The finite controller for already encoded registers. Initial serialization
is a separate prefix computation. No whole-stack operation occurs in this code. -/
def controller (M : StackMachine.Machine) : Program (Control M) where
  start := .main M.start
  code label a :=
    match label with
    | .main q => match M.code q with
      | .halt b => .step a .right (.finish b)
      | .goto next => .step a .stay (.main next)
      | .push k b next => .step a .stay (.push next b (pushStart M k b))
      | .pop k _ _ _ | .peek k _ _ _ =>
        .step a .stay (.seek q ⟨k.val + 1, by have := k.isLt; omega⟩)
    | .seek q counter =>
      liftMacro (Control.seek q)
        (fun b => if b then .step a .stay (.inspect q) else .halt false)
        ((seekMachine M.stacks).code counter a)
    | .inspect q => match M.code q with
      | .pop _ e z o =>
        match a with
        | .blank => .halt false
        | .sep => .step a .stay (.rewind e 0)
        | .bit b => .step a .stay (.delete (if b then o else z) deleteRewindMachine.start)
      | .peek _ e z o =>
        if a = .blank then .halt false
        else .step a .stay (.rewind (readBranch a e z o) 0)
      | _ => .halt false
    | .push next b phase =>
      liftMacro (Control.push next b)
        (fun ok => if ok then .step a .stay (.main next) else .halt false)
        ((pushMachine M.stacks b).code phase a)
    | .delete next phase =>
      liftMacro (Control.delete next)
        (fun ok => if ok then .step a .stay (.main next) else .halt false)
        (deleteRewindMachine.code phase a)
    | .rewind next phase =>
      liftMacro (Control.rewind next)
        (fun ok => if ok then .step a .stay (.main next) else .halt false)
        (rewindMachine.code phase a)
    | .finish b => .halt b

/-- A concrete machine containing the complete finite dispatch table. -/
def compiledController (M : StackMachine.Machine) : Machine :=
  compile (controller M) (controlEncoding M)

theorem compile_liftMacro {L : Type} (e : Encoding L) {n : Nat}
    (rename : Fin n → L) (next : L) (a : Symbol) (i : Instruction n) :
    compileOp e (liftMacro rename (fun b => if b then .step a .stay next else .halt false) i) =
      continueInstruction (fun q => e.encode (rename q)) (e.encode next) a i := by
  cases i with
  | halt b => cases b <;> rfl
  | step _ _ _ => rfl

theorem push_code (M : StackMachine.Machine) (next : Fin (M.states + 1))
    (b : Bool) (phase : Fin (M.stacks + 9)) (a : Symbol) :
    (compiledController M).code ((controlEncoding M).encode (.push next b phase)) a =
      continueInstruction (fun q => (controlEncoding M).encode (.push next b q))
        ((controlEncoding M).encode (.main next)) a ((pushMachine M.stacks b).code phase a) := by
  exact (compile_code (controller M) (controlEncoding M) (.push next b phase) a).trans
    (compile_liftMacro (controlEncoding M) (Control.push next b) (.main next) a _)

theorem delete_code (M : StackMachine.Machine) (next : Fin (M.states + 1))
    (phase : Fin 13) (a : Symbol) :
    (compiledController M).code ((controlEncoding M).encode (.delete next phase)) a =
      continueInstruction (fun q => (controlEncoding M).encode (.delete next q))
        ((controlEncoding M).encode (.main next)) a (deleteRewindMachine.code phase a) := by
  exact (compile_code (controller M) (controlEncoding M) (.delete next phase) a).trans
    (compile_liftMacro (controlEncoding M) (Control.delete next) (.main next) a _)

theorem rewind_code (M : StackMachine.Machine) (next : Fin (M.states + 1))
    (phase : Fin 2) (a : Symbol) :
    (compiledController M).code ((controlEncoding M).encode (.rewind next phase)) a =
      continueInstruction (fun q => (controlEncoding M).encode (.rewind next q))
        ((controlEncoding M).encode (.main next)) a (rewindMachine.code phase a) := by
  exact (compile_code (controller M) (controlEncoding M) (.rewind next phase) a).trans
    (compile_liftMacro (controlEncoding M) (Control.rewind next) (.main next) a _)

theorem seek_code (M : StackMachine.Machine) (source : Fin (M.states + 1))
    (phase : Fin (M.stacks + 2)) (a : Symbol) :
    (compiledController M).code ((controlEncoding M).encode (.seek source phase)) a =
      continueInstruction (fun q => (controlEncoding M).encode (.seek source q))
        ((controlEncoding M).encode (.inspect source)) a ((seekMachine M.stacks).code phase a) := by
  exact (compile_code (controller M) (controlEncoding M) (.seek source phase) a).trans
    (compile_liftMacro (controlEncoding M) (Control.seek source) (.inspect source) a _)

/-- A bounded halting assertion retaining a predicate on the actual returned
decision and tape. The bound always counts the concrete machine's instructions. -/
def HaltsWithin (N : Machine) (budget : Nat) (q : Fin (N.states + 1))
    (t : Tape) (post : Bool × Tape → Prop) : Prop :=
  ∃ time result, time ≤ budget ∧ Complexity.run N time ⟨q, t⟩ = some result ∧ post result

theorem HaltsWithin.mono {N : Machine} {budget budget' : Nat}
    {q : Fin (N.states + 1)} {t : Tape} {post : Bool × Tape → Prop}
    (h : HaltsWithin N budget q t post) (hb : budget ≤ budget') :
    HaltsWithin N budget' q t post := by
  obtain ⟨time, result, ht, hr, hp⟩ := h
  exact ⟨time, result, Nat.le_trans ht hb, hr, hp⟩

theorem HaltsWithin.post {N : Machine} {budget : Nat}
    {q : Fin (N.states + 1)} {t : Tape} {post post' : Bool × Tape → Prop}
    (h : HaltsWithin N budget q t post) (hp : ∀ result, post result → post' result) :
    HaltsWithin N budget q t post' := by
  obtain ⟨time, result, ht, hr, hp'⟩ := h
  exact ⟨time, result, ht, hr, hp result hp'⟩

theorem HaltsWithin.step {N : Machine} {budget : Nat}
    {q q' : Fin (N.states + 1)} {t : Tape} {a : Symbol} {d : Move}
    {post : Bool × Tape → Prop}
    (hc : N.code q t.read = .step a d q')
    (h : HaltsWithin N budget q' ((t.write a).move d) post) :
    HaltsWithin N (budget + 1) q t post := by
  obtain ⟨time, result, ht, hr, hp⟩ := h
  refine ⟨time + 1, result, by omega, ?_, hp⟩
  simpa only [Complexity.run, hc] using hr

theorem right_nonempty_of_read_ne_blank (t : Tape) (h : t.read ≠ .blank) :
    t.right ≠ [] := by
  intro he
  apply h
  simp [Tape.read, he]

/-- Execute a verified macro on any equivalent tape representation, then use
its actual returned tape in the continuation. The budget adds; equivalence does
not conceal any tape rewrite or zero-cost machine operation. -/
theorem macro_continue_equivalent (P N : Machine)
    (rename : Fin (P.states + 1) → Fin (N.states + 1))
    (next : Fin (N.states + 1))
    (hcode : ∀ q a, N.code (rename q) a = continueInstruction rename next a (P.code q a))
    (fuel budget : Nat) (q : Fin (P.states + 1)) (input output actual : Tape)
    (hrun : Complexity.run P fuel ⟨q, input⟩ = some (true, output))
    (hi : input.Equivalent actual) (ho : output.read ≠ .blank)
    (post : Bool × Tape → Prop)
    (hnext : ∀ t, output.Equivalent t → HaltsWithin N budget next t post) :
    HaltsWithin N (fuel + budget) (rename q) actual post := by
  obtain ⟨actualOutput, hr, he⟩ :=
    run_some_of_equivalent P fuel q input actual hi true output hrun
  obtain ⟨nextTime, result, ht, hn, hp⟩ := hnext actualOutput he
  have hne : actualOutput.right ≠ [] := by
    apply right_nonempty_of_read_ne_blank
    rw [← he.read]
    exact ho
  exact ⟨fuel + nextTime, result, by omega,
    run_continue P N rename next hcode fuel ⟨q, actual⟩ actualOutput hr hne nextTime result hn, hp⟩

def regionTape (before : List (List Bool)) (right : List Symbol) : Tape :=
  ⟨[.blank], stackPrefix before ++ .sep :: right⟩

@[simp] theorem regionTape_read (before : List (List Bool)) (right : List Symbol) :
    (regionTape before right).read = .sep := by
  cases before <;> rfl

theorem main_code_push (M : StackMachine.Machine) (q next : Fin (M.states + 1))
    (k : Fin (M.stacks + 1)) (b : Bool) (hc : M.code q = .push k b next) (a : Symbol) :
    (compiledController M).code ((controlEncoding M).encode (.main q)) a =
      .step a .stay ((controlEncoding M).encode (.push next b (pushStart M k b))) := by
  have hop : (controller M).code (.main q) a =
      .step a .stay (.push next b (pushStart M k b)) := by
    change (match M.code q with
      | .halt b => _
      | .goto next => _
      | .push k b next => _
      | .pop k _ _ _ | .peek k _ _ _ => _) = _
    rw [hc]
  exact (compile_code (controller M) (controlEncoding M) (.main q) a).trans
    (congrArg (compileOp (controlEncoding M)) hop)

/-- The source push instruction is implemented by actual target instructions,
including entry into the macro and its return to the main dispatcher. -/
theorem controller_push (M : StackMachine.Machine) (q next : Fin (M.states + 1))
    (k : Fin (M.stacks + 1)) (b : Bool) (hc : M.code q = .push k b next)
    (before : List (List Bool)) (hk : before.length = k.val) (right : List Symbol)
    (hr : ∀ a ∈ right, a ≠ .blank) (hne : right ≠ [])
    (actual : Tape) (hi : (regionTape before right).Equivalent actual)
    (budget : Nat) (post : Bool × Tape → Prop)
    (hnext : ∀ t, (regionTape before (.bit b :: right)).Equivalent t →
      HaltsWithin (compiledController M) budget ((controlEncoding M).encode (.main next)) t post) :
    HaltsWithin (compiledController M)
      ((2 * ((stackPrefix before).length + 1 + right.length) + 6 + budget) + 1)
      ((controlEncoding M).encode (.main q)) actual post := by
  have hcap : before.length ≤ M.stacks := by have := k.isLt; omega
  have hpush := push_register_run_general M.stacks before hcap b right hr hne
  have hrun : Complexity.run (pushMachine M.stacks b)
      (2 * ((stackPrefix before).length + 1 + right.length) + 6)
      ⟨pushStart M k b, regionTape before right⟩ =
      some (true, regionTape before (.bit b :: right)) := by
    simpa only [pushStart, hk, regionTape] using hpush
  have hmacro := macro_continue_equivalent (pushMachine M.stacks b) (compiledController M)
    (fun phase => (controlEncoding M).encode (.push next b phase))
    ((controlEncoding M).encode (.main next)) (push_code M next b)
    (2 * ((stackPrefix before).length + 1 + right.length) + 6) budget
    (pushStart M k b) (regionTape before right) (regionTape before (.bit b :: right)) actual
    hrun hi (by simp) post hnext
  have hneActual : actual.right ≠ [] := by
    apply right_nonempty_of_read_ne_blank
    rw [← hi.read]
    simp
  have hw : (actual.write actual.read).move .stay = actual := by
    simpa [Tape.move] using write_read_of_nonempty actual hneActual
  apply HaltsWithin.step (main_code_push M q next k b hc actual.read)
  rw [hw]
  exact hmacro

theorem main_code (M : StackMachine.Machine) (q : Fin (M.states + 1)) (a : Symbol) :
    (compiledController M).code ((controlEncoding M).encode (.main q)) a =
      compileOp (controlEncoding M)
        (match M.code q with
        | .halt b => .step a .right (.finish b)
        | .goto next => .step a .stay (.main next)
        | .push k b next => .step a .stay (.push next b (pushStart M k b))
        | .pop k _ _ _ | .peek k _ _ _ =>
          .step a .stay (.seek q ⟨k.val + 1, by have := k.isLt; omega⟩)) :=
  compile_code (controller M) (controlEncoding M) (.main q) a

theorem finish_code (M : StackMachine.Machine) (b : Bool) (a : Symbol) :
    (compiledController M).code ((controlEncoding M).encode (.finish b)) a = .halt b :=
  compile_code (controller M) (controlEncoding M) (.finish b) a

theorem controller_goto (M : StackMachine.Machine) (q next : Fin (M.states + 1))
    (hc : M.code q = .goto next) (t : Tape) (ht : t.read ≠ .blank)
    (budget : Nat) (post : Bool × Tape → Prop)
    (hn : HaltsWithin (compiledController M) budget
      ((controlEncoding M).encode (.main next)) t post) :
    HaltsWithin (compiledController M) (budget + 1)
      ((controlEncoding M).encode (.main q)) t post := by
  have hcode := main_code M q t.read
  rw [hc] at hcode
  apply HaltsWithin.step hcode
  have hw := write_read_of_nonempty t (right_nonempty_of_read_ne_blank t ht)
  simpa only [Tape.move, hw] using hn

theorem controller_halt (M : StackMachine.Machine) (q : Fin (M.states + 1))
    (b : Bool) (hc : M.code q = .halt b) (canonical actual : Tape)
    (hi : canonical.Equivalent actual) (ht : canonical.read ≠ .blank) :
    HaltsWithin (compiledController M) 2 ((controlEncoding M).encode (.main q)) actual
      (fun result => result.1 = b ∧ (canonical.move .right).Equivalent result.2) := by
  have hcode := main_code M q actual.read
  rw [hc] at hcode
  have hw : actual.write actual.read = actual := by
    apply write_read_of_nonempty
    apply right_nonempty_of_read_ne_blank
    rw [← hi.read]
    exact ht
  apply HaltsWithin.step hcode
  rw [hw]
  refine ⟨1, (b, actual.move .right), by omega, ?_, rfl, hi.move .right⟩
  simp only [Complexity.run, finish_code]

def seekedTape (before : List (List Bool)) (right : List Symbol) : Tape :=
  ⟨.sep :: ((stackPrefix before).reverse ++ [.blank]), right⟩

theorem controller_rewind (M : StackMachine.Machine) (next : Fin (M.states + 1))
    (before : List (List Bool)) (head : Symbol) (right : List Symbol)
    (hh : head ≠ .blank) (actual : Tape)
    (hi : (seekedTape before (head :: right)).Equivalent actual)
    (budget : Nat) (post : Bool × Tape → Prop)
    (hnext : ∀ t, (regionTape before (head :: right)).Equivalent t →
      HaltsWithin (compiledController M) budget ((controlEncoding M).encode (.main next)) t post) :
    HaltsWithin (compiledController M) ((stackPrefix before).length + 4 + budget)
      ((controlEncoding M).encode (.rewind next 0)) actual post := by
  exact macro_continue_equivalent rewindMachine (compiledController M)
    (fun phase => (controlEncoding M).encode (.rewind next phase))
    ((controlEncoding M).encode (.main next)) (rewind_code M next)
    ((stackPrefix before).length + 4) budget 0
    (seekedTape before (head :: right)) (regionTape before (head :: right)) actual
    (rewind_register_run before head right hh) hi (by simp) post hnext

theorem inspect_code_peek (M : StackMachine.Machine) (q e z o : Fin (M.states + 1))
    (k : Fin (M.stacks + 1)) (hc : M.code q = .peek k e z o)
    (a : Symbol) (ha : a ≠ .blank) :
    (compiledController M).code ((controlEncoding M).encode (.inspect q)) a =
      .step a .stay ((controlEncoding M).encode (.rewind (readBranch a e z o) 0)) := by
  have hop : (controller M).code (.inspect q) a =
      .step a .stay (.rewind (readBranch a e z o) 0) := by
    change (match M.code q with
      | .pop _ _ _ _ => _
      | .peek _ _ _ _ => _
      | _ => _) = _
    simp only [hc, ha, ↓reduceIte]
  exact (compile_code (controller M) (controlEncoding M) (.inspect q) a).trans
    (congrArg (compileOp (controlEncoding M)) hop)

theorem controller_inspect_peek (M : StackMachine.Machine)
    (q e z o : Fin (M.states + 1)) (k : Fin (M.stacks + 1))
    (hc : M.code q = .peek k e z o) (before : List (List Bool))
    (head : Symbol) (right : List Symbol) (hh : head ≠ .blank)
    (actual : Tape) (hi : (seekedTape before (head :: right)).Equivalent actual)
    (budget : Nat) (post : Bool × Tape → Prop)
    (hnext : ∀ t, (regionTape before (head :: right)).Equivalent t →
      HaltsWithin (compiledController M) budget
        ((controlEncoding M).encode (.main (readBranch head e z o))) t post) :
    HaltsWithin (compiledController M) (((stackPrefix before).length + 4 + budget) + 1)
      ((controlEncoding M).encode (.inspect q)) actual post := by
  have hread : actual.read = head := hi.read.symm
  have hcode := inspect_code_peek M q e z o k hc actual.read (by simpa [hread] using hh)
  rw [hread] at hcode
  have hw : (actual.write head).move .stay = actual := by
    rw [← hread]
    simpa [Tape.move] using write_read_of_nonempty actual
      (right_nonempty_of_read_ne_blank actual (by simpa [hread] using hh))
  apply HaltsWithin.step (by simpa only [hread] using hcode)
  rw [hw]
  exact controller_rewind M (readBranch head e z o) before head right hh actual hi budget post hnext

theorem controller_seek (M : StackMachine.Machine) (q e z o : Fin (M.states + 1))
    (k : Fin (M.stacks + 1))
    (hc : M.code q = .pop k e z o ∨ M.code q = .peek k e z o)
    (before : List (List Bool)) (hk : before.length = k.val)
    (head : Symbol) (right : List Symbol) (hh : head ≠ .blank)
    (actual : Tape) (hi : (regionTape before (head :: right)).Equivalent actual)
    (budget : Nat) (post : Bool × Tape → Prop)
    (hnext : ∀ t, (seekedTape before (head :: right)).Equivalent t →
      HaltsWithin (compiledController M) budget ((controlEncoding M).encode (.inspect q)) t post) :
    HaltsWithin (compiledController M) (((stackPrefix before).length + 2 + budget) + 1)
      ((controlEncoding M).encode (.main q)) actual post := by
  have hb : before.length + 1 < M.stacks + 1 + 1 := by have := k.isLt; omega
  have hs := seek_run M.stacks before hb [.blank] (head :: right)
  have hs' : Complexity.run (seekMachine M.stacks) ((stackPrefix before).length + 2)
      ⟨⟨k.val + 1, by change k.val + 1 < M.stacks + 1 + 1; have := k.isLt; omega⟩,
        regionTape before (head :: right)⟩ =
      some (true, seekedTape before (head :: right)) := by
    simpa only [regionTape, seekedTape, hk] using hs
  have hmacro := macro_continue_equivalent (seekMachine M.stacks) (compiledController M)
    (fun phase => (controlEncoding M).encode (.seek q phase))
    ((controlEncoding M).encode (.inspect q)) (seek_code M q)
    ((stackPrefix before).length + 2) budget
    ⟨k.val + 1, by change k.val + 1 < M.stacks + 1 + 1; have := k.isLt; omega⟩
    (regionTape before (head :: right)) (seekedTape before (head :: right)) actual
    hs' hi hh post hnext
  have hcode : (compiledController M).code ((controlEncoding M).encode (.main q)) actual.read =
      .step actual.read .stay ((controlEncoding M).encode (.seek q
        ⟨k.val + 1, by have := k.isLt; omega⟩)) := by
    have h := main_code M q actual.read
    rcases hc with hc | hc <;> rw [hc] at h <;> exact h
  have hw : (actual.write actual.read).move .stay = actual := by
    simpa [Tape.move] using write_read_of_nonempty actual
      (right_nonempty_of_read_ne_blank actual (by rw [← hi.read]; simp))
  apply HaltsWithin.step hcode
  rw [hw]
  exact hmacro

theorem inspect_code_pop (M : StackMachine.Machine) (q e z o : Fin (M.states + 1))
    (k : Fin (M.stacks + 1)) (hc : M.code q = .pop k e z o) (a : Symbol) :
    (compiledController M).code ((controlEncoding M).encode (.inspect q)) a =
      compileOp (controlEncoding M) (match a with
        | .blank => .halt false
        | .sep => .step a .stay (.rewind e 0)
        | .bit b => .step a .stay (.delete (if b then o else z) deleteRewindMachine.start)) := by
  have hop : (controller M).code (.inspect q) a =
      (match a with
        | .blank => .halt false
        | .sep => .step a .stay (.rewind e 0)
        | .bit b => .step a .stay (.delete (if b then o else z) deleteRewindMachine.start)) := by
    change (match M.code q with
      | .pop _ _ _ _ => _
      | .peek _ _ _ _ => _
      | _ => _) = _
    rw [hc]
  exact (compile_code (controller M) (controlEncoding M) (.inspect q) a).trans
    (congrArg (compileOp (controlEncoding M)) hop)

theorem controller_inspect_pop_empty (M : StackMachine.Machine)
    (q e z o : Fin (M.states + 1)) (k : Fin (M.stacks + 1))
    (hc : M.code q = .pop k e z o) (before : List (List Bool)) (right : List Symbol)
    (actual : Tape) (hi : (seekedTape before (.sep :: right)).Equivalent actual)
    (budget : Nat) (post : Bool × Tape → Prop)
    (hnext : ∀ t, (regionTape before (.sep :: right)).Equivalent t →
      HaltsWithin (compiledController M) budget ((controlEncoding M).encode (.main e)) t post) :
    HaltsWithin (compiledController M) (((stackPrefix before).length + 4 + budget) + 1)
      ((controlEncoding M).encode (.inspect q)) actual post := by
  have hread : actual.read = .sep := hi.read.symm
  have hcode := inspect_code_pop M q e z o k hc actual.read
  rw [hread] at hcode
  have hw : (actual.write .sep).move .stay = actual := by
    rw [← hread]
    simpa [Tape.move] using write_read_of_nonempty actual
      (right_nonempty_of_read_ne_blank actual (by simp [hread]))
  have hcode' : (compiledController M).code ((controlEncoding M).encode (.inspect q)) actual.read =
      .step .sep .stay ((controlEncoding M).encode (.rewind e 0)) := by
    rw [hread]
    exact hcode
  apply HaltsWithin.step hcode'
  rw [hw]
  exact controller_rewind M e before .sep right (by simp) actual hi budget post hnext

theorem controller_inspect_pop_bit (M : StackMachine.Machine)
    (q e z o : Fin (M.states + 1)) (k : Fin (M.stacks + 1))
    (hc : M.code q = .pop k e z o) (before : List (List Bool))
    (bit : Bool) (right : List Symbol) (hr : ∀ a ∈ right, a ≠ .blank)
    (actual : Tape) (hi : (seekedTape before (.bit bit :: right)).Equivalent actual)
    (budget : Nat) (post : Bool × Tape → Prop)
    (hnext : ∀ t, (regionTape before right).Equivalent t →
      HaltsWithin (compiledController M) budget
        ((controlEncoding M).encode (.main (if bit then o else z))) t post) :
    HaltsWithin (compiledController M) (((stackPrefix before).length + 4 * right.length + 9 + budget) + 1)
      ((controlEncoding M).encode (.inspect q)) actual post := by
  have hpop := pop_register_run before bit right hr
  have hpop' : Complexity.run deleteRewindMachine
      ((stackPrefix before).length + 4 * right.length + 9)
      ⟨deleteRewindMachine.start, seekedTape before (.bit bit :: right)⟩ =
      some (true, regionTape before (right ++ [Symbol.blank, Symbol.blank])) := hpop
  have hpad : (regionTape before (right ++ [.blank, .blank])).Equivalent
      (regionTape before right) := by
    refine ⟨BlankEq.refl _, ?_⟩
    simpa [regionTape, List.append_assoc] using
      BlankEq.append_blanks (stackPrefix before ++ .sep :: right) 2
  have hmacro := macro_continue_equivalent deleteRewindMachine (compiledController M)
    (fun phase => (controlEncoding M).encode (.delete (if bit then o else z) phase))
    ((controlEncoding M).encode (.main (if bit then o else z))) (delete_code M _)
    ((stackPrefix before).length + 4 * right.length + 9) budget deleteRewindMachine.start
    (seekedTape before (.bit bit :: right)) (regionTape before (right ++ [Symbol.blank, Symbol.blank])) actual
    hpop' hi (by simp) post (fun t ht => hnext t (hpad.symm.trans ht))
  have hread : actual.read = .bit bit := hi.read.symm
  have hcode := inspect_code_pop M q e z o k hc actual.read
  rw [hread] at hcode
  have hw : (actual.write (.bit bit)).move .stay = actual := by
    rw [← hread]
    simpa [Tape.move] using write_read_of_nonempty actual
      (right_nonempty_of_read_ne_blank actual (by simp [hread]))
  have hcode' : (compiledController M).code ((controlEncoding M).encode (.inspect q)) actual.read =
      .step (.bit bit) .stay
        ((controlEncoding M).encode (.delete (if bit then o else z) deleteRewindMachine.start)) := by
    rw [hread]
    exact hcode
  apply HaltsWithin.step hcode'
  rw [hw]
  exact hmacro

theorem controller_peek (M : StackMachine.Machine) (q e z o : Fin (M.states + 1))
    (k : Fin (M.stacks + 1)) (hc : M.code q = .peek k e z o)
    (before : List (List Bool)) (hk : before.length = k.val)
    (head : Symbol) (right : List Symbol) (hh : head ≠ .blank)
    (actual : Tape) (hi : (regionTape before (head :: right)).Equivalent actual)
    (budget : Nat) (post : Bool × Tape → Prop)
    (hnext : ∀ t, (regionTape before (head :: right)).Equivalent t →
      HaltsWithin (compiledController M) budget
        ((controlEncoding M).encode (.main (readBranch head e z o))) t post) :
    HaltsWithin (compiledController M) (2 * (stackPrefix before).length + 8 + budget)
      ((controlEncoding M).encode (.main q)) actual post := by
  have h := controller_seek M q e z o k (Or.inr hc) before hk head right hh actual hi
    (((stackPrefix before).length + 4 + budget) + 1) post (fun t ht =>
      controller_inspect_peek M q e z o k hc before head right hh t ht budget post hnext)
  exact h.mono (by omega)

theorem controller_pop_empty (M : StackMachine.Machine) (q e z o : Fin (M.states + 1))
    (k : Fin (M.stacks + 1)) (hc : M.code q = .pop k e z o)
    (before : List (List Bool)) (hk : before.length = k.val) (right : List Symbol)
    (actual : Tape) (hi : (regionTape before (.sep :: right)).Equivalent actual)
    (budget : Nat) (post : Bool × Tape → Prop)
    (hnext : ∀ t, (regionTape before (.sep :: right)).Equivalent t →
      HaltsWithin (compiledController M) budget ((controlEncoding M).encode (.main e)) t post) :
    HaltsWithin (compiledController M) (2 * (stackPrefix before).length + 8 + budget)
      ((controlEncoding M).encode (.main q)) actual post := by
  have h := controller_seek M q e z o k (Or.inl hc) before hk .sep right (by simp) actual hi
    (((stackPrefix before).length + 4 + budget) + 1) post (fun t ht =>
      controller_inspect_pop_empty M q e z o k hc before right t ht budget post hnext)
  exact h.mono (by omega)

theorem controller_pop_bit (M : StackMachine.Machine) (q e z o : Fin (M.states + 1))
    (k : Fin (M.stacks + 1)) (hc : M.code q = .pop k e z o)
    (before : List (List Bool)) (hk : before.length = k.val)
    (bit : Bool) (right : List Symbol) (hr : ∀ a ∈ right, a ≠ .blank)
    (actual : Tape) (hi : (regionTape before (.bit bit :: right)).Equivalent actual)
    (budget : Nat) (post : Bool × Tape → Prop)
    (hnext : ∀ t, (regionTape before right).Equivalent t →
      HaltsWithin (compiledController M) budget
        ((controlEncoding M).encode (.main (if bit then o else z))) t post) :
    HaltsWithin (compiledController M)
      (2 * (stackPrefix before).length + 4 * right.length + 13 + budget)
      ((controlEncoding M).encode (.main q)) actual post := by
  have h := controller_seek M q e z o k (Or.inl hc) before hk (.bit bit) right (by simp) actual hi
    (((stackPrefix before).length + 4 * right.length + 9 + budget) + 1) post (fun t ht =>
      controller_inspect_pop_bit M q e z o k hc before bit right hr t ht budget post hnext)
  exact h.mono (by omega)

/-- Enough capacity for every remaining possible one-bit push. -/
def Room {«stacks» : Nat} (r : StackMachine.Registers «stacks») (fuel capacity : Nat) : Prop :=
  ∀ k, (r k).length + fuel ≤ capacity

theorem Room.bound {«stacks» fuel capacity : Nat} {r : StackMachine.Registers «stacks»}
    (h : Room r fuel capacity) : ∀ k, (r k).length ≤ capacity := by
  intro k
  have := h k
  omega

theorem Room.next {«stacks» fuel capacity : Nat} {r : StackMachine.Registers «stacks»}
    (h : Room r (fuel + 1) capacity) : Room r fuel capacity := by
  intro k
  have := h k
  omega

theorem Room.push {«stacks» fuel capacity : Nat} {r : StackMachine.Registers «stacks»}
    (h : Room r (fuel + 1) capacity) (j : Fin («stacks» + 1)) (b : Bool) :
    Room (StackMachine.set r j (b :: r j)) fuel capacity := by
  intro k
  by_cases hk : k = j
  · subst k
    simpa only [StackMachine.set_same, List.length_cons, Nat.add_assoc,
      Nat.add_comm 1 fuel] using h j
  · simpa only [StackMachine.set_other _ hk] using h.next k

theorem Room.pop {«stacks» fuel capacity : Nat} {r : StackMachine.Registers «stacks»}
    (h : Room r (fuel + 1) capacity) (j : Fin («stacks» + 1)) :
    Room (StackMachine.set r j (r j).tail) fuel capacity := by
  intro k
  by_cases hk : k = j
  · subst k
    simp only [StackMachine.set_same, List.length_tail]
    have := h j
    omega
  · simpa only [StackMachine.set_other _ hk] using h.next k

def instructionBudget (M : StackMachine.Machine) (capacity : Nat) : Nat :=
  4 * ((M.stacks + 1) * (capacity + 1) + 1) + 13

theorem homeTape_region {«stacks» : Nat} (r : StackMachine.Registers «stacks»)
    (k : Fin («stacks» + 1)) :
    StackEncoding.homeTape r = regionTape (StackEncoding.before r k) (StackEncoding.suffix r k) := by
  unfold StackEncoding.homeTape regionTape
  rw [StackEncoding.encodeRegisters_split r k]

theorem homeTape_set_region {«stacks» : Nat} (r : StackMachine.Registers «stacks»)
    (k : Fin («stacks» + 1)) (value : List Bool) :
    StackEncoding.homeTape (StackMachine.set r k value) =
      regionTape (StackEncoding.before r k) (value.map Symbol.bit ++ StackEncoding.tail r k) := by
  unfold StackEncoding.homeTape regionTape
  rw [StackEncoding.encodeRegisters_set]

theorem encodeRegisters_split_length {«stacks» : Nat} (r : StackMachine.Registers «stacks»)
    (k : Fin («stacks» + 1)) :
    (StackEncoding.encodeRegisters r).length =
      (stackPrefix (StackEncoding.before r k)).length + 1 + (StackEncoding.suffix r k).length := by
  rw [StackEncoding.encodeRegisters_split r k]
  simp only [List.length_append, List.length_cons]
  omega

theorem set_current {«stacks» : Nat} (r : StackMachine.Registers «stacks»)
    (k : Fin («stacks» + 1)) : StackMachine.set r k (r k) = r := by
  funext j
  by_cases hj : j = k <;> simp [StackMachine.set, hj]

def OutputMatches {«stacks» : Nat} (source : Bool × StackMachine.Registers «stacks»)
    (target : Bool × Tape) : Prop :=
  target.1 = source.1 ∧ target.2.output = StackMachine.output source.2

theorem readBranch_suffix {«stacks» : Nat} {L : Type} (r : StackMachine.Registers «stacks»)
    (k : Fin («stacks» + 1)) (e z o : L) :
    readBranch ((StackEncoding.suffix r k).headD .blank) e z o =
      StackMachine.branch (r k) e z o := by
  cases hx : r k with
  | nil =>
    simp only [StackEncoding.suffix, hx, List.map_nil, List.nil_append, StackMachine.branch]
    rw [StackEncoding.tail_head]
    rfl
  | cons b rest => cases b <;> simp [StackEncoding.suffix, hx, readBranch, StackMachine.branch]

/-- Full bounded simulation of the finite stack controller on encoded
registers. The capacity hypothesis supplies a uniform linear bound for every
tape macro throughout the source computation. -/
theorem controller_simulates (M : StackMachine.Machine) (fuel : Nat)
    (c : StackMachine.Config M) (result : Bool × StackMachine.Registers M.stacks)
    (hrun : StackMachine.run M fuel c = some result) (capacity : Nat)
    (hroom : Room c.registers fuel capacity) (actual : Tape)
    (hi : (StackEncoding.homeTape c.registers).Equivalent actual) :
    HaltsWithin (compiledController M) (fuel * instructionBudget M capacity)
      ((controlEncoding M).encode (.main c.state)) actual (OutputMatches result) := by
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
      have hh' := hh.post (fun out hout => show OutputMatches (b, c.registers) out from
        ⟨hout.1, hout.2.output.symm.trans (StackEncoding.output_move_right c.registers)⟩)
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
            ((controlEncoding M).encode (.main next)) t (OutputMatches result) := by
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
            ((controlEncoding M).encode (.main (readBranch head e z o))) t (OutputMatches result) := by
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
              ((controlEncoding M).encode (.main e)) t (OutputMatches result) := by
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
              ((controlEncoding M).encode (.main (if b then o else z))) t (OutputMatches result) := by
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

end Complexity.StackSimulation
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackWords.lean` (module `CobhamLean.Vendor.Complexity.StackWords`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackWords.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Verified word operations built from individual stack instructions

All programs in this file have explicit finite control.  Execution theorems
give the complete final register function, so untouched registers are preserved.
-/

@[expose] public section

namespace Complexity.StackWords

open Complexity.StackMachine (Registers branch)
open Complexity.StackProgram

@[simp] theorem set_overwrite {k : Nat} (r : Registers k) (j : Fin (k + 1))
    (xs ys : List Bool) : StackMachine.set (StackMachine.set r j xs) j ys = StackMachine.set r j ys := by
  funext a
  by_cases ha : a = j <;> simp [StackMachine.set, ha]

@[simp] theorem set_unchanged {k : Nat} (r : Registers k) (j : Fin (k + 1)) :
    StackMachine.set r j (r j) = r := by
  funext a
  by_cases ha : a = j
  · subst a; simp
  · simp [StackMachine.set, ha]

/-- Empty a register: one pop per bit, an empty pop, then halt. -/
def clear {k : Nat} (j : Fin (k + 1)) : Program k Bool where
  start := false
  code := fun q => if q then .halt true else .pop j true false false

theorem exec_clear_aux {k : Nat} (j : Fin (k + 1)) (xs : List Bool)
    (r : Registers k) (hr : r j = xs) :
    Exec (clear j) false r (xs.length + 2) (true, StackMachine.set r j []) := by
  induction xs generalizing r with
  | nil =>
    apply Exec.next (q' := true) (r' := StackMachine.set r j [])
    · simp [StackProgram.step, clear, hr, branch]
    · exact .halt rfl
  | cons b xs ih =>
    have ht := ih (StackMachine.set r j xs) (by simp)
    have hs : StackProgram.step (clear j) false r = .inr (false, StackMachine.set r j xs) := by
      cases b <;> simp [StackProgram.step, clear, hr, branch]
    have hh := Exec.next hs ht
    simpa [set_overwrite, Nat.add_assoc] using hh

theorem exec_clear {k : Nat} (j : Fin (k + 1)) (r : Registers k) :
    Exec (clear j) false r ((r j).length + 2) (true, StackMachine.set r j []) :=
  exec_clear_aux j (r j) r rfl

/-- Pop each source bit and push it to the destination. -/
def transfer {k : Nat} (src dst : Fin (k + 1)) : Program k (Fin 4) where
  start := 0
  code := fun q => if q = 0 then .pop src 1 2 3
    else if q = 1 then .halt true
    else if q = 2 then .push dst false 0
    else .push dst true 0

theorem transfer_registers {k : Nat} (src dst : Fin (k + 1)) (_hne : src ≠ dst)
    (r : Registers k) (b : Bool) (xs : List Bool) :
    StackMachine.set (StackMachine.set (StackMachine.set (StackMachine.set r src xs) dst (b :: r dst)) src []) dst
      (xs.reverse ++ (StackMachine.set (StackMachine.set r src xs) dst (b :: r dst)) dst) =
      StackMachine.set (StackMachine.set r src []) dst ((b :: xs).reverse ++ r dst) := by
  funext a
  by_cases hd : a = dst
  · subst a
    simp [List.reverse_cons, List.append_assoc]
  · by_cases hs : a = src
    · subst a; simp [hd]
    · simp [StackMachine.set, hd, hs]

theorem exec_transfer_aux {k : Nat} (src dst : Fin (k + 1)) (hne : src ≠ dst)
    (xs : List Bool) (r : Registers k) (hr : r src = xs) :
    Exec (transfer src dst) 0 r (2 * xs.length + 2)
      (true, StackMachine.set (StackMachine.set r src []) dst (xs.reverse ++ r dst)) := by
  induction xs generalizing r with
  | nil =>
    have heq : StackMachine.set (StackMachine.set r src []) dst (r dst) = StackMachine.set r src [] := by
      have hh : (StackMachine.set r src []) dst = r dst := by simp [Ne.symm hne]
      rw [← hh, set_unchanged]
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add,
      List.reverse_nil, List.nil_append, heq]
    apply Exec.next (q' := 1) (r' := StackMachine.set r src [])
    · simp [StackProgram.step, transfer, hr, branch]
    · exact .halt (by simp [StackProgram.step, transfer])
  | cons b xs ih =>
    let r' := StackMachine.set (StackMachine.set r src xs) dst (b :: r dst)
    have hr' : r' src = xs := by simp [r', hne]
    have ht := ih r' hr'
    have hpop : StackProgram.step (transfer src dst) 0 r =
        .inr ((if b then 3 else 2), StackMachine.set r src xs) := by
      cases b <;> simp [StackProgram.step, transfer, hr, branch]
    have hpush : StackProgram.step (transfer src dst) (if b then 3 else 2) (StackMachine.set r src xs) =
        .inr (0, r') := by
      cases b <;> simp [StackProgram.step, transfer, r', Ne.symm hne]
    have hh := Exec.next hpop (Exec.next hpush ht)
    have hout := transfer_registers src dst hne r b xs
    change StackMachine.set (StackMachine.set r' src []) dst (xs.reverse ++ r' dst) = _ at hout
    rw [hout] at hh
    simpa [Nat.mul_add, Nat.add_assoc] using hh

theorem exec_transfer {k : Nat} (src dst : Fin (k + 1)) (hne : src ≠ dst)
    (r : Registers k) :
    Exec (transfer src dst) 0 r (2 * (r src).length + 2)
      (true, StackMachine.set (StackMachine.set r src []) dst ((r src).reverse ++ r dst)) :=
  exec_transfer_aux src dst hne (r src) r rfl

theorem transfer_frame {k : Nat} (src dst a : Fin (k + 1))
    (hs : a ≠ src) (hd : a ≠ dst) (r : Registers k) :
    StackMachine.set (StackMachine.set r src []) dst ((r src).reverse ++ r dst) a = r a := by
  simp [hs, hd]

/-- A static mapping used only to choose the literal bit in each push instruction. -/
def mapBit (zero one b : Bool) : Bool := if b then one else zero

/-- Reverse-transfer to two destinations.  The second push has two fixed bit values. -/
def scatter {k : Nat} (src first second : Fin (k + 1)) (zero one : Bool) :
    Program k (Fin 6) where
  start := 0
  code := fun q => if q = 0 then .pop src 1 2 4
    else if q = 1 then .halt true
    else if q = 2 then .push first false 3
    else if q = 3 then .push second zero 0
    else if q = 4 then .push first true 5
    else .push second one 0

theorem scatter_registers {k : Nat} (src first second : Fin (k + 1))
    (_hsf : src ≠ first) (_hss : src ≠ second) (_hfs : first ≠ second)
    (zero one : Bool) (r : Registers k) (b : Bool) (xs : List Bool) :
    let r' := StackMachine.set (StackMachine.set (StackMachine.set r src xs) first (b :: r first)) second
      (mapBit zero one b :: r second)
    StackMachine.set (StackMachine.set (StackMachine.set r' src []) first (xs.reverse ++ r' first)) second
      (xs.reverse.map (mapBit zero one) ++ r' second) =
      StackMachine.set (StackMachine.set (StackMachine.set r src []) first ((b :: xs).reverse ++ r first)) second
        ((b :: xs).reverse.map (mapBit zero one) ++ r second) := by
  dsimp only
  funext a
  by_cases hsecond : a = second
  · subst a
    simp [List.reverse_cons, List.map_append, List.append_assoc]
  · by_cases hfirst : a = first
    · subst a
      simp [hsecond, List.reverse_cons, List.append_assoc]
    · by_cases hsrc : a = src
      · subst a
        simp [hsecond, hfirst]
      · simp [StackMachine.set, hsecond, hfirst, hsrc]

theorem exec_scatter_aux {k : Nat} (src first second : Fin (k + 1))
    (hsf : src ≠ first) (hss : src ≠ second) (hfs : first ≠ second)
    (zero one : Bool) (xs : List Bool) (r : Registers k) (hr : r src = xs) :
    Exec (scatter src first second zero one) 0 r (3 * xs.length + 2)
      (true, StackMachine.set (StackMachine.set (StackMachine.set r src []) first (xs.reverse ++ r first)) second
        (xs.reverse.map (mapBit zero one) ++ r second)) := by
  induction xs generalizing r with
  | nil =>
    have heq : StackMachine.set (StackMachine.set (StackMachine.set r src []) first (r first)) second (r second) = StackMachine.set r src [] := by
      funext a
      by_cases hs : a = src
      · subst a; simp [hsf, hss]
      · by_cases hf : a = first
        · subst a; simp [Ne.symm hsf, hfs]
        · by_cases ht : a = second
          · subst a; simp [Ne.symm hss]
          · simp [StackMachine.set, hs, hf, ht]
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.reverse_nil,
      List.map_nil, List.nil_append, heq]
    apply Exec.next (q' := 1) (r' := StackMachine.set r src [])
    · simp [StackProgram.step, scatter, hr, branch]
    · exact .halt (by simp [StackProgram.step, scatter])
  | cons b xs ih =>
    let r' := StackMachine.set (StackMachine.set (StackMachine.set r src xs) first (b :: r first)) second
      (mapBit zero one b :: r second)
    have hr' : r' src = xs := by simp [r', hsf, hss]
    have ht := ih r' hr'
    have hpop : StackProgram.step (scatter src first second zero one) 0 r =
        .inr ((if b then 4 else 2), StackMachine.set r src xs) := by
      cases b <;> simp [StackProgram.step, scatter, hr, branch]
    have hfirst : StackProgram.step (scatter src first second zero one) (if b then 4 else 2) (StackMachine.set r src xs) =
        .inr ((if b then 5 else 3), StackMachine.set (StackMachine.set r src xs) first (b :: r first)) := by
      cases b <;> simp [StackProgram.step, scatter, Ne.symm hsf]
    have hsecond : StackProgram.step (scatter src first second zero one) (if b then 5 else 3)
        (StackMachine.set (StackMachine.set r src xs) first (b :: r first)) = .inr (0, r') := by
      cases b <;> simp [StackProgram.step, scatter, r', mapBit, Ne.symm hss, Ne.symm hfs]
    have hh := Exec.next hpop (Exec.next hfirst (Exec.next hsecond ht))
    have hout := scatter_registers src first second hsf hss hfs zero one r b xs
    change StackMachine.set (StackMachine.set (StackMachine.set r' src []) first (xs.reverse ++ r' first)) second
      (xs.reverse.map (mapBit zero one) ++ r' second) = _ at hout
    rw [hout] at hh
    simpa [Nat.mul_add, Nat.add_assoc] using hh

theorem exec_scatter {k : Nat} (src first second : Fin (k + 1))
    (hsf : src ≠ first) (hss : src ≠ second) (hfs : first ≠ second)
    (zero one : Bool) (r : Registers k) :
    Exec (scatter src first second zero one) 0 r (3 * (r src).length + 2)
      (true, StackMachine.set (StackMachine.set (StackMachine.set r src []) first ((r src).reverse ++ r first)) second
        ((r src).reverse.map (mapBit zero one) ++ r second)) :=
  exec_scatter_aux src first second hsf hss hfs zero one (r src) r rfl

/-- Preserve the source while overwriting the destination with a fixed bitwise mapping. -/
def copyMap {k : Nat} (src dst scratch : Fin (k + 1)) (zero one : Bool) :
    Program k (Sum Bool (Sum (Fin 4) (Fin 6))) :=
  seq (clear dst) (seq (transfer src scratch) (scatter scratch src dst zero one))

def copyMapEncoding : Encoding (Sum Bool (Sum (Fin 4) (Fin 6))) :=
  Encoding.bool.sum ((Encoding.fin 3).sum (Encoding.fin 5))

/-- Scratch starts empty and is restored empty; every register except `dst` is preserved. -/
theorem exec_copyMap {k : Nat} (src dst scratch : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ scratch) (hdt : dst ≠ scratch)
    (zero one : Bool) (r : Registers k) (hempty : r scratch = []) :
    Exec (copyMap src dst scratch zero one) (.inl false) r
      ((r dst).length + 5 * (r src).length + 6)
      (true, StackMachine.set r dst ((r src).map (mapBit zero one))) := by
  let r₀ := StackMachine.set r dst []
  let r₁ := StackMachine.set (StackMachine.set r₀ src []) scratch ((r₀ src).reverse ++ r₀ scratch)
  let r₂ := StackMachine.set (StackMachine.set (StackMachine.set r₁ scratch []) src
    ((r₁ scratch).reverse ++ r₁ src)) dst
      ((r₁ scratch).reverse.map (mapBit zero one) ++ r₁ dst)
  have hclear : Exec (clear dst) false r ((r dst).length + 2) (true, r₀) := exec_clear dst r
  have htransfer : Exec (transfer src scratch) 0 r₀ (2 * (r₀ src).length + 2) (true, r₁) :=
    exec_transfer src scratch hst r₀
  have hscatter : Exec (scatter scratch src dst zero one) 0 r₁
      (3 * (r₁ scratch).length + 2) (true, r₂) :=
    exec_scatter scratch src dst (Ne.symm hst) (Ne.symm hdt) hsd zero one r₁
  have hseq := exec_seq (clear dst)
    (seq (transfer src scratch) (scatter scratch src dst zero one)) hclear
    (exec_seq (transfer src scratch) (scatter scratch src dst zero one) htransfer hscatter)
  have hout : r₂ = StackMachine.set r dst ((r src).map (mapBit zero one)) := by
    funext a
    by_cases hd : a = dst
    · subst a
      simp [r₂, r₁, r₀, hsd, hst, hdt, Ne.symm hsd, Ne.symm hdt, hempty]
    · by_cases hs : a = src
      · subst a
        simp [r₂, r₁, r₀, hd, hst, Ne.symm hdt, hempty]
      · by_cases ht : a = scratch
        · subst a
          simp [r₂, hd, hs, hempty]
        · simp [r₂, r₁, r₀, StackMachine.set, hd, hs, ht]
  have hcost : (r dst).length + 2 +
      (2 * (r₀ src).length + 2 + (3 * (r₁ scratch).length + 2)) =
      (r dst).length + 5 * (r src).length + 6 := by
    simp [r₁, r₀, hsd, Ne.symm hdt, hempty]
    omega
  rw [hout, hcost] at hseq
  exact hseq

@[simp] theorem mapBit_identity (b : Bool) : mapBit false true b = b := by
  cases b <;> rfl

@[simp] theorem mapBit_constant (b : Bool) : mapBit true true b = true := by
  cases b <;> rfl

theorem map_identity (xs : List Bool) : xs.map (mapBit false true) = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [ih]

theorem map_ones (xs : List Bool) :
    xs.map (mapBit true true) = List.replicate xs.length true := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [ih, List.replicate_succ]

def copy {k : Nat} (src dst scratch : Fin (k + 1)) := copyMap src dst scratch false true

theorem exec_copy {k : Nat} (src dst scratch : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ scratch) (hdt : dst ≠ scratch)
    (r : Registers k) (hempty : r scratch = []) :
    Exec (copy src dst scratch) (.inl false) r
      ((r dst).length + 5 * (r src).length + 6) (true, StackMachine.set r dst (r src)) := by
  simpa [copy, map_identity] using exec_copyMap src dst scratch hsd hst hdt false true r hempty

/-- Write source length as a unary counter, preserving source and scratch. -/
def length {k : Nat} (src dst scratch : Fin (k + 1)) := copyMap src dst scratch true true

theorem exec_length {k : Nat} (src dst scratch : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ scratch) (hdt : dst ≠ scratch)
    (r : Registers k) (hempty : r scratch = []) :
    Exec (length src dst scratch) (.inl false) r
      ((r dst).length + 5 * (r src).length + 6)
      (true, StackMachine.set r dst (List.replicate (r src).length true)) := by
  simpa [length, map_ones] using exec_copyMap src dst scratch hsd hst hdt true true r hempty

/-- The unary increment program is a literal one-bit push followed by halt. -/
def increment {k : Nat} (j : Fin (k + 1)) := push j true

theorem exec_increment {k : Nat} (j : Fin (k + 1)) (r : Registers k) (n : Nat)
    (hr : r j = List.replicate n true) :
    Exec (increment j) false r 2 (true, StackMachine.set r j (List.replicate (n + 1) true)) := by
  simpa [increment, hr, List.replicate_succ] using exec_push j true r

/-- Unary decrement saturates at zero. -/
def decrement {k : Nat} (j : Fin (k + 1)) := pop j

theorem exec_decrement {k : Nat} (j : Fin (k + 1)) (r : Registers k) (n : Nat)
    (hr : r j = List.replicate n true) :
    Exec (decrement j) false r 2 (true, StackMachine.set r j (List.replicate (n - 1) true)) := by
  have htail : (List.replicate n true).tail = List.replicate (n - 1) true := by
    cases n <;> simp [List.replicate_succ]
  simpa [decrement, hr, htail] using exec_pop j r

theorem copy_frame {k : Nat} (src dst a : Fin (k + 1)) (h : a ≠ dst) (r : Registers k) :
    StackMachine.set r dst (r src) a = r a := by simp [h]

theorem length_frame {k : Nat} (src dst a : Fin (k + 1)) (h : a ≠ dst) (r : Registers k) :
    StackMachine.set r dst (List.replicate (r src).length true) a = r a := by simp [h]

/-- The compiled clear program executes in the proved exact number of stack instructions. -/
theorem compiled_clear_runs {k : Nat} (j : Fin (k + 1)) (r : Registers k) :
    StackMachine.run (compile (clear j) Encoding.bool) ((r j).length + 2)
      ⟨0, r⟩ = some (true, StackMachine.set r j []) :=
  compile_exec Encoding.bool (exec_clear j r)

theorem compiled_transfer_runs {k : Nat} (src dst : Fin (k + 1)) (hne : src ≠ dst)
    (r : Registers k) (bound : Nat) (hb : (r src).length ≤ bound) :
    StackMachine.run (compile (transfer src dst) (Encoding.fin 3)) (2 * bound + 2)
      ⟨0, r⟩ = some (true, StackMachine.set (StackMachine.set r src []) dst
        ((r src).reverse ++ r dst)) := by
  apply StackMachine.run_mono _ (fuel := 2 * (r src).length + 2) (by omega)
  exact compile_exec (Encoding.fin 3) (exec_transfer src dst hne r)

/-- A linear stack-machine time bound for a preserving copy. -/
theorem compiled_copy_runs {k : Nat} (src dst scratch : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ scratch) (hdt : dst ≠ scratch)
    (r : Registers k) (hempty : r scratch = []) (bound : Nat)
    (hs : (r src).length ≤ bound) (hd : (r dst).length ≤ bound) :
    StackMachine.run (compile (copy src dst scratch) copyMapEncoding) (6 * bound + 6)
      ⟨(compile (copy src dst scratch) copyMapEncoding).start, r⟩ =
        some (true, StackMachine.set r dst (r src)) := by
  apply StackMachine.run_mono _ (fuel := (r dst).length + 5 * (r src).length + 6) (by omega)
  exact compile_exec copyMapEncoding (exec_copy src dst scratch hsd hst hdt r hempty)

/-- A linear stack-machine time bound for a preserving unary length computation. -/
theorem compiled_length_runs {k : Nat} (src dst scratch : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ scratch) (hdt : dst ≠ scratch)
    (r : Registers k) (hempty : r scratch = []) (bound : Nat)
    (hs : (r src).length ≤ bound) (hd : (r dst).length ≤ bound) :
    StackMachine.run (compile (length src dst scratch) copyMapEncoding) (6 * bound + 6)
      ⟨(compile (length src dst scratch) copyMapEncoding).start, r⟩ =
        some (true, StackMachine.set r dst (List.replicate (r src).length true)) := by
  apply StackMachine.run_mono _ (fuel := (r dst).length + 5 * (r src).length + 6) (by omega)
  exact compile_exec copyMapEncoding (exec_length src dst scratch hsd hst hdt r hempty)

end Complexity.StackWords
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/TapeToStacks.lean` (module `CobhamLean.Vendor.Complexity.TapeToStacks`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/TapeToStacks.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
A concrete simulation of a single tape by Boolean stacks. The current symbol
is stored in finite control; the left and right tails are encoded by two bits
per tape symbol. No instruction traverses or replaces an entire stack.
-/

@[expose] public section

namespace Complexity.TapeToStacks

open StackProgram

set_option backward.isDefEq.respectTransparency false

def high : Symbol → Bool
  | .blank | .bit false => false
  | .bit true | .sep => true

def low : Symbol → Bool
  | .blank | .bit true => false
  | .bit false | .sep => true

def pairSymbol : Bool → Bool → Symbol
  | false, false => .blank
  | false, true => .bit false
  | true, false => .bit true
  | true, true => .sep

@[simp] theorem pairSymbol_bits (a : Symbol) : pairSymbol (high a) (low a) = a := by
  cases a with
  | blank => rfl
  | sep => rfl
  | bit b => cases b <;> rfl

def symbols : List Symbol → List Bool
  | [] => []
  | a :: rest => high a :: low a :: symbols rest

@[simp] theorem symbols_length (xs : List Symbol) : (symbols xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [symbols, ih, Nat.mul_add]

def regs (io left right : List Bool) : StackMachine.Registers 2 :=
  fun i => if i = 0 then io else if i = 1 then left else right

@[simp] theorem regs_zero (io left right : List Bool) : regs io left right 0 = io := rfl
@[simp] theorem regs_one (io left right : List Bool) : regs io left right 1 = left := rfl
@[simp] theorem regs_two (io left right : List Bool) : regs io left right 2 = right := rfl

theorem fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have hi := i.isLt
  have hn : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases hn with hn | hn | hn
  · exact Or.inl (Fin.ext hn)
  · exact Or.inr (Or.inl (Fin.ext hn))
  · exact Or.inr (Or.inr (Fin.ext hn))

@[simp] theorem set_regs_zero (io left right xs : List Bool) :
    StackMachine.set (regs io left right) 0 xs = regs xs left right := by
  funext i
  rcases fin_three_cases i with rfl | rfl | rfl <;> simp [StackMachine.set]

@[simp] theorem set_regs_one (io left right xs : List Bool) :
    StackMachine.set (regs io left right) 1 xs = regs io xs right := by
  funext i
  rcases fin_three_cases i with rfl | rfl | rfl <;> simp [StackMachine.set]

@[simp] theorem set_regs_two (io left right xs : List Bool) :
    StackMachine.set (regs io left right) 2 xs = regs io left xs := by
  funext i
  rcases fin_three_cases i with rfl | rfl | rfl <;> simp [StackMachine.set]

inductive Label (M : Machine) where
  | read (q : Fin (M.states + 1)) (fromLeft : Bool)
  | readLow (q : Fin (M.states + 1)) (fromLeft first : Bool)
  | main (q : Fin (M.states + 1)) (head : Symbol)
  | writeHigh (q : Fin (M.states + 1)) (goLeft first : Bool)
  | haltHigh (decision first : Bool)
  | done (decision : Bool)

abbrev LabelSum (M : Machine) :=
  Sum (Fin (M.states + 1) × Bool)
    (Sum (Fin (M.states + 1) × (Bool × Bool))
      (Sum (Fin (M.states + 1) × Symbol)
        (Sum (Fin (M.states + 1) × (Bool × Bool)) (Sum (Bool × Bool) Bool))))

def Label.toSum {M : Machine} : Label M → LabelSum M
  | .read q b => .inl (q, b)
  | .readLow q b c => .inr (.inl (q, b, c))
  | .main q a => .inr (.inr (.inl (q, a)))
  | .writeHigh q b c => .inr (.inr (.inr (.inl (q, b, c))))
  | .haltHigh b c => .inr (.inr (.inr (.inr (.inl (b, c)))))
  | .done b => .inr (.inr (.inr (.inr (.inr b))))

def Label.ofSum {M : Machine} : LabelSum M → Label M
  | .inl (q, b) => .read q b
  | .inr (.inl (q, b, c)) => .readLow q b c
  | .inr (.inr (.inl (q, a))) => .main q a
  | .inr (.inr (.inr (.inl (q, b, c)))) => .writeHigh q b c
  | .inr (.inr (.inr (.inr (.inl (b, c))))) => .haltHigh b c
  | .inr (.inr (.inr (.inr (.inr b)))) => .done b

@[simp] theorem Label.ofSum_toSum {M : Machine} (q : Label M) :
    Label.ofSum q.toSum = q := by cases q <;> rfl

def symbolEncoding : Encoding Symbol where
  states := 3
  encode := fun a => match a with
    | .blank => 0
    | .bit false => 1
    | .bit true => 2
    | .sep => 3
  decode := fun q => match q.val with
    | 0 => .blank
    | 1 => .bit false
    | 2 => .bit true
    | _ => .sep
  decode_encode := by intro a; cases a with
    | blank => rfl
    | sep => rfl
    | bit b => cases b <;> rfl

def labelSumEncoding (M : Machine) : Encoding (LabelSum M) :=
  let q := Encoding.fin M.states
  let bb := Encoding.bool.prod Encoding.bool
  (q.prod Encoding.bool).sum ((q.prod bb).sum ((q.prod symbolEncoding).sum
    ((q.prod bb).sum (bb.sum Encoding.bool))))

def labelEncoding (M : Machine) : Encoding (Label M) where
  states := (labelSumEncoding M).states
  encode q := (labelSumEncoding M).encode q.toSum
  decode q := Label.ofSum ((labelSumEncoding M).decode q)
  decode_encode q := by simp [(labelSumEncoding M).decode_encode]

/-- The intermediate simulation uses only individual stack pops and pushes,
plus finite-control jumps and halts. `true` means the left tape stack. -/
def core (M : Machine) : Program 2 (Label M) where
  start := .read M.start false
  code label := match label with
    | .read q side =>
      .pop (if side then 1 else 2) (.main q .blank)
        (.readLow q side false) (.readLow q side true)
    | .readLow q side first =>
      .pop (if side then 1 else 2) (.done false)
        (.main q (pairSymbol first false)) (.main q (pairSymbol first true))
    | .main q a => match M.code q a with
      | .halt b => .push 2 (low a) (.haltHigh b (high a))
      | .step a .stay q' => .goto (.main q' a)
      | .step a .left q' => .push 2 (low a) (.writeHigh q' true (high a))
      | .step a .right q' => .push 1 (low a) (.writeHigh q' false (high a))
    | .writeHigh q side first =>
      .push (if side then 2 else 1) first (.read q side)
    | .haltHigh b first => .push 2 first (.done b)
    | .done b => .halt b

def readCost : List Symbol → Nat
  | [] => 1
  | _ :: _ => 2

theorem readCost_le (xs : List Symbol) : readCost xs ≤ 2 := by cases xs <;> simp [readCost]

/-- The right-head decoder costs one instruction for an implicit blank and two
instructions for an encoded symbol. -/
theorem exec_read_right (M : Machine) (q : Fin (M.states + 1))
    (io left : List Bool) (right : List Symbol) (time : Nat) (result : Bool × StackMachine.Registers 2)
    (h : Exec (core M) (.main q (right.headD .blank))
      (regs io left (symbols (right.drop 1))) time result) :
    Exec (core M) (.read q false) (regs io left (symbols right))
      (time + readCost right) result := by
  cases right with
  | nil =>
    exact .next (by simp [StackProgram.step, core, symbols, StackMachine.branch]) h
  | cons a rest =>
    have hs : StackProgram.step (core M) (.read q false) (regs io left (symbols (a :: rest))) =
        .inr (.readLow q false (high a), regs io left (low a :: symbols rest)) := by
      cases hhigh : high a <;> simp [StackProgram.step, core, symbols, StackMachine.branch, hhigh]
    have ht : StackProgram.step (core M) (.readLow q false (high a))
        (regs io left (low a :: symbols rest)) =
        .inr (.main q a, regs io left (symbols rest)) := by
      cases hlow : low a <;>
        simpa [StackProgram.step, core, StackMachine.branch, hlow] using pairSymbol_bits a
    exact .next hs (.next ht h)

theorem exec_read_left (M : Machine) (q : Fin (M.states + 1))
    (io right : List Bool) (left : List Symbol) (time : Nat) (result : Bool × StackMachine.Registers 2)
    (h : Exec (core M) (.main q (left.headD .blank))
      (regs io (symbols (left.drop 1)) right) time result) :
    Exec (core M) (.read q true) (regs io (symbols left) right)
      (time + readCost left) result := by
  cases left with
  | nil =>
    exact .next (by simp [StackProgram.step, core, symbols, StackMachine.branch]) h
  | cons a rest =>
    have hs : StackProgram.step (core M) (.read q true) (regs io (symbols (a :: rest)) right) =
        .inr (.readLow q true (high a), regs io (low a :: symbols rest) right) := by
      cases hhigh : high a <;> simp [StackProgram.step, core, symbols, StackMachine.branch, hhigh]
    have ht : StackProgram.step (core M) (.readLow q true (high a))
        (regs io (low a :: symbols rest) right) =
        .inr (.main q a, regs io (symbols rest) right) := by
      cases hlow : low a <;>
        simpa [StackProgram.step, core, StackMachine.branch, hlow] using pairSymbol_bits a
    exact .next hs (.next ht h)

theorem exec_halt (M : Machine) (q : Fin (M.states + 1)) (a : Symbol)
    (io left : List Bool) (right : List Symbol) (b : Bool)
    (hc : M.code q a = .halt b) :
    Exec (core M) (.main q a) (regs io left (symbols right)) 3
      (b, regs io left (symbols (a :: right))) := by
  apply Exec.next (q' := .haltHigh b (high a))
    (r' := regs io left (low a :: symbols right))
  · simp [StackProgram.step, core, hc]
  apply Exec.next (q' := .done b) (r' := regs io left (symbols (a :: right)))
  · simp [StackProgram.step, core, symbols]
  · exact .halt (by simp [StackProgram.step, core])

theorem exec_move_right (M : Machine) (q q' : Fin (M.states + 1))
    (scan a : Symbol) (hc : M.code q scan = .step a .right q')
    (io : List Bool) (left right : List Symbol) (time : Nat)
    (result : Bool × StackMachine.Registers 2)
    (h : Exec (core M) (.read q' false)
      (regs io (symbols (a :: left)) (symbols right)) time result) :
    Exec (core M) (.main q scan) (regs io (symbols left) (symbols right))
      (time + 2) result := by
  apply Exec.next (q' := .writeHigh q' false (high a))
    (r' := regs io (low a :: symbols left) (symbols right))
  · simp [StackProgram.step, core, hc]
  apply Exec.next (q' := .read q' false)
    (r' := regs io (symbols (a :: left)) (symbols right))
  · simp [StackProgram.step, core, symbols]
  · exact h

theorem exec_move_left (M : Machine) (q q' : Fin (M.states + 1))
    (scan a : Symbol) (hc : M.code q scan = .step a .left q')
    (io : List Bool) (left right : List Symbol) (time : Nat)
    (result : Bool × StackMachine.Registers 2)
    (h : Exec (core M) (.read q' true)
      (regs io (symbols left) (symbols (a :: right))) time result) :
    Exec (core M) (.main q scan) (regs io (symbols left) (symbols right))
      (time + 2) result := by
  apply Exec.next (q' := .writeHigh q' true (high a))
    (r' := regs io (symbols left) (low a :: symbols right))
  · simp [StackProgram.step, core, hc]
  apply Exec.next (q' := .read q' true)
    (r' := regs io (symbols left) (symbols (a :: right)))
  · simp [StackProgram.step, core, symbols]
  · exact h

/-- The current symbol is carried in finite control during the main simulation. -/
def mainRegs (io : List Bool) (t : Tape) : StackMachine.Registers 2 :=
  regs io (symbols t.left) (symbols (t.right.drop 1))

/-- Before halting, the current symbol is restored to the right stack. -/
def resultRegs (io : List Bool) (t : Tape) : StackMachine.Registers 2 :=
  regs io (symbols t.left) (symbols (t.read :: t.right.drop 1))

/-- Each genuine tape instruction is simulated by at most four elementary
stack instructions. The final decision and the whole tape are represented. -/
theorem simulate_main (M : Machine) (fuel : Nat) (c : Config M)
    (b : Bool) (out : Tape) (hrun : Complexity.run M fuel c = some (b, out))
    (io : List Bool) :
    ∃ time, time ≤ 4 * fuel ∧
      Exec (core M) (.main c.state c.tape.read) (mainRegs io c.tape) time
        (b, resultRegs io out) := by
  induction fuel generalizing c with
  | zero => simp [Complexity.run] at hrun
  | succ fuel ih =>
    cases hc : M.code c.state c.tape.read with
    | halt decision =>
      have heq : (decision, c.tape) = (b, out) := by simpa [Complexity.run, hc] using hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨3, by omega, exec_halt M c.state c.tape.read io (symbols c.tape.left)
        (c.tape.right.drop 1) decision hc⟩
    | step a d q =>
      have hnext : Complexity.run M fuel ⟨q, (c.tape.write a).move d⟩ = some (b, out) := by
        simpa only [Complexity.run, hc] using hrun
      obtain ⟨time, ht, he⟩ := ih ⟨q, (c.tape.write a).move d⟩ hnext
      cases d with
      | stay =>
        have he' : Exec (core M) (.main q a) (mainRegs io c.tape) time (b, resultRegs io out) := by
          simpa only [mainRegs, Tape.move, Tape.write, Tape.read, List.headD_cons,
            List.drop_succ_cons, List.drop_zero] using he
        refine ⟨time + 1, by omega, Exec.next ?_ he'⟩
        simp [StackProgram.step, core, hc]
      | right =>
        have he' : Exec (core M) (.main q ((c.tape.right.drop 1).headD .blank))
            (regs io (symbols (a :: c.tape.left)) (symbols ((c.tape.right.drop 1).drop 1)))
            time (b, resultRegs io out) := by
          simpa only [mainRegs, Tape.move, Tape.write, Tape.read] using he
        have hread := exec_read_right M q io (symbols (a :: c.tape.left))
          (c.tape.right.drop 1) time (b, resultRegs io out) he'
        have hp := exec_move_right M c.state q c.tape.read a hc io c.tape.left
          (c.tape.right.drop 1) _ _ hread
        have hcost := readCost_le (c.tape.right.drop 1)
        exact ⟨time + readCost (c.tape.right.drop 1) + 2, by omega, hp⟩
      | left =>
        have he' : Exec (core M) (.main q (c.tape.left.headD .blank))
            (regs io (symbols (c.tape.left.drop 1)) (symbols (a :: c.tape.right.drop 1)))
            time (b, resultRegs io out) := by
          rw [Tape.move_left_eq] at he
          simpa only [mainRegs, Tape.write, Tape.read, List.headD_cons,
            List.drop_succ_cons, List.drop_zero] using he
        have hread := exec_read_left M q io (symbols (a :: c.tape.right.drop 1))
          c.tape.left time (b, resultRegs io out) he'
        have hp := exec_move_left M c.state q c.tape.read a hc io c.tape.left
          (c.tape.right.drop 1) _ _ hread
        have hcost := readCost_le c.tape.left
        exact ⟨time + readCost c.tape.left + 2, by omega, hp⟩

theorem simulate_core (M : Machine) (fuel : Nat) (input : List Bool)
    (b : Bool) (out : Tape) (hrun : runInput M fuel input = some (b, out))
    (io : List Bool) :
    ∃ time, time ≤ 4 * fuel + 2 ∧
      Exec (core M) (core M).start (regs io [] (symbols (input.map Symbol.bit))) time
        (b, resultRegs io out) := by
  obtain ⟨time, ht, he⟩ := simulate_main M fuel (initial M input) b out hrun io
  have hp := exec_read_right M M.start io [] (input.map Symbol.bit) time (b, resultRegs io out) he
  have hcost := readCost_le (input.map Symbol.bit)
  exact ⟨time + readCost (input.map Symbol.bit), by omega, hp⟩

@[simp] theorem symbols_append (xs ys : List Symbol) :
    symbols (xs ++ ys) = symbols xs ++ symbols ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [symbols, ih]

/-- Expand raw bits to symbol pairs by three counted instructions per bit. -/
def expand : Program 2 (Fin 6) where
  start := 0
  code q := if q = 0 then .pop 1 1 2 4
    else if q = 1 then .halt true
    else if q = 2 then .push 2 true 3
    else if q = 3 then .push 2 false 0
    else if q = 4 then .push 2 false 5
    else .push 2 true 0

theorem exec_expand (io xs right : List Bool) :
    Exec expand 0 (regs io xs right) (3 * xs.length + 2)
      (true, regs io [] (symbols (xs.reverse.map Symbol.bit) ++ right)) := by
  induction xs generalizing right with
  | nil =>
    exact .next (q' := 1) (r' := regs io [] right)
      (by simp [StackProgram.step, expand, StackMachine.branch])
      (.halt (by simp [StackProgram.step, expand, symbols]))
  | cons b xs ih =>
    have h := ih (high (.bit b) :: low (.bit b) :: right)
    have hpop : StackProgram.step expand 0 (regs io (b :: xs) right) =
        .inr ((if b then 4 else 2), regs io xs right) := by
      cases b <;> simp [StackProgram.step, expand, StackMachine.branch]
    have hlow : StackProgram.step expand (if b then 4 else 2) (regs io xs right) =
        .inr ((if b then 5 else 3), regs io xs (low (.bit b) :: right)) := by
      cases b <;> simp [StackProgram.step, expand, low]
    have hhigh : StackProgram.step expand (if b then 5 else 3)
        (regs io xs (low (.bit b) :: right)) =
        .inr (0, regs io xs (high (.bit b) :: low (.bit b) :: right)) := by
      cases b <;> simp [StackProgram.step, expand, high]
    simpa [List.reverse_cons, List.map_append, symbols, List.append_assoc,
      Nat.mul_add, Nat.add_assoc] using Exec.next hpop (Exec.next hlow (Exec.next hhigh h))

def initializer : Program 2 (Sum (Fin 4) (Fin 6)) :=
  seq (StackWords.transfer 0 1) expand

theorem exec_initializer (input : List Bool) :
    Exec initializer initializer.start (regs input [] []) (5 * input.length + 4)
      (true, regs [] [] (symbols (input.map Symbol.bit))) := by
  have ht := StackWords.exec_transfer (k := 2) 0 1 (by decide) (regs input [] [])
  simp only [regs_zero, regs_one, set_regs_zero, set_regs_one, List.append_nil] at ht
  have he := exec_expand [] input.reverse []
  simp only [List.reverse_reverse, List.length_reverse, List.append_nil] at he
  simpa [initializer, seq, expand, StackWords.transfer, Nat.mul_add, Nat.add_assoc,
    show 2 * input.length + 2 + (3 * input.length + 2) = 5 * input.length + 4 by omega]
    using exec_seq (StackWords.transfer 0 1) expand ht he

/-- Consume consecutive bit symbols. A delimiter is consumed, and the remainder
is subsequently erased by a separate counted clearing loop. -/
def trim : Program 2 (Fin 6) where
  start := 0
  code q := if q = 0 then .pop 2 1 2 3
    else if q = 1 then .halt true
    else if q = 2 then .pop 2 1 1 4
    else if q = 3 then .pop 2 1 5 1
    else if q = 4 then .push 1 false 0
    else .push 1 true 0

def afterBits : List Symbol → List Symbol
  | [] => []
  | .bit _ :: xs => afterBits xs
  | _ :: xs => xs

def trimCost : List Symbol → Nat
  | [] => 2
  | .bit _ :: xs => trimCost xs + 3
  | _ :: _ => 3

theorem afterBits_length_le (xs : List Symbol) : (afterBits xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [afterBits]
  | cons a xs ih => cases a <;> simp [afterBits] <;> omega

theorem trimCost_le (xs : List Symbol) : trimCost xs ≤ 3 * xs.length + 3 := by
  induction xs with
  | nil => simp [trimCost]
  | cons a xs ih => cases a <;> simp [trimCost] <;> omega

theorem exec_trim (io accum : List Bool) (xs : List Symbol) :
    Exec trim 0 (regs io accum (symbols xs)) (trimCost xs)
      (true, regs io ((Tape.bits xs).reverse ++ accum) (symbols (afterBits xs))) := by
  induction xs generalizing accum with
  | nil =>
    exact .next (q' := 1) (r' := regs io accum [])
      (by simp [StackProgram.step, trim, symbols, StackMachine.branch])
      (.halt (by simp [StackProgram.step, trim, Tape.bits, afterBits, symbols]))
  | cons a xs ih =>
    cases a with
    | blank =>
      apply Exec.next (q' := 2) (r' := regs io accum (false :: symbols xs))
      · simp [StackProgram.step, trim, symbols, high, low, StackMachine.branch]
      apply Exec.next (q' := 1) (r' := regs io accum (symbols xs))
      · simp [StackProgram.step, trim, StackMachine.branch]
      exact .halt (by simp [StackProgram.step, trim, Tape.bits, afterBits])
    | sep =>
      apply Exec.next (q' := 3) (r' := regs io accum (true :: symbols xs))
      · simp [StackProgram.step, trim, symbols, high, low, StackMachine.branch]
      apply Exec.next (q' := 1) (r' := regs io accum (symbols xs))
      · simp [StackProgram.step, trim, StackMachine.branch]
      exact .halt (by simp [StackProgram.step, trim, Tape.bits, afterBits])
    | bit b =>
      have h := ih (b :: accum)
      have hhigh : StackProgram.step trim 0 (regs io accum (symbols (.bit b :: xs))) =
          .inr ((if b then 3 else 2), regs io accum (low (.bit b) :: symbols xs)) := by
        cases b <;> simp [StackProgram.step, trim, symbols, high, low, StackMachine.branch]
      have hlow : StackProgram.step trim (if b then 3 else 2)
          (regs io accum (low (.bit b) :: symbols xs)) =
          .inr ((if b then 5 else 4), regs io accum (symbols xs)) := by
        cases b <;> simp [StackProgram.step, trim, low, StackMachine.branch]
      have hpush : StackProgram.step trim (if b then 5 else 4) (regs io accum (symbols xs)) =
          .inr (0, regs io (b :: accum) (symbols xs)) := by
        cases b <;> simp [StackProgram.step, trim]
      simpa [Tape.bits, afterBits, trimCost, List.reverse_cons, List.append_assoc,
        Nat.add_assoc] using Exec.next hhigh (Exec.next hlow (Exec.next hpush h))

abbrev ExtractLabel := Sum Bool (Sum (Fin 6) (Sum Bool (Fin 4)))

def extractor : Program 2 ExtractLabel :=
  seq (StackWords.clear 1) (seq trim (seq (StackWords.clear 2) (StackWords.transfer 1 0)))

def extractCost (left xs : List Symbol) : Nat :=
  2 * left.length + 2 + (trimCost xs +
    (2 * (afterBits xs).length + 2 + (2 * (Tape.bits xs).length + 2)))

theorem exec_extractor (left xs : List Symbol) :
    Exec extractor extractor.start (regs [] (symbols left) (symbols xs))
      (extractCost left xs) (true, regs (Tape.bits xs) [] []) := by
  have hleft := StackWords.exec_clear (k := 2) 1 (regs [] (symbols left) (symbols xs))
  simp only [regs_one, symbols_length, set_regs_one] at hleft
  have ht := exec_trim [] [] xs
  simp only [List.append_nil] at ht
  have hright := StackWords.exec_clear (k := 2) 2
    (regs [] (Tape.bits xs).reverse (symbols (afterBits xs)))
  simp only [regs_two, symbols_length, set_regs_two] at hright
  have hout := StackWords.exec_transfer (k := 2) 1 0 (by decide)
    (regs [] (Tape.bits xs).reverse [])
  simp only [regs_one, regs_zero, List.length_reverse, List.reverse_reverse,
    List.append_nil, set_regs_one, set_regs_zero] at hout
  exact exec_seq _ _ hleft (exec_seq _ _ ht (exec_seq _ _ hright hout))

theorem extractCost_le (left xs : List Symbol) :
    extractCost left xs ≤ 2 * left.length + 7 * xs.length + 9 := by
  have ha := afterBits_length_le xs
  have hc := trimCost_le xs
  have hb := Tape.bits_length_le xs
  unfold extractCost
  omega

@[simp] theorem bits_restore_head (t : Tape) :
    Tape.bits (t.read :: t.right.drop 1) = t.output := by
  cases t with | mk left right => cases right <;> simp [Tape.read, Tape.bits, Tape.output]

theorem restore_head_length_le (t : Tape) :
    (t.read :: t.right.drop 1).length ≤ t.right.length + 1 := by
  cases t with | mk left right => cases right <;> simp

abbrev NormalLabel (M : Machine) :=
  Sum (Sum (Fin 4) (Fin 6)) (Sum (Label M) ExtractLabel)

def normalized (M : Machine) : Program 2 (NormalLabel M) :=
  seq initializer (seq (core M) extractor)

def normalEncoding (M : Machine) : Encoding (NormalLabel M) :=
  Encoding.sum (Encoding.sum (Encoding.fin 3) (Encoding.fin 5))
    (Encoding.sum (labelEncoding M)
      (Encoding.sum Encoding.bool
        (Encoding.sum (Encoding.fin 5) (Encoding.sum Encoding.bool (Encoding.fin 3)))))

/-- The complete simulator starts from raw binary input and returns precisely the
contiguous binary output, with both work registers empty. Erasing work data and
stopping at the first output delimiter are counted computations. -/
theorem exec_normalized (M : Machine) (fuel : Nat) (input : List Bool) (out : Tape)
    (h : runInput M fuel input = some (true, out)) :
    ∃ time, time ≤ 18 * (input.length + fuel + 2) ∧
      Exec (normalized M) (normalized M).start (regs input [] []) time
        (true, regs out.output [] []) := by
  obtain ⟨time, ht, he⟩ := simulate_core M fuel input true out h []
  have hout := exec_extractor out.left (out.read :: out.right.drop 1)
  rw [bits_restore_head] at hout
  have hfull := exec_seq initializer (seq (core M) extractor) (exec_initializer input)
    (exec_seq (core M) extractor he hout)
  have hcost := extractCost_le out.left (out.read :: out.right.drop 1)
  have hlen := restore_head_length_le out
  have hsize := run_size_le M fuel (initial M input) (true, out) h
  simp only [initial, Tape.size_ofInput] at hsize
  simp only [Tape.size] at hsize
  refine ⟨5 * input.length + 4 + (time + extractCost out.left (out.read :: out.right.drop 1)),
    by omega, hfull⟩

def normalizedMachine (M : Machine) : StackMachine.Machine :=
  compile (normalized M) (normalEncoding M)

theorem registers_initial (input : List Bool) :
    (fun j : Fin 3 => if j = 0 then input else []) = regs input [] [] := by
  funext j
  rcases fin_three_cases j with rfl | rfl | rfl <;> rfl

theorem run_normalizedMachine (M : Machine) (fuel : Nat) (input : List Bool) (out : Tape)
    (h : runInput M fuel input = some (true, out)) :
    ∃ time, time ≤ 18 * (input.length + fuel + 2) ∧
      StackMachine.runInput (normalizedMachine M) time input = some (true, regs out.output [] []) := by
  obtain ⟨time, ht, he⟩ := exec_normalized M fuel input out h
  exact ⟨time, ht, by
    simpa only [StackMachine.runInput, StackMachine.initial, normalizedMachine, compile,
      registers_initial] using compile_exec (normalEncoding M) he⟩

/-- Composition of two arbitrary tape transducers, with explicit cleanup between
them, on a fixed three-register Boolean stack machine. -/
def compositionProgram (first second : Machine) :
    Program 2 (Sum (NormalLabel first) (NormalLabel second)) :=
  seq (normalized first) (normalized second)

def compositionMachine (first second : Machine) : StackMachine.Machine :=
  compile (compositionProgram first second)
    (Encoding.sum (normalEncoding first) (normalEncoding second))

theorem run_compositionMachine (first second : Machine)
    (firstFuel secondFuel : Nat) (input : List Bool) (middle out : Tape)
    (hfirst : runInput first firstFuel input = some (true, middle))
    (hsecond : runInput second secondFuel middle.output = some (true, out)) :
    ∃ time, time ≤ 72 * (input.length + firstFuel + secondFuel + 1) ∧
      StackMachine.runInput (compositionMachine first second) time input =
        some (true, regs out.output [] []) := by
  obtain ⟨t, ht, he⟩ := exec_normalized first firstFuel input middle hfirst
  obtain ⟨s, hs, hf⟩ := exec_normalized second secondFuel middle.output out hsecond
  have hm := runInput_output_length_le first firstFuel input (true, middle) hfirst
  simp only at hm
  have hh := compile_exec (Encoding.sum (normalEncoding first) (normalEncoding second))
    (exec_seq (normalized first) (normalized second) he hf)
  refine ⟨t + s, by omega, ?_⟩
  simpa only [StackMachine.runInput, StackMachine.initial, compositionMachine,
    compositionProgram, compile, seq, registers_initial] using hh

end Complexity.TapeToStacks
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Classes.lean` (module `CobhamLean.Vendor.Complexity.Classes`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Classes.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Machine-based complexity definitions over binary words. All time bounds count
the local instructions of `Machine.run`; no Lean function is assigned a cost by
assertion. The coefficients and exponents are uniform over all inputs.

This module fixes the foundation independently of SAT. Later modules prove
polynomial-time composition and Cook–Levin for these same concrete definitions.
-/

@[expose] public section

namespace Complexity

/-- Binary words. -/
abbrev Word := List Bool

/-- A language (decision problem): a set of binary words. -/
abbrev Language := Word → Prop

/-- The bound `c * (n + 1) ^ k`. Every polynomial in `n` with natural coefficients
is at most such a bound, so these bounds express polynomial time and length.
`Nat.pow` is written out so that this term is the same when Mathlib is imported. -/
def powerBound (coefficient exponent inputSize : Nat) : Nat :=
  coefficient * Nat.pow (inputSize + 1) exponent

/-- `powerBound` in the usual notation. -/
theorem powerBound_eq (coefficient exponent inputSize : Nat) :
    powerBound coefficient exponent inputSize = coefficient * (inputSize + 1) ^ exponent := rfl

/-- The pair `(x, y)` as one word, `|x|` ones, a zero, `x`, `y`: how NP verifiers get input. -/
def pairWords (x y : Word) : Word :=
  List.replicate x.length true ++ false :: (x ++ y)

/-- `M` accepts `input`: its run on `input` halts with decision `true`. -/
def Accepts (M : Machine) (input : Word) : Prop :=
  ∃ time tape, runInput M time input = some (true, tape)

/-- `M` halts, accepting or rejecting, within `c * (n + 1) ^ k` steps on every input. -/
def PolynomialTimeMachine (M : Machine) : Prop :=
  ∃ coefficient exponent, ∀ input : Word,
    ∃ time decision tape,
      time ≤ powerBound coefficient exponent input.length ∧
      runInput M time input = some (decision, tape)

/-- `f` is computable in polynomial time: one machine, on every input `x` of
length `n`, halts with decision `true` within `c * (n + 1) ^ k` steps, with
`f x` as the output (`Tape.output`) of its final tape. -/
def PolyTime (f : Word → Word) : Prop :=
  ∃ M : Machine, ∃ coefficient exponent, ∀ input : Word,
    ∃ time tape,
      time ≤ powerBound coefficient exponent input.length ∧
      runInput M time input = some (true, tape) ∧
      tape.output = f input

/-- Deterministic polynomial-time decision of a binary-word language. -/
def InP (L : Language) : Prop :=
  ∃ M : Machine, PolynomialTimeMachine M ∧
    ∀ input, L input ↔ Accepts M input

/-- NP, in its certificate (verifier) form: some polynomial-time machine `M` and
bound `p n = c * (n + 1) ^ k` satisfy, for every word `x`: `x ∈ L` iff `M`
accepts `pairWords x w` for some certificate `w` with `|w| ≤ p |x|`. -/
def InNP (L : Language) : Prop :=
  ∃ M : Machine, ∃ coefficient exponent,
    PolynomialTimeMachine M ∧
    ∀ input, L input ↔
      ∃ witness : Word,
        witness.length ≤ powerBound coefficient exponent input.length ∧
        Accepts M (pairWords input witness)

/-- Karp reducibility: a polynomial-time `f` with `x ∈ A ↔ f x ∈ B` for every word `x`. -/
def PolyRed (A B : Language) : Prop :=
  ∃ f : Word → Word, PolyTime f ∧ ∀ input, A input ↔ B (f input)

/-- `L` is NP-hard: every language in NP reduces to `L`. -/
def NPHard (L : Language) : Prop :=
  ∀ A : Language, InNP A → PolyRed A L

/-- `L` is NP-complete: `L` is in NP and is NP-hard. -/
def NPComplete (L : Language) : Prop :=
  InNP L ∧ NPHard L

/-- Halting immediately preserves the input as the output. -/
def identityMachine : Machine where
  states := 0
  start := ⟨0, by decide⟩
  code := fun _ _ => .halt true

@[simp] theorem Tape.bits_map_bit (input : Word) :
    Tape.bits (input.map Symbol.bit) = input := by
  induction input with
  | nil => rfl
  | cons b input ih => simp [Tape.bits, ih]

@[simp] theorem Tape.output_ofInput (input : Word) :
    (Tape.ofInput input).output = input := by
  simp [Tape.ofInput, Tape.output]

theorem polyTime_id : PolyTime (fun input => input) := by
  refine ⟨identityMachine, 1, 0, ?_⟩
  intro input
  refine ⟨1, Tape.ofInput input, ?_, ?_, ?_⟩
  · simp [powerBound_eq]
  · rfl
  · exact Tape.output_ofInput input

theorem polyRed_refl (A : Language) : PolyRed A A :=
  ⟨fun input => input, polyTime_id, fun _ => Iff.rfl⟩

theorem polyTime_congr {f g : Word → Word}
    (hfg : ∀ input, f input = g input) (hf : PolyTime f) : PolyTime g := by
  obtain ⟨M, coefficient, exponent, hM⟩ := hf
  refine ⟨M, coefficient, exponent, ?_⟩
  intro input
  obtain ⟨time, tape, ht, hr, ho⟩ := hM input
  exact ⟨time, tape, ht, hr, ho.trans (hfg input)⟩

theorem inNP_congr {A B : Language}
    (hAB : ∀ input, A input ↔ B input) (hA : InNP A) : InNP B := by
  obtain ⟨M, coefficient, exponent, hM, hA⟩ := hA
  exact ⟨M, coefficient, exponent, hM,
    fun input => (hAB input).symm.trans (hA input)⟩

theorem polyRed_congr {A A' B B' : Language}
    (hA : ∀ input, A input ↔ A' input)
    (hB : ∀ input, B input ↔ B' input)
    (h : PolyRed A B) : PolyRed A' B' := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf, fun input =>
    (hA input).symm.trans ((h input).trans (hB (f input)))⟩

end Complexity
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Clock.lean` (module `CobhamLean.Vendor.Complexity.Clock`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Clock.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Explicit polynomial clocks for verifier computations. These lemmas turn the
unbounded acceptance predicate into bounded acceptance using the same concrete
machine and its proved all-input running-time bound.
-/

@[expose] public section

namespace Complexity

theorem powerBound_mono (c k : Nat) {n m : Nat} (h : n ≤ m) :
    powerBound c k n ≤ powerBound c k m := by
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)

@[simp] theorem pairWords_length (x y : Word) :
    (pairWords x y).length = 2 * x.length + 1 + y.length := by
  simp [pairWords, List.length_append, List.length_replicate]
  omega

/-- A concrete clock dominates a halting computation whenever one halting
observation within that clock is known. -/
theorem accepts_iff_at_clock (M : Machine) (input : Word) (clock : Nat)
    (hclock : ∃ time decision tape, time ≤ clock ∧
      runInput M time input = some (decision, tape)) :
    Accepts M input ↔ ∃ tape, runInput M clock input = some (true, tape) := by
  constructor
  · intro ⟨time, tape, hrun⟩
    obtain ⟨t, decision, finalTape, ht, hfinal⟩ := hclock
    have heq := run_deterministic M (initial M input) hrun hfinal
    have hb : decision = true := (congrArg Prod.fst heq).symm
    subst decision
    exact ⟨finalTape, run_mono M ht (initial M input) _ hfinal⟩
  · intro ⟨tape, hrun⟩
    exact ⟨clock, tape, hrun⟩

/-- The verifier horizon after substituting the polynomial certificate bound
into the length of the explicit pair encoding. -/
def verifierClock (timeCoefficient timeExponent witnessCoefficient witnessExponent n : Nat) : Nat :=
  powerBound timeCoefficient timeExponent
    (2 * n + 1 + powerBound witnessCoefficient witnessExponent n)

theorem paired_accepts_iff_at_clock (M : Machine) (tc tk wc wk : Nat)
    (hM : ∀ input : Word, ∃ time decision tape,
      time ≤ powerBound tc tk input.length ∧
      runInput M time input = some (decision, tape))
    (input witness : Word) (hw : witness.length ≤ powerBound wc wk input.length) :
    Accepts M (pairWords input witness) ↔
      ∃ tape, runInput M (verifierClock tc tk wc wk input.length)
        (pairWords input witness) = some (true, tape) := by
  apply accepts_iff_at_clock
  obtain ⟨time, decision, tape, ht, hr⟩ := hM (pairWords input witness)
  refine ⟨time, decision, tape, Nat.le_trans ht ?_, hr⟩
  apply powerBound_mono
  simp only [pairWords_length]
  omega

theorem pair_size_power_bound (wc wk n : Nat) :
    2 * n + 1 + powerBound wc wk n + 1 ≤ (wc + 4) * (n + 1) ^ (wk + 1) := by
  have hpow : (n + 1) ^ wk ≤ (n + 1) ^ (wk + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hn : n + 1 ≤ (n + 1) ^ (wk + 1) := Nat.le_pow (by omega)
  have hmul := Nat.mul_le_mul_left wc hpow
  rw [powerBound_eq, Nat.add_mul]
  omega

/-- An explicit monomial dominating the verifier horizon; no polynomial
algebra library or asymptotic notation is needed. -/
theorem verifierClock_le_powerBound (tc tk wc wk n : Nat) :
    verifierClock tc tk wc wk n ≤
      powerBound (tc * (wc + 4) ^ tk) ((wk + 1) * tk) n := by
  have hp := Nat.pow_le_pow_left (pair_size_power_bound wc wk n) tk
  have hm := Nat.mul_le_mul_left tc hp
  simpa [verifierClock, powerBound_eq, Nat.mul_pow, Nat.pow_mul, Nat.mul_assoc] using hm

/-- Every NP language has a single explicit polynomial clock in the instance
length for all its bounded certificates. This is a preparation lemma for the
tableau; it is not a SAT reduction. -/
theorem inNP_clocked {L : Language} (hL : InNP L) :
    ∃ M : Machine, ∃ wc wk tc tk,
      ∀ input, L input ↔ ∃ witness : Word,
        witness.length ≤ powerBound wc wk input.length ∧
        ∃ tape, runInput M
          (powerBound (tc * (wc + 4) ^ tk) ((wk + 1) * tk) input.length)
          (pairWords input witness) = some (true, tape) := by
  obtain ⟨M, wc, wk, ⟨tc, tk, hM⟩, hL⟩ := hL
  refine ⟨M, wc, wk, tc, tk, ?_⟩
  intro input
  rw [hL]
  constructor
  · intro ⟨witness, hw, ha⟩
    have hsmall := (paired_accepts_iff_at_clock M tc tk wc wk hM input witness hw).mp ha
    obtain ⟨tape, ht⟩ := hsmall
    exact ⟨witness, hw, tape,
      run_mono M (verifierClock_le_powerBound tc tk wc wk input.length)
        (initial M (pairWords input witness)) _ ht⟩
  · intro ⟨witness, hw, tape, ht⟩
    exact ⟨witness, hw, _, tape, ht⟩

/-- A computed output cannot be longer than a polynomial: its bits have to
occur on the tape reached by the actual local computation. -/
theorem polyTime_output_length {f : Word → Word} (hf : PolyTime f) :
    ∃ c k, ∀ input : Word, (f input).length ≤ powerBound c k input.length := by
  obtain ⟨M, c, k, hM⟩ := hf
  refine ⟨1 + 2 * c, k + 1, ?_⟩
  intro input
  obtain ⟨time, tape, ht, hr, ho⟩ := hM input
  have hs := runInput_output_length_le M time input (true, tape) hr
  have hp : (input.length + 1) ^ k ≤ (input.length + 1) ^ (k + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hn : input.length + 1 ≤ (input.length + 1) ^ (k + 1) := Nat.le_pow (by omega)
  have hc := Nat.mul_le_mul_left c hp
  rw [ho] at hs
  simp only [powerBound_eq] at ht ⊢
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

end Complexity
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/PolynomialBound.lean` (module `CobhamLean.Vendor.Complexity.PolynomialBound`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/PolynomialBound.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Elementary closure laws for numerical polynomial upper bounds. These do not
assert that an arbitrary bounded function is polynomial-time computable.
-/

@[expose] public section

namespace Complexity

def PolynomialBound (f : Nat → Nat) : Prop :=
  ∃ c k, ∀ n, f n ≤ powerBound c k n

namespace PolynomialBound

theorem constant (c : Nat) : PolynomialBound (fun _ => c) :=
  ⟨c, 0, by intro n; simp [powerBound_eq]⟩

theorem identity : PolynomialBound (fun n => n) :=
  ⟨1, 1, by intro n; simp [powerBound_eq]⟩

theorem weaken {f g : Nat → Nat} (h : PolynomialBound g) (hle : ∀ n, f n ≤ g n) :
    PolynomialBound f := by
  obtain ⟨c, k, h⟩ := h
  exact ⟨c, k, fun n => Nat.le_trans (hle n) (h n)⟩

theorem add {f g : Nat → Nat} (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun n => f n + g n) := by
  obtain ⟨c, k, hf⟩ := hf
  obtain ⟨d, l, hg⟩ := hg
  refine ⟨c + d, k + l, ?_⟩
  intro n
  have hk : (n + 1) ^ k ≤ (n + 1) ^ (k + l) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hl : (n + 1) ^ l ≤ (n + 1) ^ (k + l) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hc := Nat.le_trans (hf n) (Nat.mul_le_mul_left c hk)
  have hd := Nat.le_trans (hg n) (Nat.mul_le_mul_left d hl)
  simpa only [powerBound_eq, Nat.add_mul] using Nat.add_le_add hc hd

theorem mul {f g : Nat → Nat} (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun n => f n * g n) := by
  obtain ⟨c, k, hf⟩ := hf
  obtain ⟨d, l, hg⟩ := hg
  refine ⟨c * d, k + l, ?_⟩
  intro n
  have h := Nat.mul_le_mul (hf n) (hg n)
  simpa [powerBound_eq, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

theorem pow {f : Nat → Nat} (hf : PolynomialBound f) (k : Nat) :
    PolynomialBound (fun n => f n ^ k) := by
  induction k with
  | zero => simpa using constant 1
  | succ k ih => simpa only [Nat.pow_succ] using ih.mul hf

theorem power (c k : Nat) : PolynomialBound (powerBound c k) :=
  ⟨c, k, fun _ => Nat.le_refl _⟩

theorem comp {f g : Nat → Nat} (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun n => f (g n)) := by
  obtain ⟨c, k, hf⟩ := hf
  have h := (constant c).mul ((hg.add (constant 1)).pow k)
  exact h.weaken (fun n => hf (g n))

end PolynomialBound

end Complexity
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackInit.lean` (module `CobhamLean.Vendor.Complexity.StackInit`). 107 standalone occurrence(s) of ['stacks', 'variables'] written with guillemets. Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackInit.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Initialize the concrete one-tape stack-register representation from raw binary
input. All control counters are finite states fixed by the register count.
-/

@[expose] public section

namespace Complexity.StackInit

open StackCompiler

/-- Preparation phases: 0 is halt; 1..count emit remaining separators; then
scan, prefix placement, and initial left move. -/
@[reducible] def prepare («stacks» : Nat) : Machine where
  states := «stacks» + 4
  start := ⟨«stacks» + 4, by omega⟩
  code q a :=
    if q.val = «stacks» + 4 then .step a .left ⟨«stacks» + 3, by omega⟩
    else if q.val = «stacks» + 3 then .step .sep .right ⟨«stacks» + 2, by omega⟩
    else if q.val = «stacks» + 2 then
      if a = .blank then .step .sep .stay ⟨«stacks» + 1, by omega⟩
      else .step a .right ⟨«stacks» + 2, by omega⟩
    else if q.val = 0 then .halt true
    else if q.val = 1 then .step .sep .stay 0
    else .step .sep .right ⟨q.val - 1, by have := q.isLt; omega⟩


@[simp] theorem prepare_code_halt («stacks» : Nat) (a : Symbol) :
    (prepare «stacks»).code 0 a = .halt true := by simp [prepare]

theorem prepare_code_emit («stacks» : Nat) (q : Fin («stacks» + 4 + 1))
    (hq : 0 < q.val) (hbound : q.val ≤ «stacks» + 1) (a : Symbol) :
    (prepare «stacks»).code q a =
      if q.val = 1 then .step .sep .stay 0
      else .step .sep .right ⟨q.val - 1, by change q.val - 1 < «stacks» + 4 + 1; have := q.isLt; omega⟩ := by
  have h4 : q.val ≠ «stacks» + 4 := by omega
  have h3 : q.val ≠ «stacks» + 3 := by omega
  have h2 : q.val ≠ «stacks» + 2 := by omega
  have h0 : q.val ≠ 0 := by omega
  simp only [prepare, h4, h3, h2, h0, ↓reduceIte]

/-- Emit `remaining` separators, ending with the head on the last. -/
theorem emit_run («stacks» remaining : Nat) (hpos : 0 < remaining)
    (hrem : remaining ≤ «stacks» + 1) (left : List Symbol) (right : List Symbol)
    (hr : right = [] ∨ right = [.sep]) :
    run (prepare «stacks») (remaining + 1)
      ⟨⟨remaining, by change remaining < «stacks» + 4 + 1; omega⟩, ⟨left, right⟩⟩ =
      some (true, ⟨List.replicate (remaining - 1) .sep ++ left, [.sep]⟩) := by
  induction remaining generalizing left right with
  | zero => omega
  | succ remaining ih =>
    rw [run]
    have h4 : remaining + 1 ≠ «stacks» + 4 := by omega
    have h3 : remaining + 1 ≠ «stacks» + 3 := by omega
    have h2 : remaining + 1 ≠ «stacks» + 2 := by omega
    simp only [prepare, h4, h3, h2, Nat.succ_ne_zero, ↓reduceIte]
    by_cases hz : remaining = 0
    · subst remaining
      rcases hr with rfl | rfl <;>
        simp [run, Tape.write, Tape.move]
    · have hne1 : remaining + 1 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte]
      have hi := ih (by omega) (by omega) (.sep :: left) [] (Or.inl rfl)
      have hrepl : List.replicate remaining Symbol.sep ++ left =
          List.replicate (remaining - 1) Symbol.sep ++ .sep :: left := by
        conv => lhs; rw [show remaining = (remaining - 1) + 1 by omega]
        rw [List.replicate_succ']
        simp only [List.append_assoc, List.singleton_append]
      rcases hr with rfl | rfl <;>
        simpa only [prepare, Tape.read, Tape.write, Tape.move, List.drop_nil, List.drop_cons,
          List.drop_zero, show List.drop 1 [Symbol.sep] = [] from rfl, List.cons_append, Nat.add_sub_cancel, hrepl] using hi


@[simp] theorem prepare_code_scan («stacks» : Nat) (a : Symbol) :
    (prepare «stacks»).code ⟨«stacks» + 2, by change _ < «stacks» + 4 + 1; omega⟩ a =
      if a = .blank then .step .sep .stay ⟨«stacks» + 1, by change _ < «stacks» + 4 + 1; omega⟩
      else .step a .right ⟨«stacks» + 2, by change _ < «stacks» + 4 + 1; omega⟩ := by simp [prepare]

@[simp] theorem prepare_code_prefix («stacks» : Nat) (a : Symbol) :
    (prepare «stacks»).code ⟨«stacks» + 3, by change _ < «stacks» + 4 + 1; omega⟩ a =
      .step .sep .right ⟨«stacks» + 2, by change _ < «stacks» + 4 + 1; omega⟩ := by simp [prepare]

@[simp] theorem prepare_code_start («stacks» : Nat) (a : Symbol) :
    (prepare «stacks»).code (prepare «stacks»).start a =
      .step a .left ⟨«stacks» + 3, by change _ < «stacks» + 4 + 1; omega⟩ := by simp [prepare]

theorem scan_run («stacks» : Nat) (word : List Bool) (left : List Symbol) :
    run (prepare «stacks») (word.length + «stacks» + 3)
      ⟨⟨«stacks» + 2, by change _ < «stacks» + 4 + 1; omega⟩, ⟨left, word.map Symbol.bit⟩⟩ =
      some (true, ⟨List.replicate «stacks» .sep ++ (word.map Symbol.bit).reverse ++ left,
        [.sep]⟩) := by
  induction word generalizing left with
  | nil =>
    have he := emit_run «stacks» («stacks» + 1) (by omega) (by omega) left [.sep] (Or.inr rfl)
    simp only [List.length_nil, Nat.zero_add, List.map_nil, List.reverse_nil]
    change run (prepare «stacks») ((«stacks» + 2) + 1) _ = _
    rw [run]
    simpa [prepare, Tape.read, Tape.write, Tape.move] using he
  | cons bit word ih =>
    rw [List.length_cons, show word.length + 1 + «stacks» + 3 =
      (word.length + «stacks» + 3) + 1 by omega, run]
    simpa [prepare, Tape.read, Tape.write, Tape.move, List.reverse_cons,
      List.append_assoc] using ih (.bit bit :: left)


def inputCells : List Bool → List Symbol
  | [] => [.blank]
  | bit :: word => .bit bit :: word.map Symbol.bit

theorem startup_run («stacks» fuel : Nat) (word : List Bool) :
    runInput (prepare «stacks») (fuel + 2) word =
      run (prepare «stacks») fuel
        ⟨⟨«stacks» + 2, by change _ < «stacks» + 4 + 1; omega⟩,
          ⟨[.sep], inputCells word⟩⟩ := by
  cases word <;> simp [runInput, initial, Tape.ofInput, run, prepare, Tape.read,
    Tape.write, Tape.move, inputCells]

theorem scan_blank_run («stacks» : Nat) (left : List Symbol) :
    run (prepare «stacks») («stacks» + 3)
      ⟨⟨«stacks» + 2, by change _ < «stacks» + 4 + 1; omega⟩, ⟨left, [.blank]⟩⟩ =
      some (true, ⟨List.replicate «stacks» .sep ++ left, [.sep]⟩) := by
  have he := emit_run «stacks» («stacks» + 1) (by omega) (by omega) left [.sep] (Or.inr rfl)
  rw [run]
  simpa [prepare, Tape.read, Tape.write, Tape.move] using he

theorem prepare_run («stacks» : Nat) (word : List Bool) :
    runInput (prepare «stacks») (word.length + «stacks» + 5) word =
      some (true, ⟨List.replicate «stacks» .sep ++ (word.map Symbol.bit).reverse ++ [.sep],
        [.sep]⟩) := by
  rw [show word.length + «stacks» + 5 = (word.length + «stacks» + 3) + 2 by omega,
    startup_run]
  cases word with
  | nil => simpa [inputCells] using scan_blank_run «stacks» [.sep]
  | cons bit word => exact scan_run «stacks» (bit :: word) [.sep]

def initMachine («stacks» : Nat) : Machine := sequenceMachine (prepare «stacks») rewindMachine

def initBudget («stacks» inputLength : Nat) : Nat := 2 * inputLength + 2 * «stacks» + 9

/-- Canonical encoding: leading separator, register zero containing the input,
then one separator for each remaining empty register and the final boundary. -/
def initialTape («stacks» : Nat) (word : List Bool) : Tape :=
  ⟨[.blank], .sep :: (word.map Symbol.bit ++ List.replicate («stacks» + 1) .sep)⟩

theorem initMachine_run («stacks» : Nat) (word : List Bool) :
    runInput (initMachine «stacks») (initBudget «stacks» word.length) word =
      some (true, initialTape «stacks» word) := by
  let left := List.replicate «stacks» Symbol.sep ++ (word.map Symbol.bit).reverse ++ [.sep]
  have hn : ∀ a ∈ left, a ≠ .blank := by
    intro a ha
    simp only [left, List.mem_append, List.mem_replicate, List.mem_reverse,
      List.mem_map, List.mem_singleton] at ha
    rcases ha with (⟨_, rfl⟩ | ⟨b, _, rfl⟩) | rfl <;> simp
  have hr := rewind_run left .sep [] (by simp) hn
  have hlen : left.length = «stacks» + word.length + 1 := by simp [left, Nat.add_assoc]
  have heq : left.reverse ++ [.sep] =
      .sep :: (word.map Symbol.bit ++ List.replicate («stacks» + 1) .sep) := by
    simp [left, List.reverse_append, List.append_assoc, List.replicate_succ']
  rw [hlen, heq] at hr
  have hseq := sequence_run (prepare «stacks») rewindMachine
    (word.length + «stacks» + 5) («stacks» + word.length + 1 + 3)
    (initial (prepare «stacks») word) ⟨left, [.sep]⟩ (true, initialTape «stacks» word)
    (prepare_run «stacks» word) (by simp) hr
  have htime : word.length + «stacks» + 5 + («stacks» + word.length + 1 + 3) =
      initBudget «stacks» word.length := by simp only [initBudget]; omega
  simpa only [htime, runInput, initial, initMachine, sequenceMachine] using hseq

theorem initMachine_correct («stacks» : Nat) (word : List Bool) :
    ∃ out, runInput (initMachine «stacks») (initBudget «stacks» word.length) word =
      some (true, out) ∧ out.Equivalent (initialTape «stacks» word) :=
  ⟨initialTape «stacks» word, initMachine_run «stacks» word, Tape.Equivalent.refl _⟩

end Complexity.StackInit
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackCompile.lean` (module `CobhamLean.Vendor.Complexity.StackCompile`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackCompile.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Compile a fixed finite Boolean-stack machine into the original single-tape
machine, including input initialization and output extraction. Polynomial
runtime transfer is proved from actual counted simulations and arithmetic bounds.
-/

@[expose] public section

namespace Complexity.StackCompile

open StackCompiler StackSimulation

def compile (S : StackMachine.Machine) : Machine :=
  sequenceMachine (StackInit.initMachine S.stacks) (compiledController S)

def budget (S : StackMachine.Machine) (inputLength fuel : Nat) : Nat :=
  StackInit.initBudget S.stacks inputLength +
    fuel * instructionBudget S (inputLength + fuel)

theorem simulate (S : StackMachine.Machine) (fuel : Nat) (input : Word)
    (result : Bool × StackMachine.Registers S.stacks)
    (hrun : StackMachine.runInput S fuel input = some result) :
    ∃ time tape, time ≤ budget S input.length fuel ∧
      runInput (compile S) time input = some (result.1, tape) ∧
      tape.output = result.2 0 := by
  have hroom : Room (StackMachine.initial S input).registers fuel (input.length + fuel) := by
    intro k
    by_cases hk : k = 0 <;> simp [StackMachine.initial, hk]
  have hi : (StackEncoding.homeTape (StackMachine.initial S input).registers).Equivalent
      (StackInit.initialTape S.stacks input) := by
    rw [StackEncoding.homeTape_initial]
    exact Tape.Equivalent.refl _
  obtain ⟨time, ⟨decision, tape⟩, ht, hr, hp⟩ :=
    controller_simulates S fuel (StackMachine.initial S input) result hrun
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

theorem instructionBudget_mono (S : StackMachine.Machine) {n m : Nat} (h : n ≤ m) :
    instructionBudget S n ≤ instructionBudget S m := by
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 4
    (Nat.add_le_add_right (Nat.mul_le_mul_left (S.stacks + 1) (Nat.add_le_add_right h 1)) 1)) 13

theorem budget_mono (S : StackMachine.Machine) (n : Nat) {fuel bound : Nat}
    (h : fuel ≤ bound) : budget S n fuel ≤ budget S n bound := by
  exact Nat.add_le_add_left
    (Nat.mul_le_mul h (instructionBudget_mono S (Nat.add_le_add_left h n))) _

theorem polynomialBound_budget (S : StackMachine.Machine) (bound : Nat → Nat)
    (hbound : PolynomialBound bound) : PolynomialBound (fun n => budget S n (bound n)) := by
  have hinit := ((PolynomialBound.constant 2).mul PolynomialBound.identity).add
    (PolynomialBound.constant (2 * S.stacks))
  have hinit' := hinit.add (PolynomialBound.constant 9)
  have hcap := (PolynomialBound.identity.add hbound).add (PolynomialBound.constant 1)
  have hins := ((PolynomialBound.constant 4).mul
    (((PolynomialBound.constant (S.stacks + 1)).mul hcap).add (PolynomialBound.constant 1))).add
    (PolynomialBound.constant 13)
  exact hinit'.add (hbound.mul hins)

/-- A proved bounded stack algorithm gives a polynomial-time transducer on the
original machine model. The computed output is read from physical tape cells. -/
theorem polyTime_of_stack (S : StackMachine.Machine) (bound : Nat → Nat)
    (hbound : PolynomialBound bound) {f : Word → Word}
    (hS : ∀ input, ∃ time registers, time ≤ bound input.length ∧
      StackMachine.runInput S time input = some (true, registers) ∧ registers 0 = f input) :
    PolyTime f := by
  obtain ⟨c, k, hpoly⟩ := polynomialBound_budget S bound hbound
  refine ⟨compile S, c, k, ?_⟩
  intro input
  obtain ⟨time, registers, ht, hr, ho⟩ := hS input
  obtain ⟨targetTime, tape, htarget, hrun, hout⟩ := simulate S time input (true, registers) hr
  exact ⟨targetTime, tape,
    Nat.le_trans htarget (Nat.le_trans (budget_mono S input.length ht) (hpoly input.length)),
    hrun, hout.trans ho⟩

/-- Total bounded stack computations, with either decision, compile to total
polynomial-time machines. -/
theorem polynomialTimeMachine_of_stack (S : StackMachine.Machine) (bound : Nat → Nat)
    (hbound : PolynomialBound bound)
    (hS : ∀ input, ∃ time decision registers, time ≤ bound input.length ∧
      StackMachine.runInput S time input = some (decision, registers)) :
    PolynomialTimeMachine (compile S) := by
  obtain ⟨c, k, hpoly⟩ := polynomialBound_budget S bound hbound
  refine ⟨c, k, ?_⟩
  intro input
  obtain ⟨time, decision, registers, ht, hr⟩ := hS input
  obtain ⟨targetTime, tape, htarget, hrun, _⟩ := simulate S time input (decision, registers) hr
  exact ⟨targetTime, decision, tape,
    Nat.le_trans htarget (Nat.le_trans (budget_mono S input.length ht) (hpoly input.length)), hrun⟩

/-- Acceptance is reflected as well as preserved for a total stack algorithm.
The reverse implication uses determinism of the original machine. -/
theorem accepts_iff (S : StackMachine.Machine) (input : Word)
    (htotal : ∃ time decision registers,
      StackMachine.runInput S time input = some (decision, registers)) :
    Accepts (compile S) input ↔
      ∃ time registers, StackMachine.runInput S time input = some (true, registers) := by
  constructor
  · intro ⟨targetTime, targetTape, htarget⟩
    obtain ⟨time, decision, registers, hr⟩ := htotal
    obtain ⟨t, tape, _, ht, _⟩ := simulate S time input (decision, registers) hr
    have heq := run_deterministic (compile S) (initial (compile S) input) htarget ht
    have hb : decision = true := (congrArg Prod.fst heq).symm
    subst decision
    exact ⟨time, registers, hr⟩
  · intro ⟨time, registers, hr⟩
    obtain ⟨t, tape, _, ht, _⟩ := simulate S time input (true, registers) hr
    exact ⟨t, tape, ht⟩

end Complexity.StackCompile
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Composition.lean` (module `CobhamLean.Vendor.Complexity.Composition`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Composition.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Composition starts from two arbitrary tape transducers. Their outputs may have
unrelated work data nearby. The intermediate stack computation explicitly
extracts the contiguous binary result and empties its work registers before
starting the second simulation.
-/

@[expose] public section

namespace Complexity

set_option backward.isDefEq.respectTransparency false

/-- A polynomial bound on the three-stack implementation of two sequential tape
computations, after bounding the intermediate word by the first run's space. -/
def compositionBound (c k d l : Nat) (n : Nat) : Nat :=
  72 * (n + powerBound c k n + powerBound d l (n + 2 * powerBound c k n) + 1)

theorem polynomialBound_compositionBound (c k d l : Nat) :
    PolynomialBound (compositionBound c k d l) := by
  have hf := PolynomialBound.power c k
  have hmiddle := PolynomialBound.identity.add ((PolynomialBound.constant 2).mul hf)
  have hg := (PolynomialBound.power d l).comp hmiddle
  exact (PolynomialBound.constant 72).mul
    (((PolynomialBound.identity.add hf).add hg).add (PolynomialBound.constant 1))

/-- The intermediate machine here is fully compiled to a finite Boolean-stack
controller. Its time is counted primitive instructions, and every work register
is empty when a normalized simulated transducer returns. -/
theorem polyTime_composition_stack {f g : Word → Word} (hf : PolyTime f) (hg : PolyTime g) :
    ∃ S : StackMachine.Machine, ∃ bound : Nat → Nat,
      PolynomialBound bound ∧ ∀ input,
        ∃ time registers,
          time ≤ bound input.length ∧
          StackMachine.runInput S time input = some (true, registers) ∧
          registers 0 = g (f input) := by
  obtain ⟨first, c, k, hf⟩ := hf
  obtain ⟨second, d, l, hg⟩ := hg
  refine ⟨TapeToStacks.compositionMachine first second, compositionBound c k d l,
    polynomialBound_compositionBound c k d l, ?_⟩
  intro input
  obtain ⟨t, middle, ht, hfirst, hmiddle⟩ := hf input
  obtain ⟨s, out, hs, hsecond, hout⟩ := hg middle.output
  obtain ⟨time, htime, hrun⟩ :=
    TapeToStacks.run_compositionMachine first second t s input middle out hfirst hsecond
  have hlength := runInput_output_length_le first t input (true, middle) hfirst
  simp only at hlength
  have hmiddleBound : middle.output.length ≤ input.length + 2 * powerBound c k input.length := by omega
  have hs' := Nat.le_trans hs (powerBound_mono d l hmiddleBound)
  refine ⟨time, TapeToStacks.regs out.output [] [], ?_, hrun, ?_⟩
  · unfold compositionBound
    omega
  · simpa only [TapeToStacks.regs_zero, hmiddle] using hout

/-- Polynomial-time transducers are closed under composition. This includes the
actual tape cleanup needed between machines with arbitrary final work data. -/
theorem polyTime_comp {f g : Word → Word} (hg : PolyTime g) (hf : PolyTime f) :
    PolyTime (fun input => g (f input)) := by
  obtain ⟨S, bound, hbound, hS⟩ := polyTime_composition_stack hf hg
  exact StackCompile.polyTime_of_stack S bound hbound hS

theorem PolyTime.comp {f g : Word → Word} (hg : PolyTime g) (hf : PolyTime f) :
    PolyTime (g ∘ f) := polyTime_comp (f := f) (g := g) hg hf

end Complexity
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/SAT.lean` (module `CobhamLean.Vendor.Complexity.SAT`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/SAT.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Boolean satisfiability with a concrete, prefix-free binary representation.

List lengths and variable indices use unary numerals.  This module establishes
semantic and serialization facts only; it asserts no machine running-time bound.
3-CNF means that each clause has at most three literals, including empty clauses.
-/

@[expose] public section

namespace Complexity.SAT

/-- Binary words (the same type as `Complexity.Word`). -/
abbrev Word := List Bool

/-- A truth assignment to the variables `x 0, x 1, x 2, …`. -/
abbrev Assignment := Nat → Bool

/-- The literal `x var` if `positive`, and its negation `¬ x var` otherwise. -/
structure Literal where
  var : Nat
  positive : Bool
deriving DecidableEq, Repr

/-- A clause: the disjunction of its literals. -/
abbrev Clause := List Literal

/-- A CNF formula: the conjunction of its clauses. -/
abbrev CNF := List Clause

/-- The truth value of a literal under `a`. -/
def evalLiteral (a : Assignment) (l : Literal) : Bool :=
  if l.positive then a l.var else !(a l.var)

/-- The truth value of a clause (the empty clause is false). -/
def evalClause (a : Assignment) (c : Clause) : Bool :=
  c.any (evalLiteral a)

/-- The truth value of a formula (the empty formula is true). -/
def evalCNF (a : Assignment) (f : CNF) : Bool :=
  f.all (evalClause a)

/-- Some assignment makes `f` true. -/
def Satisfiable (f : CNF) : Prop :=
  ∃ a, evalCNF a f = true

/-- Every clause of `f` has at most three literals. -/
def IsThreeCNF (f : CNF) : Prop :=
  ∀ c ∈ f, c.length ≤ 3

/-- One more than the greatest occurring variable; zero for the empty clause. -/
def clauseBound : Clause → Nat
  | [] => 0
  | l :: c => max (l.var + 1) (clauseBound c)

/-- Every variable occurring in the formula is strictly below this bound. -/
def variableBound : CNF → Nat
  | [] => 0
  | c :: f => max (clauseBound c) (variableBound f)

theorem literal_lt_clauseBound {c : Clause} {l : Literal} (h : l ∈ c) :
    l.var < clauseBound c := by
  revert h
  induction c with
  | nil => simp
  | cons a c ih =>
      intro h
      rcases List.mem_cons.mp h with h | h
      · subst l
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self a.var) (Nat.le_max_left ..)
      · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right ..)

theorem clauseBound_le_variableBound {f : CNF} {c : Clause} (h : c ∈ f) :
    clauseBound c ≤ variableBound f := by
  revert h
  induction f with
  | nil => simp
  | cons a f ih =>
      intro h
      rcases List.mem_cons.mp h with h | h
      · subst c
        exact Nat.le_max_left ..
      · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

theorem literal_lt_variableBound {f : CNF} {c : Clause} {l : Literal}
    (hc : c ∈ f) (hl : l ∈ c) : l.var < variableBound f :=
  Nat.lt_of_lt_of_le (literal_lt_clauseBound hl) (clauseBound_le_variableBound hc)

@[simp] theorem evalLiteral_positive (a : Assignment) (v : Nat) :
    evalLiteral a ⟨v, true⟩ = a v := rfl

@[simp] theorem evalLiteral_negative (a : Assignment) (v : Nat) :
    evalLiteral a ⟨v, false⟩ = !(a v) := rfl

@[simp] theorem evalClause_nil (a : Assignment) : evalClause a [] = false := rfl

@[simp] theorem evalClause_cons (a : Assignment) (l : Literal) (c : Clause) :
    evalClause a (l :: c) = (evalLiteral a l || evalClause a c) := rfl

@[simp] theorem evalCNF_nil (a : Assignment) : evalCNF a [] = true := rfl

@[simp] theorem evalCNF_cons (a : Assignment) (c : Clause) (f : CNF) :
    evalCNF a (c :: f) = (evalClause a c && evalCNF a f) := rfl

theorem evalClause_append (a : Assignment) (c d : Clause) :
    evalClause a (c ++ d) = (evalClause a c || evalClause a d) := by
  simp [evalClause, List.any_append]

theorem evalCNF_append (a : Assignment) (f g : CNF) :
    evalCNF a (f ++ g) = (evalCNF a f && evalCNF a g) := by
  simp [evalCNF, List.all_append]

@[simp] theorem satisfiable_empty : Satisfiable [] :=
  ⟨fun _ => false, rfl⟩

theorem not_satisfiable_empty_clause (f : CNF) : ¬ Satisfiable ([] :: f) := by
  intro ⟨a, h⟩
  simp at h

/-- A parser reads a value from the front of a word and returns it together with
the rest of the word, or fails. -/
abbrev Parser (α : Type) := Word → Option (α × Word)

/-- The unary code of `n`: `n` ones followed by a zero. -/
def writeNat : Nat → Word
  | 0 => [false]
  | n + 1 => true :: writeNat n

/-- Parse a unary code, as written by `writeNat`. -/
def readNat : Parser Nat
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => do
      let (n, tail) ← readNat rest
      pure (n + 1, tail)

@[simp] theorem readNat_writeNat (n : Nat) (rest : Word) :
    readNat (writeNat n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [writeNat, readNat, ih]

/-- Concatenate the codes of the elements of a list. -/
def writeValues {α : Type} (enc : α → Word) : List α → Word
  | [] => []
  | x :: xs => enc x ++ writeValues enc xs

/-- Parse exactly `n` values one after the other. -/
def readMany {α : Type} (parse : Parser α) : Nat → Parser (List α)
  | 0, rest => some ([], rest)
  | n + 1, input => do
      let (x, rest) ← parse input
      let (xs, tail) ← readMany parse n rest
      pure (x :: xs, tail)

theorem readMany_writeValues {α : Type} (parse : Parser α) (enc : α → Word)
    (h : ∀ x rest, parse (enc x ++ rest) = some (x, rest))
    (xs : List α) (rest : Word) :
    readMany parse xs.length (writeValues enc xs ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [writeValues, readMany, List.append_assoc, h, ih]

/-- The code of a list: its length in unary, then the codes of its elements. -/
def writeList {α : Type} (enc : α → Word) (xs : List α) : Word :=
  writeNat xs.length ++ writeValues enc xs

/-- Parse a list, as written by `writeList`. -/
def readList {α : Type} (parse : Parser α) : Parser (List α) := fun input => do
  let (n, rest) ← readNat input
  readMany parse n rest

theorem readList_writeList {α : Type} (parse : Parser α) (enc : α → Word)
    (h : ∀ x rest, parse (enc x ++ rest) = some (x, rest))
    (xs : List α) (rest : Word) :
    readList parse (writeList enc xs ++ rest) = some (xs, rest) := by
  simp [readList, writeList, List.append_assoc, readMany_writeValues parse enc h]

/-- The code of a literal: its sign bit (`true` if positive), then its index in unary. -/
def encodeLiteral (l : Literal) : Word :=
  l.positive :: writeNat l.var

/-- Parse a literal, as written by `encodeLiteral`. -/
def readLiteral : Parser Literal
  | [] => none
  | sign :: rest => do
      let (v, tail) ← readNat rest
      pure (⟨v, sign⟩, tail)

@[simp] theorem readLiteral_encodeLiteral (l : Literal) (rest : Word) :
    readLiteral (encodeLiteral l ++ rest) = some (l, rest) := by
  cases l
  simp [encodeLiteral, readLiteral]

/-- The code of a clause: the list of its literals. -/
def encodeClause : Clause → Word := writeList encodeLiteral

/-- Parse a clause, as written by `encodeClause`. -/
def readClause : Parser Clause := readList readLiteral

@[simp] theorem readClause_encodeClause (c : Clause) (rest : Word) :
    readClause (encodeClause c ++ rest) = some (c, rest) :=
  readList_writeList readLiteral encodeLiteral readLiteral_encodeLiteral c rest

/-- The code of a CNF formula: the list of its clauses. -/
def encode : CNF → Word := writeList encodeClause

/-- Parse a formula, as written by `encode`. -/
def readCNF : Parser CNF := readList readClause

@[simp] theorem readCNF_encode (f : CNF) (rest : Word) :
    readCNF (encode f ++ rest) = some (f, rest) :=
  readList_writeList readClause encodeClause readClause_encodeClause f rest

/-- Decode a whole word as a formula: `none` unless the word is exactly the code
`encode f` of a formula `f`, in which case the result is `some f`. -/
def decode (input : Word) : Option CNF :=
  match readCNF input with
  | some (f, []) => some f
  | _ => none

@[simp] theorem decode_encode (f : CNF) : decode (encode f) = some f := by
  have h := readCNF_encode f []
  simp only [List.append_nil] at h
  simp [decode, h]

theorem encode_injective (f g : CNF) (h : encode f = encode g) : f = g := by
  have h' := congrArg decode h
  simpa using h'

theorem encode_prefix_free {f g : CNF} {rest : Word}
    (h : encode f ++ rest = encode g) : f = g ∧ rest = [] := by
  have hf := readCNF_encode f rest
  have hg := readCNF_encode g []
  simp only [List.append_nil] at hg
  rw [h, hg] at hf
  have hp : (g, ([] : Word)) = (f, rest) := Option.some.inj hf
  exact ⟨(congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm⟩

/-- SAT: the words `encode f` with `f` satisfiable (no other word is in SAT). -/
def SAT (input : Word) : Prop :=
  ∃ f, encode f = input ∧ Satisfiable f

/-- 3-SAT: the words `encode f` with `f` satisfiable and `IsThreeCNF f`. -/
def ThreeSAT (input : Word) : Prop :=
  ∃ f, encode f = input ∧ IsThreeCNF f ∧ Satisfiable f

@[simp] theorem SAT_encode_iff (f : CNF) : SAT (encode f) ↔ Satisfiable f := by
  constructor
  · rintro ⟨g, hg, hs⟩
    rwa [encode_injective g f hg] at hs
  · exact fun hs => ⟨f, rfl, hs⟩

@[simp] theorem ThreeSAT_encode_iff (f : CNF) :
    ThreeSAT (encode f) ↔ IsThreeCNF f ∧ Satisfiable f := by
  constructor
  · rintro ⟨g, hg, h3, hs⟩
    rw [encode_injective g f hg] at h3 hs
    exact ⟨h3, hs⟩
  · exact fun ⟨h3, hs⟩ => ⟨f, rfl, h3, hs⟩

theorem not_SAT_of_decode_none {input : Word} (h : decode input = none) :
    ¬ SAT input := by
  rintro ⟨f, rfl, _⟩
  simp at h

theorem not_ThreeSAT_of_decode_none {input : Word} (h : decode input = none) :
    ¬ ThreeSAT input := by
  rintro ⟨f, rfl, _⟩
  simp at h

theorem ThreeSAT_implies_SAT {input : Word} (h : ThreeSAT input) : SAT input := by
  obtain ⟨f, hf, _, hs⟩ := h
  exact ⟨f, hf, hs⟩

/-- A successful unary parser determines exactly the consumed prefix. -/
theorem readNat_eq_some {input : Word} {n : Nat} {rest : Word}
    (h : readNat input = some (n, rest)) : input = writeNat n ++ rest := by
  induction input generalizing n with
  | nil => simp [readNat] at h
  | cons bit input ih =>
    cases bit with
    | false =>
      simp only [readNat, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    | true =>
      cases hp : readNat input with
      | none => simp [readNat, hp] at h
      | some pair =>
        rcases pair with ⟨m, tail⟩
        simp [readNat, hp] at h
        rcases h with ⟨rfl, rfl⟩
        simp [writeNat, ih hp]

theorem readLiteral_eq_some {input : Word} {l : Literal} {rest : Word}
    (h : readLiteral input = some (l, rest)) : input = encodeLiteral l ++ rest := by
  cases input with
  | nil => simp [readLiteral] at h
  | cons bit input =>
    cases hp : readNat input with
    | none => simp [readLiteral, hp] at h
    | some pair =>
      rcases pair with ⟨n, tail⟩
      simp [readLiteral, hp] at h
      rcases h with ⟨rfl, rfl⟩
      simp [encodeLiteral, readNat_eq_some hp]

theorem readMany_eq_some {α : Type} (parse : Parser α) (enc : α → Word)
    (hparse : ∀ {input x rest}, parse input = some (x, rest) → input = enc x ++ rest)
    {n : Nat} {input : Word} {xs : List α} {rest : Word}
    (h : readMany parse n input = some (xs, rest)) :
    xs.length = n ∧ input = writeValues enc xs ++ rest := by
  induction n generalizing input xs with
  | zero =>
    simp only [readMany, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [writeValues]
  | succ n ih =>
    cases hp : parse input with
    | none => simp [readMany, hp] at h
    | some pair =>
      rcases pair with ⟨x, tail⟩
      cases ht : readMany parse n tail with
      | none => simp [readMany, hp, ht] at h
      | some pair =>
        rcases pair with ⟨ys, tail'⟩
        simp [readMany, hp, ht] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hlen, htail⟩ := ih ht
        constructor
        · simp [hlen]
        · rw [hparse hp, htail]
          simp [writeValues, List.append_assoc]

theorem readList_eq_some {α : Type} (parse : Parser α) (enc : α → Word)
    (hparse : ∀ {input x rest}, parse input = some (x, rest) → input = enc x ++ rest)
    {input : Word} {xs : List α} {rest : Word}
    (h : readList parse input = some (xs, rest)) : input = writeList enc xs ++ rest := by
  cases hp : readNat input with
  | none => simp [readList, hp] at h
  | some pair =>
    rcases pair with ⟨n, tail⟩
    simp [readList, hp] at h
    obtain ⟨hlen, htail⟩ := readMany_eq_some parse enc hparse h
    rw [readNat_eq_some hp, htail]
    simp [writeList, hlen, List.append_assoc]

theorem readClause_eq_some {input : Word} {c : Clause} {rest : Word}
    (h : readClause input = some (c, rest)) : input = encodeClause c ++ rest :=
  readList_eq_some readLiteral encodeLiteral readLiteral_eq_some h

theorem readCNF_eq_some {input : Word} {f : CNF} {rest : Word}
    (h : readCNF input = some (f, rest)) : input = encode f ++ rest :=
  readList_eq_some readClause encodeClause readClause_eq_some h

/-- Every accepted word is the unique canonical encoding of its decoded formula. -/
theorem decode_eq_some_iff (input : Word) (f : CNF) :
    decode input = some f ↔ input = encode f := by
  constructor
  · intro h
    cases hp : readCNF input with
    | none => simp [decode, hp] at h
    | some pair =>
      rcases pair with ⟨g, tail⟩
      cases tail with
      | nil =>
        have hg : g = f := by simpa [decode, hp] using h
        subst g
        simpa using readCNF_eq_some hp
      | cons bit tail => simp [decode, hp] at h
  · rintro rfl
    exact decode_encode f

/-- Membership in SAT, read through the parser `decode`. -/
theorem SAT_iff_decode (input : Word) :
    SAT input ↔ ∃ f, decode input = some f ∧ Satisfiable f := by
  constructor
  · rintro ⟨f, rfl, hs⟩
    exact ⟨f, decode_encode f, hs⟩
  · rintro ⟨f, hf, hs⟩
    exact ⟨f, ((decode_eq_some_iff input f).mp hf).symm, hs⟩

/-- Membership in 3-SAT, read through the parser `decode`. -/
theorem ThreeSAT_iff_decode (input : Word) :
    ThreeSAT input ↔ ∃ f, decode input = some f ∧ IsThreeCNF f ∧ Satisfiable f := by
  constructor
  · rintro ⟨f, rfl, h3, hs⟩
    exact ⟨f, decode_encode f, h3, hs⟩
  · rintro ⟨f, hf, h3, hs⟩
    exact ⟨f, ((decode_eq_some_iff input f).mp hf).symm, h3, hs⟩

end Complexity.SAT
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/ThreeSAT.lean` (module `CobhamLean.Vendor.Complexity.ThreeSAT`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/ThreeSAT.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# A fresh-variable reduction from CNF satisfiability to 3-CNF satisfiability

Here “3-CNF” means that each clause has at most three literals.  A clause
`a ∨ b ∨ r` is replaced by `(a ∨ b ∨ z) ∧ (¬z ∨ r)`, with a new variable `z`.
Fresh variables are allocated explicitly above all variables in the input.

The results in this file concern semantics and output size.  They do not, by
themselves, assert a running-time bound in a machine model.
-/

@[expose] public section

namespace Complexity.ThreeSAT

open Complexity.SAT

def pos (n : Nat) : Literal := ⟨n, true⟩
def neg (n : Nat) : Literal := ⟨n, false⟩

@[simp] theorem eval_pos (a : Assignment) (n : Nat) :
    evalLiteral a (pos n) = a n := by simp [pos, evalLiteral]

@[simp] theorem eval_neg (a : Assignment) (n : Nat) :
    evalLiteral a (neg n) = !(a n) := by simp [neg, evalLiteral]

def ClauseBelow (n : Nat) (c : Clause) : Prop := ∀ l ∈ c, l.var < n
def CNFBelow (n : Nat) (f : CNF) : Prop := ∀ c ∈ f, ClauseBelow n c
def AgreesBelow (n : Nat) (a b : Assignment) : Prop := ∀ i, i < n → a i = b i

theorem evalClause_agrees {n : Nat} {a b : Assignment} {c : Clause}
    (hc : ClauseBelow n c) (hab : AgreesBelow n a b) :
    evalClause a c = evalClause b c := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
    have hl := hc l (by simp)
    have hr : ClauseBelow n rest := by
      intro x hx
      exact hc x (by simp [hx])
    have heq : evalLiteral a l = evalLiteral b l := by
      simp [evalLiteral, hab l.var hl]
    simp only [evalClause_cons, heq, ih hr]

theorem evalCNF_agrees {n : Nat} {a b : Assignment} {f : CNF}
    (hf : CNFBelow n f) (hab : AgreesBelow n a b) :
    evalCNF a f = evalCNF b f := by
  induction f with
  | nil => rfl
  | cons c rest ih =>
    have hc := hf c (by simp)
    have hr : CNFBelow n rest := by
      intro d hd
      exact hf d (by simp [hd])
    simp only [evalCNF_cons, evalClause_agrees hc hab, ih hr]

/-- Splitting allocates one new variable at each recursive step. -/
def splitClause (n : Nat) (c : Clause) : CNF :=
  match c with
  | [] => [[]]
  | [a] => [[a]]
  | a :: b :: rest => [a, b, pos n] :: splitClause (n + 1) (neg n :: rest)
termination_by c.length

theorem splitClause_three (n : Nat) (c : Clause) :
    IsThreeCNF (splitClause n c) := by
  cases c with
  | nil => simp [splitClause, IsThreeCNF]
  | cons a tail =>
    cases tail with
    | nil => simp [splitClause, IsThreeCNF]
    | cons b rest =>
      have ih := splitClause_three (n + 1) (neg n :: rest)
      simpa [splitClause, IsThreeCNF] using ih
termination_by c.length

/-- Every satisfying assignment of the output also satisfies the input clause. -/
theorem splitClause_sound (n : Nat) (c : Clause) (a : Assignment)
    (h : evalCNF a (splitClause n c) = true) : evalClause a c = true := by
  cases c with
  | nil => simp [splitClause, evalCNF] at h
  | cons l tail =>
    cases tail with
    | nil => simpa [splitClause, evalCNF] using h
    | cons m rest =>
      have hparts : evalClause a [l, m, pos n] = true ∧
          evalCNF a (splitClause (n + 1) (neg n :: rest)) = true := by
        simpa [splitClause, evalCNF, Bool.and_eq_true] using h
      have hrest := splitClause_sound (n + 1) (neg n :: rest) a hparts.2
      simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false,
        eval_pos, eval_neg] at hparts hrest ⊢
      cases h₁ : evalLiteral a l <;> cases h₂ : evalLiteral a m <;>
        cases h₃ : a n <;> cases h₄ : rest.any (evalLiteral a) <;> simp_all
termination_by c.length

/-- Splitting only uses input variables and variables below the allocated bound. -/
theorem splitClause_below (n : Nat) (c : Clause) (hc : ClauseBelow n c) :
    CNFBelow (n + c.length + 1) (splitClause n c) := by
  cases c with
  | nil => simp [splitClause, CNFBelow, ClauseBelow]
  | cons l tail =>
    cases tail with
    | nil =>
      have hl := hc l (by simp)
      simp [splitClause, CNFBelow, ClauseBelow]
      omega
    | cons m rest =>
      have hl : l.var < n := hc l (by simp)
      have hm : m.var < n := hc m (by simp)
      have hr : ClauseBelow n rest := by
        intro x hx
        exact hc x (by simp [hx])
      have hnext : ClauseBelow (n + 1) (neg n :: rest) := by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp [neg]
        · have := hr x hx; omega
      have ih := splitClause_below (n + 1) (neg n :: rest) hnext
      intro d hd
      simp only [splitClause, List.mem_cons] at hd
      rcases hd with rfl | hd
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp [pos] <;> omega
      · have hh := ih d hd
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
termination_by c.length

/-- A satisfying assignment extends to the freshly introduced variables. -/
theorem splitClause_complete (n : Nat) (c : Clause) (a : Assignment)
    (hc : ClauseBelow n c) (ha : evalClause a c = true) :
    ∃ b, AgreesBelow n a b ∧ evalCNF b (splitClause n c) = true := by
  cases c with
  | nil => simp [evalClause] at ha
  | cons l tail =>
    cases tail with
    | nil =>
      exact ⟨a, by intro i hi; rfl, by simpa [splitClause, evalCNF] using ha⟩
    | cons m rest =>
      have hl : l.var < n := hc l (by simp)
      have hm : m.var < n := hc m (by simp)
      have hr : ClauseBelow n rest := by
        intro x hx
        exact hc x (by simp [hx])
      let a' : Assignment := fun i => if i = n then evalClause a rest else a i
      have hagree : AgreesBelow n a a' := by
        intro i hi
        simp [a', Nat.ne_of_lt hi]
      have hat : a' n = evalClause a rest := by simp [a']
      have heq : evalClause a' rest = evalClause a rest :=
        (evalClause_agrees hr hagree).symm
      have hnext : ClauseBelow (n + 1) (neg n :: rest) := by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp [neg]
        · have := hr x hx; omega
      have hsat : evalClause a' (neg n :: rest) = true := by
        simp only [evalClause_cons, eval_neg]
        rw [hat, heq]
        cases evalClause a rest <;> rfl
      obtain ⟨b, hb, hbsat⟩ := splitClause_complete (n + 1) (neg n :: rest) a' hnext hsat
      have hab : AgreesBelow n a b := by
        intro i hi
        exact (hagree i hi).trans (hb i (by omega))
      refine ⟨b, hab, ?_⟩
      have hleft : evalLiteral b l = evalLiteral a l := by
        simp [evalLiteral, ← hab l.var hl]
      have hmiddle : evalLiteral b m = evalLiteral a m := by
        simp [evalLiteral, ← hab m.var hm]
      have hfresh : b n = evalClause a rest := (hb n (by omega)).symm.trans hat
      have hhead : evalClause b [l, m, pos n] = true := by
        simpa [evalClause, hleft, hmiddle, hfresh] using ha
      simpa [splitClause, evalCNF, Bool.and_eq_true] using And.intro hhead hbsat
termination_by c.length

theorem splitClause_length (n : Nat) (c : Clause) :
    (splitClause n c).length ≤ c.length + 1 := by
  cases c with
  | nil => simp [splitClause]
  | cons a tail =>
    cases tail with
    | nil => simp [splitClause]
    | cons b rest =>
      have ih := splitClause_length (n + 1) (neg n :: rest)
      simp only [splitClause, List.length_cons] at ih ⊢
      omega
termination_by c.length

/-- One unit per clause plus one per literal; used to allocate disjoint intervals. -/
def formulaSize : CNF → Nat
  | [] => 0
  | c :: rest => c.length + 1 + formulaSize rest

/-- Translate clauses in order, reserving a fresh interval for each clause. -/
def splitCNF (n : Nat) : CNF → CNF
  | [] => []
  | c :: rest => splitClause n c ++ splitCNF (n + c.length + 1) rest

theorem splitCNF_three (n : Nat) (f : CNF) : IsThreeCNF (splitCNF n f) := by
  induction f generalizing n with
  | nil => simp [splitCNF, IsThreeCNF]
  | cons c rest ih =>
    intro d hd
    simp only [splitCNF, List.mem_append] at hd
    rcases hd with hd | hd
    · exact splitClause_three n c d hd
    · exact ih (n + c.length + 1) d hd

theorem splitCNF_length (n : Nat) (f : CNF) :
    (splitCNF n f).length ≤ formulaSize f := by
  induction f generalizing n with
  | nil => simp [splitCNF, formulaSize]
  | cons c rest ih =>
    have hc := splitClause_length n c
    have hr := ih (n + c.length + 1)
    simp only [splitCNF, List.length_append, formulaSize]
    omega

theorem splitCNF_sound (n : Nat) (f : CNF) (a : Assignment)
    (h : evalCNF a (splitCNF n f) = true) : evalCNF a f = true := by
  induction f generalizing n with
  | nil => rfl
  | cons c rest ih =>
    have hp : evalCNF a (splitClause n c) = true ∧
        evalCNF a (splitCNF (n + c.length + 1) rest) = true := by
      simpa [splitCNF, evalCNF_append, Bool.and_eq_true] using h
    simp only [evalCNF_cons, Bool.and_eq_true]
    exact ⟨splitClause_sound n c a hp.1, ih _ hp.2⟩

theorem splitCNF_complete (n : Nat) (f : CNF) (a : Assignment)
    (hf : CNFBelow n f) (ha : evalCNF a f = true) :
    ∃ b, AgreesBelow n a b ∧ evalCNF b (splitCNF n f) = true := by
  induction f generalizing n a with
  | nil => exact ⟨a, by intro i hi; rfl, rfl⟩
  | cons c rest ih =>
    have hc : ClauseBelow n c := hf c (by simp)
    have hr : CNFBelow n rest := by
      intro d hd
      exact hf d (by simp [hd])
    have hp : evalClause a c = true ∧ evalCNF a rest = true := by
      simpa only [evalCNF_cons, Bool.and_eq_true] using ha
    obtain ⟨b, hab, hb⟩ := splitClause_complete n c a hc hp.1
    have hrest : evalCNF b rest = true := by
      rw [← evalCNF_agrees hr hab]
      exact hp.2
    have hrnext : CNFBelow (n + c.length + 1) rest := by
      intro d hd l hl
      have := hr d hd l hl
      omega
    obtain ⟨d, hbd, hd⟩ := ih (n + c.length + 1) b hrnext hrest
    refine ⟨d, ?_, ?_⟩
    · intro i hi
      exact (hab i hi).trans (hbd i (by omega))
    · have hhead : evalCNF d (splitClause n c) = true := by
        rw [← evalCNF_agrees (splitClause_below n c hc) hbd]
        exact hb
      simpa [splitCNF, evalCNF_append, Bool.and_eq_true] using And.intro hhead hd

/-- The complete CNF-to-3-CNF transformation starts above every input variable. -/
def toThreeCNF (f : CNF) : CNF := splitCNF (variableBound f) f

theorem input_below_bound (f : CNF) : CNFBelow (variableBound f) f := by
  intro c hc l hl
  exact Nat.lt_of_lt_of_le (literal_lt_clauseBound hl) (clauseBound_le_variableBound hc)

theorem toThreeCNF_three (f : CNF) : IsThreeCNF (toThreeCNF f) :=
  splitCNF_three (variableBound f) f

theorem toThreeCNF_equisatisfiable (f : CNF) :
    Satisfiable (toThreeCNF f) ↔ Satisfiable f := by
  constructor
  · intro ⟨a, ha⟩
    exact ⟨a, splitCNF_sound (variableBound f) f a ha⟩
  · intro ⟨a, ha⟩
    obtain ⟨b, _, hb⟩ := splitCNF_complete (variableBound f) f a (input_below_bound f) ha
    exact ⟨b, hb⟩

/-- The number of output clauses is at most the number of input literals plus clauses. -/
theorem toThreeCNF_length (f : CNF) : (toThreeCNF f).length ≤ formulaSize f :=
  splitCNF_length (variableBound f) f

/-- At most three literals in each output clause gives a linear structural bound. -/
theorem formulaSize_le_of_three (f : CNF) (hf : IsThreeCNF f) :
    formulaSize f ≤ 4 * f.length := by
  induction f with
  | nil => simp [formulaSize]
  | cons c rest ih =>
    have hc := hf c (by simp)
    have hr : IsThreeCNF rest := by
      intro d hd
      exact hf d (by simp [hd])
    have ht := ih hr
    simp only [formulaSize, List.length_cons]
    omega

theorem toThreeCNF_size (f : CNF) : formulaSize (toThreeCNF f) ≤ 4 * formulaSize f := by
  have hshape := formulaSize_le_of_three (toThreeCNF f) (toThreeCNF_three f)
  have hcount := toThreeCNF_length f
  omega

/-- A total map on encoded inputs; malformed inputs map to an unsatisfiable formula. -/
def reduceWord (input : Word) : Word :=
  match decode input with
  | none => encode [[]]
  | some f => encode (toThreeCNF f)

/-- Semantic many-one equivalence, without an unproved running-time assertion. -/
theorem reduceWord_correct (input : Word) :
    SAT input ↔ Complexity.SAT.ThreeSAT (reduceWord input) := by
  cases hd : decode input with
  | none =>
    simp [SAT_iff_decode, hd, reduceWord, Satisfiable, evalCNF, evalClause]
  | some f =>
    simp [SAT_iff_decode, hd, reduceWord, ThreeSAT_encode_iff, toThreeCNF_three,
      toThreeCNF_equisatisfiable]

end Complexity.ThreeSAT
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/SATBounds.lean` (module `CobhamLean.Vendor.Complexity.SATBounds`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/SATBounds.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Encoded sizes for SAT and the 3-CNF transformation

All lengths in the final bounds count bits of the concrete unary-index encoding
from `Complexity.SAT`.  These are output-size results, not machine-time results.
-/

@[expose] public section

namespace Complexity.SATBounds

open Complexity.SAT Complexity.ThreeSAT

@[simp] theorem writeNat_length (n : Nat) : (writeNat n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [writeNat, ih, Nat.add_assoc]

@[simp] theorem encodeLiteral_length (l : Literal) :
    (encodeLiteral l).length = l.var + 2 := by
  simp [encodeLiteral, Nat.add_assoc]

@[simp] theorem encodeClause_nil_length : (encodeClause []).length = 1 := rfl

theorem encodeClause_cons_length (l : Literal) (c : Clause) :
    (encodeClause (l :: c)).length = l.var + 3 + (encodeClause c).length := by
  simp [encodeClause, writeList, writeValues, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]
  omega

@[simp] theorem encode_nil_length : (encode []).length = 1 := rfl

theorem encode_cons_length (c : Clause) (f : CNF) :
    (encode (c :: f)).length = (encodeClause c).length + 1 + (encode f).length := by
  simp [encode, writeList, writeValues, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]
  omega

theorem clauseBound_add_length_le_encodeClause (c : Clause) :
    clauseBound c + c.length + 1 ≤ (encodeClause c).length := by
  induction c with
  | nil => simp [clauseBound]
  | cons l c ih =>
    rw [encodeClause_cons_length]
    simp only [clauseBound, List.length_cons]
    have hm : max (l.var + 1) (clauseBound c) ≤ l.var + 1 + clauseBound c :=
      Nat.max_le.mpr ⟨by omega, by omega⟩
    omega

theorem variableBound_add_formulaSize_le_encode_length (f : CNF) :
    variableBound f + formulaSize f + 1 ≤ (encode f).length := by
  induction f with
  | nil => simp [variableBound, formulaSize]
  | cons c f ih =>
    rw [encode_cons_length]
    simp only [variableBound, formulaSize]
    have hc := clauseBound_add_length_le_encodeClause c
    have hm : max (clauseBound c) (variableBound f) ≤
        clauseBound c + variableBound f := Nat.max_le.mpr ⟨by omega, by omega⟩
    omega

theorem variableBound_le_encode_length (f : CNF) :
    variableBound f ≤ (encode f).length := by
  have := variableBound_add_formulaSize_le_encode_length f
  omega

theorem formulaSize_le_encode_length (f : CNF) :
    formulaSize f ≤ (encode f).length := by
  have := variableBound_add_formulaSize_le_encode_length f
  omega

theorem splitCNF_below (n : Nat) (f : CNF) (hf : CNFBelow n f) :
    CNFBelow (n + formulaSize f) (splitCNF n f) := by
  induction f generalizing n with
  | nil => simp [splitCNF, CNFBelow]
  | cons c rest ih =>
    have hc : ClauseBelow n c := hf c (by simp)
    have hr : CNFBelow (n + c.length + 1) rest := by
      intro d hd l hl
      have := hf d (by simp [hd]) l hl
      omega
    have hhead := splitClause_below n c hc
    have htail := ih (n + c.length + 1) hr
    intro d hd l hl
    simp only [splitCNF, List.mem_append] at hd
    rcases hd with hd | hd
    · have := hhead d hd l hl
      simp only [formulaSize]
      omega
    · have := htail d hd l hl
      simp only [formulaSize]
      omega

theorem encodeClause_length_le (n : Nat) (c : Clause) (hc : ClauseBelow n c) :
    (encodeClause c).length ≤ (n + 2) * c.length + 1 := by
  induction c with
  | nil => simp
  | cons l c ih =>
    have hl : l.var < n := hc l (by simp)
    have hr : ClauseBelow n c := by
      intro x hx
      exact hc x (by simp [hx])
    have ht := ih hr
    rw [encodeClause_cons_length]
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem encode_three_length_le (n : Nat) (f : CNF) (hf : CNFBelow n f)
    (hthree : IsThreeCNF f) :
    (encode f).length ≤ (3 * n + 8) * f.length + 1 := by
  induction f with
  | nil => simp
  | cons c f ih =>
    have hc : ClauseBelow n c := hf c (by simp)
    have hr : CNFBelow n f := by
      intro d hd
      exact hf d (by simp [hd])
    have hc3 : c.length ≤ 3 := hthree c (by simp)
    have hr3 : IsThreeCNF f := by
      intro d hd
      exact hthree d (by simp [hd])
    have ht := ih hr hr3
    have hcl := encodeClause_length_le n c hc
    have hmul := Nat.mul_le_mul_left (n + 2) hc3
    rw [encode_cons_length]
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- A size-sensitive bound before replacing input parameters by bit length. -/
theorem toThreeCNF_encode_length_precise (f : CNF) :
    (encode (toThreeCNF f)).length ≤
      (3 * (variableBound f + formulaSize f) + 8) * formulaSize f + 1 := by
  have hb := splitCNF_below (variableBound f) f (input_below_bound f)
  have hs := encode_three_length_le (variableBound f + formulaSize f)
    (toThreeCNF f) hb (toThreeCNF_three f)
  have hm := Nat.mul_le_mul_left
    (3 * (variableBound f + formulaSize f) + 8) (toThreeCNF_length f)
  omega

/-- Quadratic bit-size bound for canonical formula inputs. -/
theorem toThreeCNF_encode_length (f : CNF) :
    (encode (toThreeCNF f)).length ≤
      (3 * (encode f).length + 8) * (encode f).length + 1 := by
  have hs := toThreeCNF_encode_length_precise f
  have hb := variableBound_add_formulaSize_le_encode_length f
  have hp : 3 * (variableBound f + formulaSize f) + 8 ≤ 3 * (encode f).length + 8 := by
    omega
  have hm := Nat.mul_le_mul hp (formulaSize_le_encode_length f)
  omega

/-- The total encoded reduction has quadratic output length, including malformed inputs. -/
theorem reduceWord_length (input : Word) :
    (reduceWord input).length ≤ (3 * input.length + 8) * input.length + 3 := by
  cases hd : decode input with
  | none =>
    simp [reduceWord, hd, encode, encodeClause, writeList, writeValues, writeNat]
  | some f =>
    have heq := (decode_eq_some_iff input f).mp hd
    have hs := toThreeCNF_encode_length f
    simp only [reduceWord, hd]
    rw [heq]
    omega

end Complexity.SATBounds
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackParse.lean` (module `CobhamLean.Vendor.Complexity.StackParse`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackParse.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
# Unary parsing by a finite Boolean stack program

The only data operations are one-bit pops and pushes.  The destination is
cleared before parsing; a missing false terminator is rejected.  Counts include
the clearing loop, the connecting jump, the terminating pop, and the halt.
-/

@[expose] public section

namespace Complexity.StackParse

open Complexity.StackMachine (Registers branch)
open Complexity.StackProgram Complexity.StackWords

/-- Consume a unary numeral, adding its true bits to the destination. -/
def readUnaryLoop {k : Nat} (src dst : Fin (k + 1)) : Program k (Fin 4) where
  start := 0
  code := fun q => if q = 0 then .pop src 1 2 3
    else if q = 1 then .halt false
    else if q = 2 then .halt true
    else .push dst true 0

/-- Parse a unary natural number into a freshly emptied unary register. -/
def readUnary {k : Nat} (src dst : Fin (k + 1)) : Program k (Sum Bool (Fin 4)) :=
  seq (clear dst) (readUnaryLoop src dst)

def readUnaryEncoding : Encoding (Sum Bool (Fin 4)) :=
  Encoding.bool.sum (Encoding.fin 3)

theorem writeNat_eq (n : Nat) :
    SAT.writeNat n = List.replicate n true ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [SAT.writeNat, List.replicate_succ, ih]

/-- A common execution lemma covers both a terminator and end-of-input. -/
theorem exec_readUnaryLoop {k : Nat} (src dst : Fin (k + 1)) (hne : src ≠ dst)
    (n m : Nat) (success : Bool) (rest : List Bool) (r : Registers k)
    (hs : r src = List.replicate n true ++ (if success then false :: rest else []))
    (hd : r dst = List.replicate m true) :
    Exec (readUnaryLoop src dst) 0 r (2 * n + 2)
      (success, StackMachine.set (StackMachine.set r src (if success then rest else [])) dst
        (List.replicate (n + m) true)) := by
  induction n generalizing r m with
  | zero =>
    have hout : StackMachine.set (StackMachine.set r src (if success then rest else [])) dst
        (List.replicate m true) = StackMachine.set r src (if success then rest else []) := by
      rw [← hd]
      have hr : (StackMachine.set r src (if success then rest else [])) dst = r dst := by
        simp [Ne.symm hne]
      rw [← hr, set_unchanged]
    simp only [Nat.mul_zero, Nat.zero_add, hout]
    cases success with
    | false =>
      apply Exec.next (q' := 1) (r' := StackMachine.set r src [])
      · simp [StackProgram.step, readUnaryLoop, hs, branch]
      · exact .halt (by simp [StackProgram.step, readUnaryLoop])
    | true =>
      apply Exec.next (q' := 2) (r' := StackMachine.set r src rest)
      · simp [StackProgram.step, readUnaryLoop, hs, branch]
      · exact .halt (by simp [StackProgram.step, readUnaryLoop])
  | succ n ih =>
    let tail := List.replicate n true ++ (if success then false :: rest else [])
    let r' := StackMachine.set (StackMachine.set r src tail) dst (List.replicate (m + 1) true)
    have hs' : r' src = tail := by simp [r', hne]
    have hd' : r' dst = List.replicate (m + 1) true := by simp [r']
    have ht := ih (m + 1) r' hs' hd'
    have hpop : StackProgram.step (readUnaryLoop src dst) 0 r =
        .inr (3, StackMachine.set r src tail) := by
      simp [StackProgram.step, readUnaryLoop, hs, List.replicate_succ, branch, tail]
    have hpush : StackProgram.step (readUnaryLoop src dst) 3 (StackMachine.set r src tail) =
        .inr (0, r') := by
      simp [StackProgram.step, readUnaryLoop, r', Ne.symm hne, hd, List.replicate_succ]
    have hout : StackMachine.set (StackMachine.set r' src (if success then rest else [])) dst
        (List.replicate (n + (m + 1)) true) =
        StackMachine.set (StackMachine.set r src (if success then rest else [])) dst
        (List.replicate (n + 1 + m) true) := by
      funext a
      by_cases had : a = dst
      · subst a; simp [Nat.add_comm, Nat.add_left_comm]
      · by_cases has : a = src
        · subst a; simp [had]
        · simp [r', StackMachine.set, had, has]
    have hh := Exec.next hpop (Exec.next hpush ht)
    rw [hout] at hh
    simpa [Nat.mul_add, Nat.add_assoc] using hh

/-- Successful parsing, including all unchanged registers, with an exact cost. -/
theorem exec_readUnary_encoded {k : Nat} (src dst : Fin (k + 1)) (hne : src ≠ dst)
    (n : Nat) (rest : List Bool) (r : Registers k) (hs : r src = SAT.writeNat n ++ rest) :
    Exec (readUnary src dst) (.inl false) r ((r dst).length + 2 * n + 4)
      (true, StackMachine.set (StackMachine.set r src rest) dst (List.replicate n true)) := by
  let r₀ := StackMachine.set r dst []
  have hs₀ : r₀ src = List.replicate n true ++ (if true then false :: rest else []) := by
    simp [r₀, hne, hs, writeNat_eq, List.append_assoc]
  have hloop := exec_readUnaryLoop src dst hne n 0 true rest r₀ hs₀ (by simp [r₀])
  have hh := exec_seq (clear dst) (readUnaryLoop src dst) (exec_clear dst r) hloop
  have hout : StackMachine.set (StackMachine.set r₀ src rest) dst (List.replicate n true) =
      StackMachine.set (StackMachine.set r src rest) dst (List.replicate n true) := by
    funext a
    by_cases had : a = dst
    · subst a; simp
    · by_cases has : a = src
      · subst a; simp [had]
      · simp [r₀, StackMachine.set, had, has]
  have hcost : (r dst).length + 2 + (2 * n + 2) = (r dst).length + 2 * n + 4 := by omega
  rw [hcost] at hh
  simpa [readUnary, hout] using hh

/-- All-true input is malformed and is rejected after consuming every bit. -/
theorem exec_readUnary_malformed {k : Nat} (src dst : Fin (k + 1)) (hne : src ≠ dst)
    (n : Nat) (r : Registers k) (hs : r src = List.replicate n true) :
    Exec (readUnary src dst) (.inl false) r ((r dst).length + 2 * n + 4)
      (false, StackMachine.set (StackMachine.set r src []) dst (List.replicate n true)) := by
  let r₀ := StackMachine.set r dst []
  have hs₀ : r₀ src = List.replicate n true ++ (if false then false :: [] else []) := by
    simp [r₀, hne, hs]
  have hloop := exec_readUnaryLoop src dst hne n 0 false [] r₀ hs₀ (by simp [r₀])
  have hh := exec_seq (clear dst) (readUnaryLoop src dst) (exec_clear dst r) hloop
  have hout : StackMachine.set (StackMachine.set r₀ src []) dst (List.replicate n true) =
      StackMachine.set (StackMachine.set r src []) dst (List.replicate n true) := by
    funext a
    by_cases had : a = dst
    · subst a; simp
    · by_cases has : a = src
      · subst a; simp [had]
      · simp [r₀, StackMachine.set, had, has]
  have hcost : (r dst).length + 2 + (2 * n + 2) = (r dst).length + 2 * n + 4 := by omega
  rw [hcost] at hh
  simpa [readUnary, hout] using hh

theorem readNat_none_eq {input : List Bool} (h : SAT.readNat input = none) :
    input = List.replicate input.length true := by
  induction input with
  | nil => rfl
  | cons b input ih =>
    cases b with
    | false => simp [SAT.readNat] at h
    | true =>
      cases hp : SAT.readNat input with
      | none =>
        simp only [List.length_cons, List.replicate_succ]
        exact congrArg (fun xs => true :: xs) (ih hp)
      | some result =>
        obtain ⟨n, rest⟩ := result
        simp [SAT.readNat, hp] at h

@[simp] theorem readNat_replicate (n : Nat) :
    SAT.readNat (List.replicate n true) = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, SAT.readNat, ih]

theorem readNat_none_iff (input : List Bool) :
    SAT.readNat input = none ↔ input = List.replicate input.length true := by
  constructor
  · exact readNat_none_eq
  · intro h
    exact (congrArg SAT.readNat h).trans (readNat_replicate input.length)

/-- The complete register-level specification, on all input words. -/
def readUnaryResult {k : Nat} (src dst : Fin (k + 1)) (r : Registers k) :
    Bool × Registers k :=
  match SAT.readNat (r src) with
  | none => (false, StackMachine.set (StackMachine.set r src []) dst
      (List.replicate (r src).length true))
  | some (n, rest) => (true, StackMachine.set (StackMachine.set r src rest) dst
      (List.replicate n true))

/-- Exact instruction count; a failed parse consumes the entire source. -/
def readUnaryTime {k : Nat} (src dst : Fin (k + 1)) (r : Registers k) : Nat :=
  (r dst).length + 2 * (match SAT.readNat (r src) with
    | none => (r src).length
    | some (n, _) => n) + 4

theorem exec_readUnary {k : Nat} (src dst : Fin (k + 1)) (hne : src ≠ dst)
    (r : Registers k) :
    Exec (readUnary src dst) (readUnary src dst).start r (readUnaryTime src dst r)
      (readUnaryResult src dst r) := by
  cases hp : SAT.readNat (r src) with
  | none =>
    simpa [readUnary, seq, clear, readUnaryTime, readUnaryResult, hp] using
      exec_readUnary_malformed src dst hne (r src).length r (readNat_none_eq hp)
  | some result =>
    obtain ⟨n, rest⟩ := result
    simpa [readUnary, seq, clear, readUnaryTime, readUnaryResult, hp] using
      exec_readUnary_encoded src dst hne n rest r (Complexity.SAT.readNat_eq_some hp)

theorem readUnaryTime_le {k : Nat} (src dst : Fin (k + 1)) (r : Registers k) :
    readUnaryTime src dst r ≤ (r dst).length + 2 * (r src).length + 4 := by
  cases hp : SAT.readNat (r src) with
  | none => simp [readUnaryTime, hp]
  | some result =>
    obtain ⟨n, rest⟩ := result
    have hs := Complexity.SAT.readNat_eq_some hp
    have hlen := congrArg List.length hs
    simp only [List.length_append, SATBounds.writeNat_length] at hlen
    simp only [readUnaryTime, hp]
    omega

/-- Total correctness and a uniform linear bound for the actual stack instructions. -/
theorem readUnary_runs {k : Nat} (src dst : Fin (k + 1)) (hne : src ≠ dst)
    (r : Registers k) :
    ∃ t, t ≤ (r dst).length + 2 * (r src).length + 4 ∧
      Exec (readUnary src dst) (readUnary src dst).start r t (readUnaryResult src dst r) :=
  ⟨readUnaryTime src dst r, readUnaryTime_le src dst r, exec_readUnary src dst hne r⟩

/-- Compiling into explicit finite labels preserves the exact successful parse run. -/
theorem compiled_readUnary_encoded {k : Nat} (src dst : Fin (k + 1)) (hne : src ≠ dst)
    (n : Nat) (rest : List Bool) (r : Registers k) (hs : r src = SAT.writeNat n ++ rest) :
    StackMachine.run (compile (readUnary src dst) readUnaryEncoding)
      ((r dst).length + 2 * n + 4)
      ⟨(compile (readUnary src dst) readUnaryEncoding).start, r⟩ =
      some (true, StackMachine.set (StackMachine.set r src rest) dst (List.replicate n true)) :=
  compile_exec readUnaryEncoding (exec_readUnary_encoded src dst hne n rest r hs)

/-- A fixed linear fuel bound works for every input, including malformed words. -/
theorem compiled_readUnary_runs {k : Nat} (src dst : Fin (k + 1)) (hne : src ≠ dst)
    (r : Registers k) :
    StackMachine.run (compile (readUnary src dst) readUnaryEncoding)
      ((r dst).length + 2 * (r src).length + 4)
      ⟨(compile (readUnary src dst) readUnaryEncoding).start, r⟩ =
      some (readUnaryResult src dst r) := by
  apply StackMachine.run_mono _ (readUnaryTime_le src dst r)
  exact compile_exec readUnaryEncoding (exec_readUnary src dst hne r)

theorem readUnaryResult_frame {k : Nat} (src dst a : Fin (k + 1))
    (hs : a ≠ src) (hd : a ≠ dst) (r : Registers k) :
    (readUnaryResult src dst r).2 a = r a := by
  unfold readUnaryResult
  split <;> simp [hs, hd]

end Complexity.StackParse
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackPair.lean` (module `CobhamLean.Vendor.Complexity.StackPair`). Core-only source: compatibility preamble. 2 proof-step rewrite(s). -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackPair.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-! Primitive finite-control unpacking of the verifier's paired input word. -/

@[expose] public section

namespace Complexity.StackPair

open Complexity.StackProgram
open Complexity.StackMachine (Registers branch)
open Complexity.StackWords (set_overwrite set_unchanged)

abbrev R := Registers 6
def input : Fin 7 := 0
def certificate : Fin 7 := 1
def counter : Fin 7 := 2
def work : Fin 7 := 4
def scratch : Fin 7 := 5

def initial (word : List Bool) : R := fun j => if j = input then word else []
def unpacked (x y : List Bool) : R := fun j => if j = input then x else if j = certificate then y else []

def takeOne : Program 6 (Fin 5) where
  start := 0
  code := fun q => if q = 0 then .pop input 1 2 3
    else if q = 1 then .halt false
    else if q = 2 then .push work false 4
    else if q = 3 then .push work true 4
    else .halt true

theorem exec_takeOne_cons (r : R) (b : Bool) (tail : List Bool) (hr : r input = b :: tail) :
    Exec takeOne 0 r 3 (true, StackMachine.set (StackMachine.set r input tail) work (b :: r work)) := by
  have hp : StackProgram.step takeOne 0 r = .inr ((if b then 3 else 2), StackMachine.set r input tail) := by
    cases b <;> simp [StackProgram.step, takeOne, hr, branch]
  have hs : StackProgram.step takeOne (if b then 3 else 2) (StackMachine.set r input tail) =
      .inr (4, StackMachine.set (StackMachine.set r input tail) work (b :: r work)) := by
    cases b <;> simp [StackProgram.step, takeOne, work, input]
  exact .next hp (.next hs (.halt (by simp [StackProgram.step, takeOne])))

theorem exec_takeOne_empty (r : R) (hr : r input = []) : Exec takeOne 0 r 2 (false, r) := by
  have hset : StackMachine.set r input [] = r := by rw [← hr, set_unchanged]
  apply Exec.next (q' := 1) (r' := r)
  · simp [StackProgram.step, takeOne, hr, branch, hset]
  · exact .halt (by simp [StackProgram.step, takeOne])

def gather := whileCounter counter takeOne
def gatherEncoding := Encoding.bool.sum (Encoding.fin 4)

def gathered (r : R) (xs rest : List Bool) : R :=
  StackMachine.set (StackMachine.set (StackMachine.set r input rest) counter []) work (xs.reverse ++ r work)

theorem exec_gather (xs rest : List Bool) (r : R)
    (hi : r input = xs ++ rest) (hc : r counter = List.replicate xs.length true) :
    Exec gather gather.start r (4 * xs.length + 2) (true, gathered r xs rest) := by
  induction xs generalizing r with
  | nil =>
    have hh := exec_whileCounter_done counter takeOne r (by simpa using hc)
    have hout : gathered r [] rest = r := by
      funext a
      by_cases hw : a = work
      · subst a; simp [gathered]
      · by_cases hcounter : a = counter
        · subst a; simp [gathered, hw, hc]
        · by_cases hinput : a = input
          · subst a; simp [gathered, hw, hcounter, hi]
          · simp [gathered, StackMachine.set, hw, hcounter, hinput]
    simpa [gather, whileCounter, hout] using hh
  | cons b xs ih =>
    let r₀ := StackMachine.set r counter (List.replicate xs.length true)
    let r₁ := StackMachine.set (StackMachine.set r₀ input (xs ++ rest)) work (b :: r work)
    have hi₀ : r₀ input = b :: (xs ++ rest) := by simpa [r₀, input, counter] using hi
    have hbody := exec_takeOne_cons r₀ b (xs ++ rest) hi₀
    have hbody' : Exec takeOne takeOne.start r₀ 3 (true, r₁) := by
      simpa [takeOne, r₁, r₀, work, counter] using hbody
    have hi₁ : r₁ input = xs ++ rest := by simp [r₁, input, work]
    have hc₁ : r₁ counter = List.replicate xs.length true := by simp [r₁, r₀, input, work, counter]
    have hrest := ih r₁ hi₁ hc₁
    have hh := exec_whileCounter_next counter takeOne
      (by simpa [List.replicate_succ] using hc) hbody' hrest
    have hout : gathered r₁ xs rest = gathered r (b :: xs) rest := by
      funext a
      by_cases hw : a = work
      · subst a; simp [gathered, r₁, List.reverse_cons, List.append_assoc]
      · by_cases hcounter : a = counter
        · subst a; simp [gathered, hw]
        · by_cases hinput : a = input
          · subst a; simp [gathered, hw, hcounter]
          · simp [gathered, r₁, r₀, StackMachine.set, hw, hcounter, hinput]
    rw [hout] at hh
    have hcost : 3 + (4 * xs.length + 2) + 1 = 4 * (b :: xs).length + 2 := by simp <;> omega
    rw [hcost] at hh
    exact hh

theorem exec_gather_short (xs : List Bool) (n : Nat) (r : R)
    (hi : r input = xs) (hc : r counter = List.replicate n true) (hn : xs.length < n) :
    ∃ out, Exec gather gather.start r (4 * xs.length + 3) (false, out) := by
  induction xs generalizing n r with
  | nil =>
    cases n with
    | zero => simp at hn
    | succ n =>
      let r₀ := StackMachine.set r counter (List.replicate n true)
      have he := exec_takeOne_empty r₀ (by simpa [r₀, input, counter] using hi)
      have hh := exec_whileCounter_failure counter takeOne
        (by simpa [List.replicate_succ] using hc) he
      exact ⟨r₀, hh⟩
  | cons b xs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      let r₀ := StackMachine.set r counter (List.replicate n true)
      let r₁ := StackMachine.set (StackMachine.set r₀ input xs) work (b :: r work)
      have hb := exec_takeOne_cons r₀ b xs (by simpa [r₀, input, counter] using hi)
      have hb' : Exec takeOne takeOne.start r₀ 3 (true, r₁) := by simpa [takeOne, r₁, r₀, work, counter] using hb
      obtain ⟨out, ht⟩ := ih n r₁ (by simp [r₁, input, work])
        (by simp [r₁, r₀, input, work, counter]) (by simpa using hn)
      have hh := exec_whileCounter_next counter takeOne
        (by simpa [List.replicate_succ] using hc) hb' ht
      refine ⟨out, ?_⟩
      have hcost : 3 + (4 * xs.length + 3) + 1 = 4 * (b :: xs).length + 3 := by simp <;> omega
      rw [hcost] at hh
      exact hh

def finish := seq (Complexity.StackWords.transfer input scratch)
  (seq (Complexity.StackWords.transfer scratch certificate) (Complexity.StackWords.transfer work input))
def finishEncoding := (Encoding.fin 3).sum ((Encoding.fin 3).sum (Encoding.fin 3))

def unpack := seq (Complexity.StackParse.readUnary input counter) (seq gather finish)
def unpackEncoding := Complexity.StackParse.readUnaryEncoding.sum (gatherEncoding.sum finishEncoding)

def afterGather (x y : List Bool) : R :=
  fun j => if j = input then y else if j = work then x.reverse else []

theorem exec_finish (x y : List Bool) :
    Exec finish finish.start (afterGather x y) (2 * x.length + 4 * y.length + 6) (true, unpacked x y) := by
  let r₀ := afterGather x y
  let r₁ := StackMachine.set (StackMachine.set r₀ input []) scratch ((r₀ input).reverse ++ r₀ scratch)
  let r₂ := StackMachine.set (StackMachine.set r₁ scratch []) certificate ((r₁ scratch).reverse ++ r₁ certificate)
  let r₃ := StackMachine.set (StackMachine.set r₂ work []) input ((r₂ work).reverse ++ r₂ input)
  have h₁ := Complexity.StackWords.exec_transfer input scratch (by decide) r₀
  have h₂ := Complexity.StackWords.exec_transfer scratch certificate (by decide) r₁
  have h₃ := Complexity.StackWords.exec_transfer work input (by decide) r₂
  have hh := exec_seq (Complexity.StackWords.transfer input scratch)
    (seq (Complexity.StackWords.transfer scratch certificate) (Complexity.StackWords.transfer work input)) h₁
    (exec_seq (Complexity.StackWords.transfer scratch certificate) (Complexity.StackWords.transfer work input) h₂ h₃)
  have hout : r₃ = unpacked x y := by
    funext a
    by_cases hi : a = input
    · subst a; simp [r₃, r₂, r₁, r₀, afterGather, unpacked, input, certificate, work, scratch]
    · by_cases hc : a = certificate
      · subst a; simp [r₃, r₂, r₁, r₀, afterGather, unpacked, input, certificate, work, scratch]
      · by_cases hw : a = work
        · subst a; simp [r₃, r₂, r₁, r₀, afterGather, unpacked, input, certificate, work, scratch]
        · by_cases hs : a = scratch
          · subst a; simp [r₃, r₂, r₁, r₀, afterGather, unpacked, input, certificate, work, scratch]
          · simp [r₃, r₂, r₁, r₀, afterGather, unpacked, StackMachine.set, hi, hc, hw, hs]
  change Exec _ _ _ _ (true, r₃) at hh
  rw [hout] at hh
  have hcost : 2 * (r₀ input).length + 2 +
      (2 * (r₁ scratch).length + 2 + (2 * (r₂ work).length + 2)) =
      2 * x.length + 4 * y.length + 6 := by
    simp [r₂, r₁, r₀, afterGather, input, certificate, work, scratch]
    omega
  rw [hcost] at hh
  exact hh

theorem exec_unpack_pair (x y : List Bool) :
    Exec unpack unpack.start (initial (pairWords x y)) (8 * x.length + 4 * y.length + 12)
      (true, unpacked x y) := by
  let r := initial (pairWords x y)
  let r₁ := StackMachine.set (StackMachine.set r input (x ++ y)) counter (List.replicate x.length true)
  have hp := Complexity.StackParse.exec_readUnary_encoded input counter (by decide) x.length (x ++ y) r
    (by simp [r, initial, pairWords, Complexity.StackParse.writeNat_eq, List.append_assoc])
  have hg := exec_gather x y r₁ (by simp [r₁, input, counter]) (by simp [r₁])
  have hmid : gathered r₁ x y = afterGather x y := by
    funext a
    by_cases hi : a = input
    · subst a; simp [gathered, afterGather, input, work, counter]
    · by_cases hw : a = work
      · subst a; simp [gathered, r₁, r, initial, afterGather, input, work, counter]
      · by_cases hc : a = counter
        · subst a; simp [gathered, afterGather, input, work, counter]
        · simp [gathered, r₁, r, initial, afterGather, StackMachine.set, hi, hw, hc]
  rw [hmid] at hg
  have hh := exec_seq (Complexity.StackParse.readUnary input counter) (seq gather finish) hp
    (exec_seq gather finish hg (exec_finish x y))
  have hcost : (r counter).length + 2 * x.length + 4 +
      (4 * x.length + 2 + (2 * x.length + 4 * y.length + 6)) =
      8 * x.length + 4 * y.length + 12 := by
    simp [r, initial, input, counter]
    omega
  rw [hcost] at hh
  exact hh

def decodePair (word : List Bool) : Option (List Bool × List Bool) :=
  match SAT.readNat word with
  | none => none
  | some (n, rest) => if n ≤ rest.length then some (rest.take n, rest.drop n) else none

theorem decodePair_eq_some_iff (word x y : List Bool) :
    decodePair word = some (x, y) ↔ word = pairWords x y := by
  constructor
  · intro h
    cases hn : SAT.readNat word with
    | none => simp [decodePair, hn] at h
    | some result =>
      obtain ⟨n, rest⟩ := result
      by_cases hle : n ≤ rest.length
      · have hp : rest.take n = x ∧ rest.drop n = y := by simpa [decodePair, hn, hle] using h
        rcases hp with ⟨rfl, rfl⟩
        have hlen : (rest.take n).length = n := by simp [List.length_take, Nat.min_eq_left hle]
        rw [Complexity.SAT.readNat_eq_some hn]
        simp [pairWords, Complexity.StackParse.writeNat_eq, hlen, List.append_assoc]
      · simp [decodePair, hn, hle] at h
  · rintro rfl
    have hpair : pairWords x y = SAT.writeNat x.length ++ (x ++ y) := by
      simp [pairWords, Complexity.StackParse.writeNat_eq, List.append_assoc]
    rw [hpair]
    simp [decodePair]

@[simp] theorem decodePair_pairWords (x y : List Bool) : decodePair (pairWords x y) = some (x, y) :=
  (decodePair_eq_some_iff _ x y).mpr rfl

theorem unpack_failure (word : List Bool) (h : decodePair word = none) :
    ∃ t out, t ≤ 4 * word.length + 8 ∧ Exec unpack unpack.start (initial word) t (false, out) := by
  cases hn : SAT.readNat word with
  | none =>
    have hall := Complexity.StackParse.readNat_none_eq hn
    have hp := Complexity.StackParse.exec_readUnary_malformed input counter (by decide) word.length (initial word)
      (by simpa [initial] using hall)
    have hh := exec_seq_failure (Complexity.StackParse.readUnary input counter) (seq gather finish) hp
    refine ⟨(initial word counter).length + 2 * word.length + 4, _, ?_, hh⟩
    simp [initial, input, counter]
    omega
  | some result =>
    obtain ⟨n, rest⟩ := result
    have hnlarge : rest.length < n := by
      by_cases hle : n ≤ rest.length
      · simp [decodePair, hn, hle] at h
      · omega
    let r := initial word
    let r₁ := StackMachine.set (StackMachine.set r input rest) counter (List.replicate n true)
    have hp := Complexity.StackParse.exec_readUnary_encoded input counter (by decide) n rest r
      (by simpa [r, initial] using Complexity.SAT.readNat_eq_some hn)
    obtain ⟨out, hg⟩ := exec_gather_short rest n r₁
      (by simp [r₁, input, counter]) (by simp [r₁]) hnlarge
    have hg' := exec_seq_failure gather finish hg
    have hh := exec_seq (Complexity.StackParse.readUnary input counter) (seq gather finish) hp hg'
    refine ⟨(r counter).length + 2 * n + 4 + (4 * rest.length + 3), out, ?_, hh⟩
    have hlen := congrArg List.length (Complexity.SAT.readNat_eq_some hn)
    simp only [List.length_append, SATBounds.writeNat_length] at hlen
    simp [r, initial, input, counter]
    omega

theorem unpack_runs (word : List Bool) :
    ∃ t out, t ≤ 4 * word.length + 8 ∧
      Exec unpack unpack.start (initial word) t ((decodePair word).isSome, out) ∧
      ∀ x y, decodePair word = some (x, y) → out = unpacked x y := by
  cases hp : decodePair word with
  | none =>
    obtain ⟨t, out, ht, he⟩ := unpack_failure word hp
    exact ⟨t, out, ht, by simpa [hp] using he, by intro x y hxy; simp at hxy⟩
  | some result =>
    obtain ⟨x, y⟩ := result
    have hword := (decodePair_eq_some_iff word x y).mp hp
    refine ⟨8 * x.length + 4 * y.length + 12, unpacked x y, ?_, ?_, ?_⟩
    · simp [hword, pairWords]
      omega
    · simpa [hword] using exec_unpack_pair x y
    · intro x' y' hxy
      have heq : x = x' ∧ y = y' := by simpa [hp] using hxy
      rcases heq with ⟨rfl, rfl⟩
      rfl

/-- Total paired-input decoding with an actual linear instruction budget. -/
theorem compiled_unpack_runs (word : List Bool) :
    ∃ out, StackMachine.runInput (compile unpack unpackEncoding) (4 * word.length + 8) word =
      some ((decodePair word).isSome, out) ∧
      ∀ x y, decodePair word = some (x, y) → out = unpacked x y := by
  obtain ⟨t, out, ht, he, hout⟩ := unpack_runs word
  refine ⟨out, ?_, hout⟩
  have hh := StackMachine.run_mono _ ht _ _ (compile_exec unpackEncoding he)
  exact hh

end Complexity.StackPair
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/StackTableauEmitter.lean` (module `CobhamLean.Vendor.Complexity.StackTableauEmitter`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/StackTableauEmitter.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
A finite, first-order syntax for constructing CNF formulas. Numeric expressions
contain only elementary unary arithmetic. Counted loops bind their descending
index, and input inspection has explicit branches for end-of-input and both
Boolean symbols. These semantics make no unit-cost computational assertion;
compilation to elementary finite stack machines is a separate theorem.
-/

@[expose] public section

namespace Complexity.StackTableauEmitter

abbrev Env (n : Nat) := Fin n → Nat

def extend {n : Nat} (value : Nat) (env : Env n) : Env (n + 1) :=
  Fin.cases value env

@[simp] theorem extend_zero {n : Nat} (value : Nat) (env : Env n) :
    extend value env 0 = value := rfl

@[simp] theorem extend_succ {n : Nat} (value : Nat) (env : Env n) (i : Fin n) :
    extend value env i.succ = env i := rfl

inductive NumExpr (n : Nat) where
  | var (index : Fin n)
  | const (value : Nat)
  | add (left right : NumExpr n)
  | mul (left right : NumExpr n)
  | sub (left right : NumExpr n)
  | pred (value : NumExpr n)

def NumExpr.eval {n : Nat} : NumExpr n → Env n → Nat
  | .var index, env => env index
  | .const value, _ => value
  | .add left right, env => left.eval env + right.eval env
  | .mul left right, env => left.eval env * right.eval env
  | .sub left right, env => left.eval env - right.eval env
  | .pred value, env => value.eval env - 1

structure LiteralExpr (n : Nat) where
  index : NumExpr n
  positive : Bool

def LiteralExpr.eval {n : Nat} (literal : LiteralExpr n) (env : Env n) : SAT.Literal :=
  ⟨literal.index.eval env, literal.positive⟩

inductive ClauseProgram : Nat → Type where
  | clause {n : Nat} (literals : List (LiteralExpr n)) : ClauseProgram n
  | seq {n : Nat} (first second : ClauseProgram n) : ClauseProgram n
  | forDown {n : Nat} (bound : NumExpr n) (body : ClauseProgram (n + 1)) : ClauseProgram n
  | ifLe {n : Nat} (left right : NumExpr n) (yes no : ClauseProgram n) : ClauseProgram n
  | ifInput {n : Nat} (index : NumExpr n) (empty zero one : ClauseProgram n) : ClauseProgram n

def ClauseProgram.emit {n : Nat} (program : ClauseProgram n)
    (input : SAT.Word) (env : Env n) : SAT.CNF :=
  match program with
  | .clause literals => [literals.map (fun literal => literal.eval env)]
  | .seq first second => first.emit input env ++ second.emit input env
  | .forDown bound body =>
      (List.range (bound.eval env)).reverse.flatMap (fun i => body.emit input (extend i env))
  | .ifLe left right yes no =>
      if left.eval env ≤ right.eval env then yes.emit input env else no.emit input env
  | .ifInput index empty zero one =>
      match input[index.eval env]? with
      | none => empty.emit input env
      | some false => zero.emit input env
      | some true => one.emit input env

/-- An empty clause sequence, built without adding a special instruction. -/
def ClauseProgram.skip {n : Nat} : ClauseProgram n :=
  .forDown (.const 0) (.clause [])

@[simp] theorem ClauseProgram.emit_skip {n : Nat} (input : SAT.Word) (env : Env n) :
    (ClauseProgram.skip (n := n)).emit input env = [] := rfl

@[simp] theorem ClauseProgram.emit_clause {n : Nat} (literals : List (LiteralExpr n))
    (input : SAT.Word) (env : Env n) :
    (ClauseProgram.clause literals).emit input env =
      [literals.map (fun literal => literal.eval env)] := rfl

@[simp] theorem ClauseProgram.emit_seq {n : Nat} (first second : ClauseProgram n)
    (input : SAT.Word) (env : Env n) :
    (ClauseProgram.seq first second).emit input env =
      first.emit input env ++ second.emit input env := rfl

@[simp] theorem ClauseProgram.emit_forDown {n : Nat} (bound : NumExpr n)
    (body : ClauseProgram (n + 1)) (input : SAT.Word) (env : Env n) :
    (ClauseProgram.forDown bound body).emit input env =
      (List.range (bound.eval env)).reverse.flatMap (fun i => body.emit input (extend i env)) := rfl

/-- One descending iteration followed by the smaller descending loop. -/
theorem range_reverse_succ_flatMap {α : Type} (n : Nat) (body : Nat → List α) :
    (List.range (n + 1)).reverse.flatMap body =
      body n ++ (List.range n).reverse.flatMap body := by
  simp [List.range_succ]

end Complexity.StackTableauEmitter
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Constraints.lean` (module `CobhamLean.Vendor.Complexity.Constraints`). 45 standalone occurrence(s) of ['stacks', 'variables'] written with guillemets. Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Constraints.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Finite Boolean constraints expressed directly as CNF.  The cardinality
constraints count list positions, so their semantics remains precise even if
variable identifiers occur more than once.  These constructions and size bounds
are semantic infrastructure, not machine running-time claims.
-/

@[expose] public section

namespace Complexity.Constraints

open Complexity.SAT

def negateLiteral (l : Literal) : Literal := ⟨l.var, !l.positive⟩

@[simp] theorem evalLiteral_negate (a : Assignment) (l : Literal) :
    evalLiteral a (negateLiteral l) = !(evalLiteral a l) := by
  cases l with
  | mk v sign => cases sign <;> simp [negateLiteral, evalLiteral]

@[simp] theorem negateLiteral_negate (l : Literal) :
    negateLiteral (negateLiteral l) = l := by
  cases l with
  | mk v sign => cases sign <;> rfl

def evalConjunction (a : Assignment) (premises : List Literal) : Bool :=
  premises.all (evalLiteral a)

/-- The implication from all premises to at least one conclusion. Empty
premises mean truth; empty conclusions mean falsehood. -/
def implicationClause (premises conclusions : List Literal) : Clause :=
  premises.map negateLiteral ++ conclusions

theorem eval_implicationClause (a : Assignment) (premises conclusions : List Literal) :
    evalClause a (implicationClause premises conclusions) =
      (!(evalConjunction a premises) || evalClause a conclusions) := by
  induction premises with
  | nil => simp [implicationClause, evalConjunction]
  | cons l rest ih =>
      simp only [implicationClause, List.map_cons, List.cons_append, evalClause_cons,
        evalLiteral_negate] at ih ⊢
      rw [ih]
      simp only [evalConjunction, List.all_cons]
      cases evalLiteral a l <;> cases rest.all (evalLiteral a) <;>
        cases evalClause a conclusions <;> rfl

theorem implicationClause_correct (a : Assignment) (premises conclusions : List Literal) :
    evalClause a (implicationClause premises conclusions) = true ↔
      (evalConjunction a premises = true → evalClause a conclusions = true) := by
  rw [eval_implicationClause]
  cases evalConjunction a premises <;> cases evalClause a conclusions <;> simp

theorem implicationClause_length (premises conclusions : List Literal) :
    (implicationClause premises conclusions).length = premises.length + conclusions.length := by
  simp [implicationClause]

/-- The number of true variable occurrences, counting repeated positions. -/
def countTrue (a : Assignment) : List Nat → Nat
  | [] => 0
  | v :: rest => (if a v then 1 else 0) + countTrue a rest

def positiveClause : List Nat → Clause
  | [] => []
  | v :: rest => ⟨v, true⟩ :: positiveClause rest

@[simp] theorem positiveClause_length («variables» : List Nat) :
    (positiveClause «variables»).length = variables.length := by
  induction «variables» with
  | nil => rfl
  | cons v rest ih => simp [positiveClause, ih]

theorem positiveClause_correct (a : Assignment) («variables» : List Nat) :
    evalClause a (positiveClause «variables») = true ↔ 0 < countTrue a «variables» := by
  induction «variables» with
  | nil => simp [positiveClause, countTrue]
  | cons v rest ih =>
      cases h : a v <;> simp [positiveClause, countTrue, h, ih] <;> omega

/-- Exclude selecting `v` together with any position in `variables`. -/
def excludeWith (v : Nat) : List Nat → CNF
  | [] => []
  | w :: rest => [⟨v, false⟩, ⟨w, false⟩] :: excludeWith v rest

theorem excludeWith_correct (a : Assignment) (v : Nat) («variables» : List Nat) :
    evalCNF a (excludeWith v «variables») = true ↔
      (a v = true → countTrue a «variables» = 0) := by
  induction «variables» with
  | nil => simp [excludeWith, countTrue]
  | cons w rest ih =>
      cases hv : a v <;> cases hw : a w <;>
        simp [excludeWith, countTrue, hv, hw, ih]

@[simp] theorem excludeWith_length (v : Nat) («variables» : List Nat) :
    (excludeWith v «variables»).length = variables.length := by
  induction «variables» with
  | nil => rfl
  | cons w rest ih => simp [excludeWith, ih]

theorem excludeWith_binary (v : Nat) («variables» : List Nat) :
    ∀ c ∈ excludeWith v «variables», c.length = 2 := by
  induction «variables» with
  | nil => simp [excludeWith]
  | cons w rest ih =>
      intro c hc
      simp only [excludeWith, List.mem_cons] at hc
      rcases hc with rfl | hc
      · rfl
      · exact ih c hc

/-- Pairwise exclusions for distinct list positions, including repeated IDs. -/
def atMostOne : List Nat → CNF
  | [] => []
  | v :: rest => excludeWith v rest ++ atMostOne rest

theorem atMostOne_correct (a : Assignment) («variables» : List Nat) :
    evalCNF a (atMostOne «variables») = true ↔ countTrue a «variables» ≤ 1 := by
  induction «variables» with
  | nil => simp [atMostOne, countTrue]
  | cons v rest ih =>
      simp only [atMostOne, evalCNF_append, Bool.and_eq_true, excludeWith_correct, ih]
      cases hv : a v <;> simp [countTrue, hv] <;> omega

theorem atMostOne_binary («variables» : List Nat) :
    ∀ c ∈ atMostOne «variables», c.length = 2 := by
  induction «variables» with
  | nil => simp [atMostOne]
  | cons v rest ih =>
      intro c hc
      simp only [atMostOne, List.mem_append] at hc
      rcases hc with hc | hc
      · exact excludeWith_binary v rest c hc
      · exact ih c hc

theorem atMostOne_length_le («variables» : List Nat) :
    (atMostOne «variables»).length ≤ variables.length * variables.length := by
  induction «variables» with
  | nil => simp [atMostOne]
  | cons v rest ih =>
      simp only [atMostOne, List.length_append, excludeWith_length, List.length_cons]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

/-- At least one selected position together with all pairwise exclusions. -/
def exactlyOne («variables» : List Nat) : CNF :=
  positiveClause «variables» :: atMostOne «variables»

theorem exactlyOne_correct (a : Assignment) («variables» : List Nat) :
    evalCNF a (exactlyOne «variables») = true ↔ countTrue a «variables» = 1 := by
  simp only [exactlyOne, evalCNF_cons, Bool.and_eq_true,
    positiveClause_correct, atMostOne_correct]
  omega

theorem exactlyOne_length_le («variables» : List Nat) :
    (exactlyOne «variables»).length ≤ variables.length * variables.length + 1 := by
  have h := atMostOne_length_le «variables»
  simp only [exactlyOne, List.length_cons]
  omega

theorem exactlyOne_clause_length («variables» : List Nat) :
    ∀ c ∈ exactlyOne «variables», c.length = variables.length ∨ c.length = 2 := by
  intro c hc
  simp only [exactlyOne, List.mem_cons] at hc
  rcases hc with rfl | hc
  · exact Or.inl (positiveClause_length «variables»)
  · exact Or.inr (atMostOne_binary «variables» c hc)

/-- Count literal occurrences, independently of the chosen variable encoding. -/
def literalCount : CNF → Nat
  | [] => 0
  | c :: rest => c.length + literalCount rest

theorem literalCount_append (f g : CNF) :
    literalCount (f ++ g) = literalCount f + literalCount g := by
  induction f with
  | nil => simp [literalCount]
  | cons c rest ih => simp [literalCount, ih, Nat.add_assoc]

theorem literalCount_of_binary (f : CNF) (hf : ∀ c ∈ f, c.length = 2) :
    literalCount f = 2 * f.length := by
  induction f with
  | nil => simp [literalCount]
  | cons c rest ih =>
      have hc := hf c (by simp)
      have hr : ∀ d ∈ rest, d.length = 2 := by
        intro d hd
        exact hf d (by simp [hd])
      simp [literalCount, hc, ih hr, Nat.mul_add, Nat.add_comm]

theorem exactlyOne_literalCount_le («variables» : List Nat) :
    literalCount (exactlyOne «variables») ≤
      variables.length + 2 * (variables.length * variables.length) := by
  have hsize := atMostOne_length_le «variables»
  have hcount := literalCount_of_binary (atMostOne «variables») (atMostOne_binary «variables»)
  simp only [exactlyOne, literalCount, positiveClause_length]
  omega

end Complexity.Constraints
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/CSPSAT.lean` (module `CobhamLean.Vendor.Complexity.CSPSAT`). 27 standalone occurrence(s) of ['stacks', 'variables'] written with guillemets. Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/CSPSAT.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Finite-domain constraints reduced to CNF using one-hot Boolean variables.
A forbidden tuple lists simultaneous variable/value equalities that may not all
hold. The translation is semantic; it makes no machine-time assertion.
-/

@[expose] public section

namespace Complexity.CSPSAT

open Complexity.SAT Complexity.Constraints

abbrev Atom (m d : Nat) := Fin m × Fin (d + 1)
abbrev ForbiddenTuple (m d : Nat) := List (Atom m d)
abbrev Instance (m d : Nat) := List (ForbiddenTuple m d)
abbrev Valuation (m d : Nat) := Fin m → Fin (d + 1)

def TupleSatisfied {m d : Nat} (v : Valuation m d) (t : ForbiddenTuple m d) : Prop :=
  ∃ atom ∈ t, v atom.1 ≠ atom.2

def Satisfied {m d : Nat} (v : Valuation m d) (problem : Instance m d) : Prop :=
  ∀ t ∈ problem, TupleSatisfied v t

def atomIndex {m d : Nat} (atom : Atom m d) : Nat :=
  atom.1.val * (d + 1) + atom.2.val

theorem atomIndex_injective {m d : Nat} {x y : Atom m d}
    (h : atomIndex x = atomIndex y) : x = y := by
  obtain ⟨i, j⟩ := x
  obtain ⟨i', j'⟩ := y
  simp only [atomIndex] at h
  have hi : i.val = i'.val := by
    by_cases heq : i.val = i'.val
    · exact heq
    have hord : i.val < i'.val ∨ i'.val < i.val := by omega
    rcases hord with hlt | hgt
    · have hm := Nat.mul_le_mul_right (d + 1) (Nat.succ_le_of_lt hlt)
      simp only [Nat.succ_mul] at hm
      have hj := j.isLt
      have hj' := j'.isLt
      omega
    · have hm := Nat.mul_le_mul_right (d + 1) (Nat.succ_le_of_lt hgt)
      simp only [Nat.succ_mul] at hm
      have hj := j.isLt
      have hj' := j'.isLt
      omega
  have hi' : i = i' := Fin.ext hi
  subst i'
  have hj : j = j' := Fin.ext (by omega)
  subst j'
  rfl

theorem atomIndex_lt {m d : Nat} (atom : Atom m d) :
    atomIndex atom < m * (d + 1) := by
  have hm := Nat.mul_le_mul_right (d + 1) (Nat.succ_le_of_lt atom.1.isLt)
  simp only [Nat.succ_mul] at hm
  have hj := atom.2.isLt
  simp only [atomIndex]
  omega

def rowVariables {m : Nat} (d : Nat) (i : Fin m) : List Nat :=
  (List.finRange (d + 1)).map (fun j => atomIndex (i, j))

@[simp] theorem rowVariables_length {m d : Nat} (i : Fin m) :
    (rowVariables d i).length = d + 1 := by simp [rowVariables]

def oneHotCNF (m d : Nat) : CNF :=
  (List.finRange m).flatMap (fun i => exactlyOne (rowVariables d i))

def forbiddenClause {m d : Nat} (t : ForbiddenTuple m d) : Clause :=
  t.map (fun atom => ⟨atomIndex atom, false⟩)

def encode {m d : Nat} (problem : Instance m d) : CNF :=
  oneHotCNF m d ++ problem.map forbiddenClause

theorem countTrue_eq_filter_length (a : Assignment) («variables» : List Nat) :
    countTrue a «variables» = (variables.filter a).length := by
  induction «variables» with
  | nil => rfl
  | cons v rest ih => cases h : a v <;> simp [countTrue, h, ih, Nat.add_comm]

theorem countTrue_map {α : Type} (a : Assignment) (f : α → Nat) (xs : List α) :
    countTrue a (xs.map f) = xs.countP (fun x => a (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [countTrue, List.countP_cons, ih, Nat.add_comm]

theorem countTrue_one_exists (a : Assignment) («variables» : List Nat)
    (h : countTrue a «variables» = 1) : ∃ v ∈ «variables», a v = true := by
  rw [countTrue_eq_filter_length] at h
  obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp h
  have hm : v ∈ variables.filter a := by rw [hv]; simp
  exact ⟨v, List.mem_filter.mp hm⟩

theorem countTrue_one_unique (a : Assignment) («variables» : List Nat)
    (h : countTrue a «variables» = 1) {x y : Nat}
    (hx : x ∈ «variables») (hy : y ∈ «variables») (hax : a x = true) (hay : a y = true) :
    x = y := by
  rw [countTrue_eq_filter_length] at h
  obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp h
  have hx' : x ∈ variables.filter a := List.mem_filter.mpr ⟨hx, hax⟩
  have hy' : y ∈ variables.filter a := List.mem_filter.mpr ⟨hy, hay⟩
  rw [hv] at hx' hy'
  have hxv : x = v := by simpa using hx'
  have hyv : y = v := by simpa using hy'
  exact hxv.trans hyv.symm

theorem evalCNF_flatMap_iff {α : Type} (a : Assignment) (f : α → CNF) (xs : List α) :
    evalCNF a (xs.flatMap f) = true ↔ ∀ x ∈ xs, evalCNF a (f x) = true := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, evalCNF_append, Bool.and_eq_true, ih]

theorem oneHotCNF_correct (a : Assignment) (m d : Nat) :
    evalCNF a (oneHotCNF m d) = true ↔
      ∀ i : Fin m, countTrue a (rowVariables d i) = 1 := by
  simp [oneHotCNF, evalCNF_flatMap_iff, exactlyOne_correct, List.mem_finRange]

theorem forbiddenClause_correct {m d : Nat} (a : Assignment) (t : ForbiddenTuple m d) :
    evalClause a (forbiddenClause t) = true ↔
      ∃ atom ∈ t, a (atomIndex atom) = false := by
  simp [forbiddenClause, evalClause, List.any_map, List.any_eq_true, evalLiteral]

theorem encode_correct {m d : Nat} (a : Assignment) (problem : Instance m d) :
    evalCNF a (encode problem) = true ↔
      (∀ i : Fin m, countTrue a (rowVariables d i) = 1) ∧
      (∀ t ∈ problem, ∃ atom ∈ t, a (atomIndex atom) = false) := by
  simp only [encode, evalCNF_append, Bool.and_eq_true, oneHotCNF_correct]
  congr 1
  simp [evalCNF, List.all_map, forbiddenClause_correct]

/-- The Boolean assignment associated to a finite-domain valuation. -/
def assignmentOf {m d : Nat} (v : Valuation m d) : Assignment := fun n =>
  (List.finRange m).any (fun i => decide (atomIndex (i, v i) = n))

@[simp] theorem assignmentOf_atom {m d : Nat} (v : Valuation m d) (atom : Atom m d) :
    assignmentOf v (atomIndex atom) = true ↔ v atom.1 = atom.2 := by
  simp only [assignmentOf, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, _, h⟩
    have heq := atomIndex_injective h
    cases heq
    rfl
  · intro h
    refine ⟨atom.1, List.mem_finRange _, ?_⟩
    cases atom
    simp_all

theorem assignmentOf_atom_eq {m d : Nat} (v : Valuation m d) (atom : Atom m d) :
    assignmentOf v (atomIndex atom) = decide (v atom.1 = atom.2) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem assignmentOf_oneHot {m d : Nat} (v : Valuation m d) (i : Fin m) :
    countTrue (assignmentOf v) (rowVariables d i) = 1 := by
  rw [rowVariables, countTrue_map]
  simp only [assignmentOf_atom_eq]
  have hc := (List.nodup_finRange (d + 1)).count_of_mem (List.mem_finRange (v i))
  have hf : (fun x : Fin (d + 1) => x == v i) = (fun x => decide (v i = x)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact eq_comm
  rw [List.count_eq_countP, hf] at hc
  exact hc

theorem valuation_satisfies_encode {m d : Nat} (v : Valuation m d)
    (problem : Instance m d) (h : Satisfied v problem) :
    evalCNF (assignmentOf v) (encode problem) = true := by
  apply (encode_correct _ _).mpr
  refine ⟨assignmentOf_oneHot v, ?_⟩
  intro t ht
  obtain ⟨atom, hatom, hne⟩ := h t ht
  refine ⟨atom, hatom, ?_⟩
  rw [assignmentOf_atom_eq]
  simp [hne]

theorem row_has_value {m d : Nat} (a : Assignment)
    (h : ∀ i : Fin m, countTrue a (rowVariables d i) = 1) (i : Fin m) :
    ∃ j : Fin (d + 1), a (atomIndex (i, j)) = true := by
  obtain ⟨n, hn, ha⟩ := countTrue_one_exists a _ (h i)
  obtain ⟨j, _, hj⟩ := List.mem_map.mp hn
  exact ⟨j, hj ▸ ha⟩

noncomputable def valuationOf {m d : Nat} (a : Assignment)
    (h : ∀ i : Fin m, countTrue a (rowVariables d i) = 1) : Valuation m d :=
  fun i => Classical.choose (row_has_value a h i)

theorem valuationOf_selected {m d : Nat} (a : Assignment)
    (h : ∀ i : Fin m, countTrue a (rowVariables d i) = 1) (i : Fin m) :
    a (atomIndex (i, valuationOf a h i)) = true :=
  Classical.choose_spec (row_has_value a h i)

theorem valuationOf_atom {m d : Nat} (a : Assignment)
    (h : ∀ i : Fin m, countTrue a (rowVariables d i) = 1) (atom : Atom m d) :
    a (atomIndex atom) = true ↔ valuationOf a h atom.1 = atom.2 := by
  constructor
  · intro hatom
    have hm₁ : atomIndex (atom.1, valuationOf a h atom.1) ∈ rowVariables d atom.1 :=
      List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩
    have hm₂ : atomIndex atom ∈ rowVariables d atom.1 :=
      List.mem_map.mpr ⟨atom.2, List.mem_finRange _, rfl⟩
    have heq := countTrue_one_unique a _ (h atom.1) hm₁ hm₂
      (valuationOf_selected a h atom.1) hatom
    exact congrArg Prod.snd (atomIndex_injective heq)
  · intro heq
    have hs := valuationOf_selected a h atom.1
    simpa [heq] using hs

theorem assignment_satisfies_instance {m d : Nat} (a : Assignment)
    (problem : Instance m d) (ha : evalCNF a (encode problem) = true) :
    ∃ v : Valuation m d, Satisfied v problem := by
  obtain ⟨hrows, htuples⟩ := (encode_correct a problem).mp ha
  refine ⟨valuationOf a hrows, ?_⟩
  intro t ht
  obtain ⟨atom, hatom, hafalse⟩ := htuples t ht
  refine ⟨atom, hatom, ?_⟩
  intro heq
  have hatrue := (valuationOf_atom a hrows atom).mpr heq
  simp [hafalse] at hatrue

theorem satisfiable_encode_iff {m d : Nat} (problem : Instance m d) :
    Satisfiable (encode problem) ↔ ∃ v : Valuation m d, Satisfied v problem := by
  constructor
  · rintro ⟨a, ha⟩
    exact assignment_satisfies_instance a problem ha
  · rintro ⟨v, hv⟩
    exact ⟨assignmentOf v, valuation_satisfies_encode v problem hv⟩

@[simp] theorem forbiddenClause_length {m d : Nat} (t : ForbiddenTuple m d) :
    (forbiddenClause t).length = t.length := by simp [forbiddenClause]

theorem flatMap_length_le {α β : Type} (xs : List α) (f : α → List β) (bound : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ bound) :
    (xs.flatMap f).length ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hr : ∀ y ∈ xs, (f y).length ≤ bound := by
      intro y hy
      exact h y (by simp [hy])
    have ht := ih hr
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    omega

theorem oneHotCNF_length_le (m d : Nat) :
    (oneHotCNF m d).length ≤ m * ((d + 1) * (d + 1) + 1) := by
  have h := flatMap_length_le (List.finRange m)
    (fun i => exactlyOne (rowVariables d i)) ((d + 1) * (d + 1) + 1) (by
      intro i _
      simpa using exactlyOne_length_le (rowVariables d i))
  simpa [oneHotCNF] using h

theorem encode_length_le {m d : Nat} (problem : Instance m d) :
    (encode problem).length ≤ m * ((d + 1) * (d + 1) + 1) + problem.length := by
  have h := oneHotCNF_length_le m d
  simp only [encode, List.length_append, List.length_map]
  omega

/-- Total number of atoms in the forbidden tuples. -/
def instanceSize {m d : Nat} : Instance m d → Nat
  | [] => 0
  | t :: rest => t.length + instanceSize rest

theorem forbiddenClauses_literalCount {m d : Nat} (problem : Instance m d) :
    literalCount (problem.map forbiddenClause) = instanceSize problem := by
  induction problem with
  | nil => rfl
  | cons t rest ih => simp [literalCount, instanceSize, ih]

theorem flatMap_literalCount_le {α : Type} (xs : List α) (f : α → CNF) (bound : Nat)
    (h : ∀ x ∈ xs, literalCount (f x) ≤ bound) :
    literalCount (xs.flatMap f) ≤ xs.length * bound := by
  induction xs with
  | nil => simp [literalCount]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hr : ∀ y ∈ xs, literalCount (f y) ≤ bound := by
      intro y hy
      exact h y (by simp [hy])
    have ht := ih hr
    simp only [List.flatMap_cons, literalCount_append, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    omega

theorem oneHotCNF_literalCount_le (m d : Nat) :
    literalCount (oneHotCNF m d) ≤ m * ((d + 1) + 2 * ((d + 1) * (d + 1))) := by
  have h := flatMap_literalCount_le (List.finRange m)
    (fun i => exactlyOne (rowVariables d i)) ((d + 1) + 2 * ((d + 1) * (d + 1))) (by
      intro i _
      simpa using exactlyOne_literalCount_le (rowVariables d i))
  simpa [oneHotCNF] using h

theorem encode_literalCount_le {m d : Nat} (problem : Instance m d) :
    literalCount (encode problem) ≤
      m * ((d + 1) + 2 * ((d + 1) * (d + 1))) + instanceSize problem := by
  have h := oneHotCNF_literalCount_le m d
  simp only [encode, literalCount_append, forbiddenClauses_literalCount]
  omega

theorem positiveClause_variable_mem («variables» : List Nat) {l : Literal}
    (h : l ∈ positiveClause «variables») : l.var ∈ «variables» := by
  induction «variables» with
  | nil => simp [positiveClause] at h
  | cons v rest ih =>
      simp only [positiveClause, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · exact List.mem_cons_of_mem v (ih h)

theorem excludeWith_variable_mem (v : Nat) («variables» : List Nat)
    {c : Clause} {l : Literal} (hc : c ∈ excludeWith v «variables») (hl : l ∈ c) :
    l.var = v ∨ l.var ∈ «variables» := by
  induction «variables» with
  | nil => simp [excludeWith] at hc
  | cons w rest ih =>
      simp only [excludeWith, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> simp
      · rcases ih hc with heq | hm
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem w hm)

theorem atMostOne_variable_mem («variables» : List Nat) {c : Clause} {l : Literal}
    (hc : c ∈ atMostOne «variables») (hl : l ∈ c) : l.var ∈ «variables» := by
  induction «variables» with
  | nil => simp [atMostOne] at hc
  | cons v rest ih =>
      simp only [atMostOne, List.mem_append] at hc
      rcases hc with hc | hc
      · rcases excludeWith_variable_mem v rest hc hl with heq | hm
        · simp [heq]
        · exact List.mem_cons_of_mem v hm
      · exact List.mem_cons_of_mem v (ih hc)

theorem exactlyOne_variable_mem («variables» : List Nat) {c : Clause} {l : Literal}
    (hc : c ∈ exactlyOne «variables») (hl : l ∈ c) : l.var ∈ «variables» := by
  simp only [exactlyOne, List.mem_cons] at hc
  rcases hc with rfl | hc
  · exact positiveClause_variable_mem «variables» hl
  · exact atMostOne_variable_mem «variables» hc hl

theorem oneHotCNF_variables_lt (m d : Nat) {c : Clause} {l : Literal}
    (hc : c ∈ oneHotCNF m d) (hl : l ∈ c) : l.var < m * (d + 1) := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
  have hm := exactlyOne_variable_mem (rowVariables d i) hi hl
  obtain ⟨j, _, hj⟩ := List.mem_map.mp hm
  rw [← hj]
  exact atomIndex_lt (i, j)

theorem forbiddenClause_variables_lt {m d : Nat} (t : ForbiddenTuple m d)
    {l : Literal} (h : l ∈ forbiddenClause t) : l.var < m * (d + 1) := by
  obtain ⟨atom, _, rfl⟩ := List.mem_map.mp h
  exact atomIndex_lt atom

/-- Every Boolean identifier is inside the rectangular one-hot array. -/
theorem encode_variables_lt {m d : Nat} (problem : Instance m d)
    {c : Clause} {l : Literal} (hc : c ∈ encode problem) (hl : l ∈ c) :
    l.var < m * (d + 1) := by
  simp only [encode, List.mem_append] at hc
  rcases hc with hc | hc
  · exact oneHotCNF_variables_lt m d hc hl
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
    exact forbiddenClause_variables_lt t hl

end Complexity.CSPSAT
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/LocalConstraint.lean` (module `CobhamLean.Vendor.Complexity.LocalConstraint`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/LocalConstraint.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Finite decision trees give explicit local constraints for a computation row.
They inspect named finite-domain slots and return one finite-domain value.
Encoding a tree produces a finite list of forbidden tuples, never an oracle
predicate or an unexplained unit-cost function.
-/

@[expose] public section

namespace Complexity.LocalConstraint

open CSPSAT

inductive Tree (m d : Nat) where
  | value (v : Fin (d + 1))
  | query (slot : Fin m) (branches : Fin (d + 1) → Tree m d)

def Tree.eval {m d : Nat} (v : Valuation m d) : Tree m d → Fin (d + 1)
  | .value val => val
  | .query slot branches => (branches (v slot)).eval v

def guard {m d : Nat} (atom : Atom m d) (I : Instance m d) : Instance m d :=
  I.map (fun tuple => atom :: tuple)

def Tree.encode {m d : Nat} (target : Fin m) : Tree m d → Instance m d
  | .value val =>
    ((List.finRange (d + 1)).filter (fun other => other != val)).map
      (fun other => [(target, other)])
  | .query slot branches =>
    (List.finRange (d + 1)).flatMap
      (fun value => guard (slot, value) ((branches value).encode target))

theorem satisfied_guard_iff {m d : Nat} (v : Valuation m d)
    (atom : Atom m d) (I : Instance m d) :
    Satisfied v (guard atom I) ↔ (v atom.1 = atom.2 → Satisfied v I) := by
  constructor
  · intro h heq tuple ht
    have hh := h (atom :: tuple) (List.mem_map.mpr ⟨tuple, ht, rfl⟩)
    obtain ⟨a, ha, hd⟩ := hh
    rcases List.mem_cons.mp ha with ha | ha
    · subst a
      exact False.elim (hd heq)
    · exact ⟨a, ha, hd⟩
  · intro h tuple ht
    obtain ⟨rest, hr, rfl⟩ := List.mem_map.mp ht
    by_cases heq : v atom.1 = atom.2
    · obtain ⟨a, ha, hd⟩ := h heq rest hr
      exact ⟨a, List.mem_cons_of_mem atom ha, hd⟩
    · exact ⟨atom, List.mem_cons_self, heq⟩

theorem satisfied_flatMap_iff {m d : Nat} {α : Type}
    (v : Valuation m d) (xs : List α) (f : α → Instance m d) :
    Satisfied v (xs.flatMap f) ↔ ∀ a ∈ xs, Satisfied v (f a) := by
  constructor
  · intro h a ha tuple ht
    exact h tuple (List.mem_flatMap.mpr ⟨a, ha, ht⟩)
  · intro h tuple ht
    obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
    exact h a ha tuple ht

theorem value_encode_correct {m d : Nat} (v : Valuation m d)
    (target : Fin m) (value : Fin (d + 1)) :
    Satisfied v ((Tree.value value).encode target) ↔ v target = value := by
  constructor
  · intro h
    by_cases heq : v target = value
    · exact heq
    have hne := heq
    apply False.elim
    have hm : v target ∈ (List.finRange (d + 1)).filter (fun other => other != value) := by
      simp [hne]
    have hh := h [(target, v target)] (List.mem_map.mpr ⟨v target, hm, rfl⟩)
    obtain ⟨atom, ha, hn⟩ := hh
    simp only [List.mem_singleton] at ha
    subst atom
    exact hn rfl
  · intro h tuple ht
    obtain ⟨other, ho, rfl⟩ := List.mem_map.mp ht
    have hn : other ≠ value := by simpa using (List.mem_filter.mp ho).2
    exact ⟨(target, other), List.mem_cons_self, by simpa [h] using Ne.symm hn⟩

/-- Local constraints exactly express the tree's output equality. -/
theorem encode_correct {m d : Nat} (tree : Tree m d)
    (v : Valuation m d) (target : Fin m) :
    Satisfied v (tree.encode target) ↔ v target = tree.eval v := by
  induction tree with
  | value value => exact value_encode_correct v target value
  | query slot branches ih =>
    simp only [Tree.encode, satisfied_flatMap_iff, List.mem_finRange, true_implies,
      satisfied_guard_iff, ih, Tree.eval]
    constructor
    · intro h
      exact h (v slot) rfl
    · intro h value hv
      simpa [← hv] using h

/-- Each generated tuple consists of a branch path followed by one output atom.
The number and lengths depend only on the finite syntax of the tree. -/
def Tree.leaves {m d : Nat} : Tree m d → Nat
  | .value _ => 1
  | .query _ branches => ((List.finRange (d + 1)).map (fun v => (branches v).leaves)).sum

theorem guard_length {m d : Nat} (a : Atom m d) (I : Instance m d) :
    (guard a I).length = I.length := by simp [guard]

theorem encode_length_le {m d : Nat} (tree : Tree m d) (target : Fin m) :
    (tree.encode target).length ≤ (d + 1) * tree.leaves := by
  induction tree with
  | value value =>
    simpa [Tree.encode, Tree.leaves] using
      List.length_filter_le (fun other : Fin (d + 1) => other != value) (List.finRange (d + 1))
  | query slot branches ih =>
    simp only [Tree.encode, List.length_flatMap, Tree.leaves]
    have h : ∀ xs : List (Fin (d + 1)),
        (xs.map (fun value => (guard (slot, value) ((branches value).encode target)).length)).sum ≤
        (d + 1) * (xs.map (fun value => (branches value).leaves)).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons value rest hr =>
        simp only [List.map_cons, List.sum_cons, guard_length, Nat.mul_add]
        exact Nat.add_le_add (ih value) (by simpa only [guard_length] using hr)
    exact h _

end Complexity.LocalConstraint
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/Tableau.lean` (module `CobhamLean.Vendor.Complexity.Tableau`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/Tableau.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Unroll a finite-row transition system into a finite-domain constraint instance,
then use the proved one-hot translation to obtain CNF. Each transition is an
explicit finite decision tree. This module establishes semantic correctness and
structural bounds, not a Turing-machine implementation or a runtime bound.
-/

@[expose] public section

namespace Complexity.LocalConstraint

def Tree.mapVars {m n d : Nat} (f : Fin m → Fin n) : Tree m d → Tree n d
  | .value val => .value val
  | .query slot branches => .query (f slot) (fun val => (branches val).mapVars f)

theorem Tree.eval_mapVars {m n d : Nat} (tree : Tree m d) (f : Fin m → Fin n)
    (v : CSPSAT.Valuation n d) :
    (tree.mapVars f).eval v = tree.eval (fun i => v (f i)) := by
  induction tree with
  | value value => rfl
  | query slot branches ih => simp [Tree.mapVars, Tree.eval, ih]

@[simp] theorem Tree.mapVars_leaves {m n d : Nat} (tree : Tree m d) (f : Fin m → Fin n) :
    (tree.mapVars f).leaves = tree.leaves := by
  induction tree with
  | value value => rfl
  | query slot branches ih => simp [Tree.mapVars, Tree.leaves, ih]

end Complexity.LocalConstraint

namespace Complexity.Tableau

open Complexity.CSPSAT Complexity.LocalConstraint

abbrev Row (w d : Nat) := Valuation (w + 1) d
abbrev System (w d : Nat) := Fin (w + 1) → Tree (w + 1) d

def next {w d : Nat} (system : System w d) (row : Row w d) : Row w d :=
  fun i => (system i).eval row

def iterate {w d : Nat} (system : System w d) : Nat → Row w d → Row w d
  | 0, row => row
  | time + 1, row => next system (iterate system time row)

/-- Flatten time and cell coordinates into the finite tableau domain. -/
def cell {T w : Nat} (time : Fin (T + 1)) (position : Fin (w + 1)) :
    Fin ((T + 1) * (w + 1)) :=
  ⟨time.val * (w + 1) + position.val, atomIndex_lt (time, position)⟩

theorem cell_injective {T w : Nat} {t t' : Fin (T + 1)} {i i' : Fin (w + 1)}
    (h : cell t i = cell t' i') : t = t' ∧ i = i' := by
  have heq := atomIndex_injective (x := (t, i)) (y := (t', i')) (congrArg Fin.val h)
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

def rowAt {T w d : Nat} (history : Valuation ((T + 1) * (w + 1)) d)
    (time : Fin (T + 1)) : Row w d :=
  fun position => history (cell time position)

def mapTuple {m n d : Nat} (f : Fin m → Fin n) (tuple : ForbiddenTuple m d) :
    ForbiddenTuple n d := tuple.map (fun atom => (f atom.1, atom.2))

def mapInstance {m n d : Nat} (f : Fin m → Fin n) (problem : Instance m d) :
    Instance n d := problem.map (mapTuple f)

theorem mapTuple_correct {m n d : Nat} (f : Fin m → Fin n) (v : Valuation n d)
    (tuple : ForbiddenTuple m d) :
    TupleSatisfied v (mapTuple f tuple) ↔ TupleSatisfied (fun i => v (f i)) tuple := by
  constructor
  · rintro ⟨atom, ha, hne⟩
    obtain ⟨original, horiginal, rfl⟩ := List.mem_map.mp ha
    exact ⟨original, horiginal, hne⟩
  · rintro ⟨atom, ha, hne⟩
    exact ⟨(f atom.1, atom.2), List.mem_map.mpr ⟨atom, ha, rfl⟩, hne⟩

theorem mapInstance_correct {m n d : Nat} (f : Fin m → Fin n) (v : Valuation n d)
    (problem : Instance m d) :
    Satisfied v (mapInstance f problem) ↔ Satisfied (fun i => v (f i)) problem := by
  constructor
  · intro h tuple ht
    apply (mapTuple_correct f v tuple).mp
    exact h _ (List.mem_map.mpr ⟨tuple, ht, rfl⟩)
  · intro h tuple ht
    obtain ⟨original, horiginal, rfl⟩ := List.mem_map.mp ht
    exact (mapTuple_correct f v original).mpr (h original horiginal)

theorem satisfied_append_iff {m d : Nat} (v : Valuation m d) (first second : Instance m d) :
    Satisfied v (first ++ second) ↔ Satisfied v first ∧ Satisfied v second := by
  simp [Satisfied, List.mem_append, or_imp, forall_and]

/-- One time step supplies an output constraint for each cell of the next row. -/
def transitionRow {w d : Nat} (system : System w d) (T : Nat) (time : Fin T) :
    Instance ((T + 1) * (w + 1)) d :=
  (List.finRange (w + 1)).flatMap (fun position =>
    ((system position).mapVars (cell time.castSucc)).encode (cell time.succ position))

def transitions {w d : Nat} (system : System w d) (T : Nat) :
    Instance ((T + 1) * (w + 1)) d :=
  (List.finRange T).flatMap (transitionRow system T)

def problem {w d : Nat} (system : System w d) (T : Nat)
    (initial final : Instance (w + 1) d) : Instance ((T + 1) * (w + 1)) d :=
  mapInstance (cell (0 : Fin (T + 1))) initial ++
    (transitions system T ++ mapInstance (cell (Fin.last T)) final)

theorem transitionRow_correct {w d : Nat} (system : System w d) (T : Nat)
    (history : Valuation ((T + 1) * (w + 1)) d) (time : Fin T) :
    Satisfied history (transitionRow system T time) ↔
      rowAt history time.succ = next system (rowAt history time.castSucc) := by
  simp only [transitionRow, satisfied_flatMap_iff, List.mem_finRange, true_implies,
    LocalConstraint.encode_correct, Tree.eval_mapVars]
  constructor
  · intro h
    funext i
    exact h i
  · intro h i
    exact congrFun h i

theorem transitions_correct {w d : Nat} (system : System w d) (T : Nat)
    (history : Valuation ((T + 1) * (w + 1)) d) :
    Satisfied history (transitions system T) ↔
      ∀ time : Fin T, rowAt history time.succ = next system (rowAt history time.castSucc) := by
  simp [transitions, satisfied_flatMap_iff, List.mem_finRange, transitionRow_correct]

theorem problem_correct {w d : Nat} (system : System w d) (T : Nat)
    (initial final : Instance (w + 1) d) (history : Valuation ((T + 1) * (w + 1)) d) :
    Satisfied history (problem system T initial final) ↔
      Satisfied (rowAt history 0) initial ∧
      (∀ time : Fin T, rowAt history time.succ = next system (rowAt history time.castSucc)) ∧
      Satisfied (rowAt history (Fin.last T)) final := by
  simp only [problem, satisfied_append_iff, mapInstance_correct, transitions_correct]
  rfl

/-- Serialize the genuine iterated computation into a valuation of all cells. -/
def historyOf {w d : Nat} (system : System w d) (T : Nat) (initial : Row w d) :
    Valuation ((T + 1) * (w + 1)) d :=
  fun index => iterate system (index.val / (w + 1)) initial
    ⟨index.val % (w + 1), Nat.mod_lt _ (by omega)⟩

theorem historyOf_row {w d : Nat} (system : System w d) (T : Nat) (initial : Row w d)
    (time : Fin (T + 1)) :
    rowAt (historyOf system T initial) time = iterate system time.val initial := by
  funext i
  have hdiv : (time.val * (w + 1) + i.val) / (w + 1) = time.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt i.isLt]
    simp
  have hmod : (time.val * (w + 1) + i.val) % (w + 1) = i.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  simp [rowAt, historyOf, cell, hdiv, hmod]

theorem rowAt_iterate_of_transitions {w d : Nat} (system : System w d) (T : Nat)
    (history : Valuation ((T + 1) * (w + 1)) d)
    (h : ∀ time : Fin T, rowAt history time.succ = next system (rowAt history time.castSucc))
    (time : Fin (T + 1)) :
    rowAt history time = iterate system time.val (rowAt history 0) := by
  induction time using Fin.induction with
  | zero => rfl
  | succ time ih =>
      exact (h time).trans (congrArg (next system) ih)

/-- The generated CNF is satisfiable exactly when an allowed initial row evolves
in precisely `T` steps to a row satisfying the final constraints. -/
theorem satisfiable_encode_iff {w d : Nat} (system : System w d) (T : Nat)
    (initial final : Instance (w + 1) d) :
    SAT.Satisfiable (CSPSAT.encode (problem system T initial final)) ↔
      ∃ row : Row w d, Satisfied row initial ∧ Satisfied (iterate system T row) final := by
  rw [CSPSAT.satisfiable_encode_iff]
  constructor
  · rintro ⟨history, hhistory⟩
    obtain ⟨hi, ht, hf⟩ := (problem_correct system T initial final history).mp hhistory
    refine ⟨rowAt history 0, hi, ?_⟩
    have hlast := rowAt_iterate_of_transitions system T history ht (Fin.last T)
    rw [hlast] at hf
    exact hf
  · rintro ⟨row, hi, hf⟩
    refine ⟨historyOf system T row, ?_⟩
    apply (problem_correct system T initial final _).mpr
    refine ⟨?_, ?_, ?_⟩
    · simpa only [historyOf_row, Fin.val_zero, iterate] using hi
    · intro time
      simp only [historyOf_row, Fin.val_succ, Fin.val_castSucc, iterate]
    · simpa only [historyOf_row, Fin.val_last] using hf

/-- Sum of the finite decision-tree leaf counts for all cells in one row. -/
def systemLeaves {w d : Nat} (system : System w d) : Nat :=
  ((List.finRange (w + 1)).map (fun position => (system position).leaves)).sum

theorem transitionRow_length_le {w d : Nat} (system : System w d) (T : Nat) (time : Fin T) :
    (transitionRow system T time).length ≤ (d + 1) * systemLeaves system := by
  have h : ∀ positions : List (Fin (w + 1)),
      (positions.flatMap (fun position =>
        ((system position).mapVars (cell time.castSucc)).encode (cell time.succ position))).length ≤
      (d + 1) * (positions.map (fun position => (system position).leaves)).sum := by
    intro positions
    induction positions with
    | nil => simp
    | cons position rest ih =>
      have hp := LocalConstraint.encode_length_le
        ((system position).mapVars (cell time.castSucc)) (cell time.succ position)
      simp only [Tree.mapVars_leaves] at hp
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
        Nat.mul_add]
      exact Nat.add_le_add hp ih
  exact h _

theorem transitions_length_le {w d : Nat} (system : System w d) (T : Nat) :
    (transitions system T).length ≤ T * ((d + 1) * systemLeaves system) := by
  have h := flatMap_length_le (List.finRange T) (transitionRow system T)
    ((d + 1) * systemLeaves system) (by
      intro time _
      exact transitionRow_length_le system T time)
  simpa [transitions] using h

theorem problem_length_le {w d : Nat} (system : System w d) (T : Nat)
    (initial final : Instance (w + 1) d) :
    (problem system T initial final).length ≤
      initial.length + T * ((d + 1) * systemLeaves system) + final.length := by
  have h := transitions_length_le system T
  simp only [problem, List.length_append, mapInstance, List.length_map]
  omega

theorem cnf_length_le {w d : Nat} (system : System w d) (T : Nat)
    (initial final : Instance (w + 1) d) :
    (CSPSAT.encode (problem system T initial final)).length ≤
      ((T + 1) * (w + 1)) * ((d + 1) * (d + 1) + 1) +
      initial.length + T * ((d + 1) * systemLeaves system) + final.length := by
  have hc := CSPSAT.encode_length_le (problem system T initial final)
  have hp := problem_length_le system T initial final
  omega

end Complexity.Tableau
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/RawConstraint.lean` (module `CobhamLean.Vendor.Complexity.RawConstraint`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/RawConstraint.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Natural-number views of finite constraint trees. They expose index arithmetic
for a uniform generator, while retaining the exact forbidden-clause encoding.
-/

@[expose] public section

namespace Complexity.RawConstraint

open LocalConstraint

inductive Tree (d : Nat) where
  | value (v : Fin (d + 1))
  | query (slot : Nat) (branches : Fin (d + 1) → Tree d)

def literal (d slot value : Nat) : SAT.Literal := ⟨slot * (d + 1) + value, false⟩

def Tree.encode {d : Nat} (target : Nat) : Tree d → SAT.CNF
  | .value val =>
    ((List.finRange (d + 1)).filter (fun other => other != val)).map
      (fun other => [literal d target other.val])
  | .query slot branches =>
    (List.finRange (d + 1)).flatMap (fun value =>
      ((branches value).encode target).map (List.cons (literal d slot value.val)))

def ofTree {m d : Nat} (index : Fin m → Nat) : LocalConstraint.Tree m d → Tree d
  | .value val => .value val
  | .query slot branches => .query (index slot) (fun value => ofTree index (branches value))

def clause {m d : Nat} (index : Fin m → Nat) (tuple : CSPSAT.ForbiddenTuple m d) :
    SAT.Clause := tuple.map (fun atom => literal d (index atom.1) atom.2.val)

theorem map_guard {m d : Nat} (index : Fin m → Nat) (atom : CSPSAT.Atom m d)
    (I : CSPSAT.Instance m d) :
    (guard atom I).map (clause index) =
      (I.map (clause index)).map (List.cons (literal d (index atom.1) atom.2.val)) := by
  simp [LocalConstraint.guard, clause, List.map_map]

theorem encode_ofTree {m d : Nat} (tree : LocalConstraint.Tree m d)
    (index : Fin m → Nat) (target : Fin m) :
    (ofTree index tree).encode (index target) = (tree.encode target).map (clause index) := by
  induction tree with
  | value value => simp [ofTree, Tree.encode, LocalConstraint.Tree.encode, clause, List.map_map]
  | query slot branches ih =>
    simp only [ofTree, Tree.encode, LocalConstraint.Tree.encode, List.map_flatMap,
      map_guard, ih]

@[simp] theorem clause_val {m d : Nat} (tuple : CSPSAT.ForbiddenTuple m d) :
    clause Fin.val tuple = CSPSAT.forbiddenClause tuple := rfl

theorem encode_ofTree_val {m d : Nat} (tree : LocalConstraint.Tree m d) (target : Fin m) :
    (ofTree Fin.val tree).encode target.val =
      (tree.encode target).map CSPSAT.forbiddenClause := by
  exact encode_ofTree tree Fin.val target

theorem ofTree_mapVars {m n d : Nat} (tree : LocalConstraint.Tree m d)
    (f : Fin m → Fin n) (index : Fin n → Nat) :
    ofTree index (tree.mapVars f) = ofTree (fun i => index (f i)) tree := by
  induction tree with
  | value value => rfl
  | query slot branches ih =>
    simp only [LocalConstraint.Tree.mapVars, ofTree]
    congr 1
    funext value
    exact ih value

end Complexity.RawConstraint
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/ConstraintEmitter.lean` (module `CobhamLean.Vendor.Complexity.ConstraintEmitter`). Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/ConstraintEmitter.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Compile a finite symbolic decision tree to explicit clause-emission syntax.
Every finite-domain branch is expanded at compile time; all run-time index
arithmetic belongs to the first-order numeric expression language.
-/

@[expose] public section

namespace Complexity.ConstraintEmitter

open StackTableauEmitter

inductive Tree (n d : Nat) where
  | value (v : Fin (d + 1))
  | query (slot : NumExpr n) (branches : Fin (d + 1) → Tree n d)
  | ifLe (left right : NumExpr n) (yes no : Tree n d)

def Tree.eval {n d : Nat} : Tree n d → Env n → RawConstraint.Tree d
  | .value v, _ => .value v
  | .query slot branches, env => .query (slot.eval env) (fun v => (branches v).eval env)
  | .ifLe left right yes no, env =>
    if left.eval env ≤ right.eval env then yes.eval env else no.eval env

/-- Concatenate a statically fixed list of clause programs. -/
def sequence {n : Nat} : List (ClauseProgram n) → ClauseProgram n
  | [] => .skip
  | program :: rest => .seq program (sequence rest)

theorem emit_sequence {n : Nat} (programs : List (ClauseProgram n))
    (input : SAT.Word) (env : Env n) :
    (sequence programs).emit input env = programs.flatMap (fun program => program.emit input env) := by
  induction programs with
  | nil => rfl
  | cons program programs ih => simp [sequence, ih]

def negative {n : Nat} (d : Nat) (slot : NumExpr n) (value : Nat) : LiteralExpr n :=
  ⟨.add (.mul slot (.const (d + 1))) (.const value), false⟩

@[simp] theorem eval_negative {n : Nat} (d : Nat) (slot : NumExpr n) (value : Nat)
    (env : Env n) :
    (negative d slot value).eval env = RawConstraint.literal d (slot.eval env) value := rfl

/-- Carry the negative literals of the branch path to every emitted leaf. -/
def Tree.programWith {n d : Nat} (target : NumExpr n) (path : List (LiteralExpr n)) :
    Tree n d → ClauseProgram n
  | .value v => sequence
    (((List.finRange (d + 1)).filter (fun other => other != v)).map
      (fun other => .clause (path ++ [negative d target other.val])))
  | .query slot branches => sequence
    ((List.finRange (d + 1)).map (fun v =>
      (branches v).programWith target (path ++ [negative d slot v.val])))
  | .ifLe left right yes no =>
    .ifLe left right (yes.programWith target path) (no.programWith target path)

def Tree.program {n d : Nat} (tree : Tree n d) (target : NumExpr n) : ClauseProgram n :=
  tree.programWith target []

theorem Tree.emit_programWith {n d : Nat} (tree : Tree n d) (target : NumExpr n)
    (path : List (LiteralExpr n)) (input : SAT.Word) (env : Env n) :
    (tree.programWith target path).emit input env =
      ((tree.eval env).encode (target.eval env)).map
        (fun clause => path.map (fun literal => literal.eval env) ++ clause) := by
  induction tree generalizing path with
  | value v =>
    simp [programWith, emit_sequence, eval, RawConstraint.Tree.encode,
      List.flatMap_map, List.map_append, ← List.map_eq_flatMap]
  | query slot branches ih =>
    simp only [programWith, emit_sequence, List.flatMap_map, eval,
      RawConstraint.Tree.encode, List.map_flatMap]
    congr 1
    funext v
    rw [ih]
    simp [List.map_map, List.map_append, List.append_assoc]
  | ifLe left right yes no ihYes ihNo =>
    simp only [programWith, ClauseProgram.emit, eval]
    split <;> simp_all

theorem Tree.emit_program {n d : Nat} (tree : Tree n d) (target : NumExpr n)
    (input : SAT.Word) (env : Env n) :
    (tree.program target).emit input env = (tree.eval env).encode (target.eval env) := by
  simpa [program] using tree.emit_programWith target [] input env

end Complexity.ConstraintEmitter
end
end

/-! ## Source file `CobhamLean/Vendor/Complexity/EmitterTools.lean` (module `CobhamLean.Vendor.Complexity.EmitterTools`). 15 standalone occurrence(s) of ['stacks', 'variables'] written with guillemets. Core-only source: compatibility preamble. -/

/-
Copied from the Palomar entry PALOMAR-2026-10-02-000013
(RBarish-UTokyo/NPCompleteness-Lean4, commit 3e603e795b44fedcf7d6dd65b7d1e30547ead925,
file Complexity/EmitterTools.lean), released under the Apache License 2.0;
see licenses/LICENSE-NPCompleteness-Lean4. Changes: import paths renamed
from `Complexity.*` to `CobhamLean.Vendor.Complexity.*`.
-/


section
-- Mathlib-compatibility preamble (generated; see the bundle header)
attribute [-simp] Order.lt_add_one_iff
attribute [-simp] List.ofFn_const
/-!
Structural utilities for first-order CNF emitters: expression renaming and
one-hot clauses. The following identities concern exact output formulas.
-/

@[expose] public section

namespace Complexity.StackTableauEmitter

def NumExpr.rename {n m : Nat} (f : Fin n → Fin m) : NumExpr n → NumExpr m
  | .var i => .var (f i)
  | .const k => .const k
  | .add a b => .add (a.rename f) (b.rename f)
  | .mul a b => .mul (a.rename f) (b.rename f)
  | .sub a b => .sub (a.rename f) (b.rename f)
  | .pred a => .pred (a.rename f)

@[simp] theorem NumExpr.eval_rename {n m : Nat} (expr : NumExpr n)
    (f : Fin n → Fin m) (env : Env m) :
    (expr.rename f).eval env = expr.eval (fun i => env (f i)) := by
  induction expr <;> simp [rename, eval, *]

def NumExpr.lift {n : Nat} (expr : NumExpr n) : NumExpr (n + 1) := expr.rename Fin.succ

@[simp] theorem NumExpr.eval_lift {n : Nat} (expr : NumExpr n) (value : Nat) (env : Env n) :
    expr.lift.eval (extend value env) = expr.eval env := by simp [lift]

def positiveClause {n : Nat} («variables» : List (NumExpr n)) : ClauseProgram n :=
  .clause (variables.map (fun e => ⟨e, true⟩))

def excludeWith {n : Nat} (v : NumExpr n) : List (NumExpr n) → ClauseProgram n
  | [] => .skip
  | w :: rest => .seq (.clause [⟨v, false⟩, ⟨w, false⟩]) (excludeWith v rest)

def atMostOne {n : Nat} : List (NumExpr n) → ClauseProgram n
  | [] => .skip
  | v :: rest => .seq (excludeWith v rest) (atMostOne rest)

def exactlyOne {n : Nat} («variables» : List (NumExpr n)) : ClauseProgram n :=
  .seq (positiveClause «variables») (atMostOne «variables»)

@[simp] theorem emit_positiveClause {n : Nat} («variables» : List (NumExpr n))
    (input : SAT.Word) (env : Env n) :
    (positiveClause «variables»).emit input env =
      [Constraints.positiveClause (variables.map (fun e => e.eval env))] := by
  induction «variables» with
  | nil => rfl
  | cons v rest ih =>
    simp only [positiveClause, ClauseProgram.emit, List.map_cons, Constraints.positiveClause,
      LiteralExpr.eval] at ih ⊢
    have hh := (List.cons.inj ih).1
    rw [hh]

@[simp] theorem emit_excludeWith {n : Nat} (v : NumExpr n) («variables» : List (NumExpr n))
    (input : SAT.Word) (env : Env n) :
    (excludeWith v «variables»).emit input env =
      Constraints.excludeWith (v.eval env) (variables.map (fun e => e.eval env)) := by
  induction «variables» with
  | nil => rfl
  | cons w rest ih => simp [excludeWith, Constraints.excludeWith, LiteralExpr.eval, ih]

@[simp] theorem emit_atMostOne {n : Nat} («variables» : List (NumExpr n))
    (input : SAT.Word) (env : Env n) :
    (atMostOne «variables»).emit input env =
      Constraints.atMostOne (variables.map (fun e => e.eval env)) := by
  induction «variables» with
  | nil => rfl
  | cons v rest ih => simp [atMostOne, Constraints.atMostOne, ih]

@[simp] theorem emit_exactlyOne {n : Nat} («variables» : List (NumExpr n))
    (input : SAT.Word) (env : Env n) :
    (exactlyOne «variables»).emit input env =
      Constraints.exactlyOne (variables.map (fun e => e.eval env)) := by
  simp [exactlyOne, Constraints.exactlyOne]

/-- CNF semantics are unchanged by permutations of clauses. -/
def Equivalent (first second : SAT.CNF) : Prop :=
  ∀ a : SAT.Assignment, SAT.evalCNF a first = true ↔ SAT.evalCNF a second = true

theorem Equivalent.refl (f : SAT.CNF) : Equivalent f f := fun _ => Iff.rfl

theorem Equivalent.trans {f g h : SAT.CNF} (hfg : Equivalent f g) (hgh : Equivalent g h) :
    Equivalent f h := fun a => (hfg a).trans (hgh a)

theorem Equivalent.append {f g h k : SAT.CNF} (hfg : Equivalent f g) (hhk : Equivalent h k) :
    Equivalent (f ++ h) (g ++ k) := by
  intro a
  simp only [SAT.evalCNF_append, Bool.and_eq_true]
  exact and_congr (hfg a) (hhk a)

theorem equivalent_of_membership {f g : SAT.CNF}
    (h : ∀ c, c ∈ f ↔ c ∈ g) : Equivalent f g := by
  intro a
  simp only [SAT.evalCNF, List.all_eq_true]
  constructor
  · intro hf c hc
    exact hf c ((h c).mpr hc)
  · intro hg c hc
    exact hg c ((h c).mp hc)

theorem equivalent_flatMap_finRange {m : Nat} (left : Nat → SAT.CNF)
    (right : Fin m → SAT.CNF) (h : ∀ i : Fin m, Equivalent (left i.val) (right i)) :
    Equivalent ((List.range m).reverse.flatMap left) ((List.finRange m).flatMap right) := by
  intro a
  simp only [CSPSAT.evalCNF_flatMap_iff, List.mem_reverse, List.mem_range,
    List.mem_finRange, true_implies]
  constructor
  · intro hl i
    exact (h i a).mp (hl i.val i.isLt)
  · intro hr i hi
    exact (h ⟨i, hi⟩ a).mpr (hr ⟨i, hi⟩)

theorem Equivalent.satisfiable_iff {f g : SAT.CNF} (h : Equivalent f g) :
    SAT.Satisfiable f ↔ SAT.Satisfiable g := by
  constructor
  · intro ⟨a, ha⟩
    exact ⟨a, (h a).mp ha⟩
  · intro ⟨a, ha⟩
    exact ⟨a, (h a).mpr ha⟩

end Complexity.StackTableauEmitter
end
end

end
