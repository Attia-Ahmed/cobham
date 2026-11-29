/-
Copyright (c) 2026 Attia Ahmed.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/

module

public import Mathlib

/-!
# Cobham's theorem in Lean: main statements

The statements of the main results, each proved by `sorry`. `CobhamLean/Solution.lean` repeats
them verbatim with proofs.

This file imports only Mathlib. Its first part is a verbatim copy of the body of
`CobhamLean/Defs.lean`: every definition the statements mention, directly or through other
definitions (plus one lemma used inside a definition body). The library, and so the Solution,
uses the definitions of `CobhamLean.Defs`, so both sides have the same constants. These are the
definitions a reader must check to trust the statements.

The definitions in the namespace `Complexity` (the machine model, P, NP, reductions, SAT and its
encoding, the SAT verifier) are copied from RBarish-UTokyo/NPCompleteness-Lean4 (commit
3e603e795b44fedcf7d6dd65b7d1e30547ead925; Palomar entry PALOMAR-2026-10-02-000013), files
`Complexity/Machine.lean`, `Complexity/Classes.lean`, `Complexity/SAT.lean`,
`Complexity/StackPair.lean` and `Complexity/SATVerifier.lean`, released under the Apache
License 2.0 (copy in `licenses/LICENSE-NPCompleteness-Lean4`); the only changes are the
docstring of `Complexity.StackPair.decodePair` and a linter option before `Complexity.SAT.SAT`.
Everything else is by Attia Ahmed.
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

end Complexity

namespace Complexity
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

end Tape
end Complexity

namespace Complexity

/-- An instruction: `halt b` (`true` accepts), or write, move, and enter state `next`. -/
inductive Instruction (states : Nat) where
  | halt (decision : Bool)
  | step (write : Symbol) (move : Move) (next : Fin states)
  deriving DecidableEq, Repr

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

/-- Binary words. -/
abbrev Word := List Bool

/-- A language (decision problem): a set of binary words. -/
abbrev Language := Word → Prop

/-- The bound `c * (n + 1) ^ k`. Every polynomial in `n` with natural coefficients
is at most such a bound, so these bounds express polynomial time and length.
`Nat.pow` is written out so that this term is the same when Mathlib is imported. -/
def powerBound (coefficient exponent inputSize : Nat) : Nat :=
  coefficient * Nat.pow (inputSize + 1) exponent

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

end Complexity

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

/-- The code of a list: its length in unary, then the codes of its elements. -/
def writeList {α : Type} (enc : α → Word) (xs : List α) : Word :=
  writeNat xs.length ++ writeValues enc xs

/-- Parse a list, as written by `writeList`. -/
def readList {α : Type} (parse : Parser α) : Parser (List α) := fun input => do
  let (n, rest) ← readNat input
  readMany parse n rest

/-- The code of a literal: its sign bit (`true` if positive), then its index in unary. -/
def encodeLiteral (l : Literal) : Word :=
  l.positive :: writeNat l.var

/-- Parse a literal, as written by `encodeLiteral`. -/
def readLiteral : Parser Literal
  | [] => none
  | sign :: rest => do
      let (v, tail) ← readNat rest
      pure (⟨v, sign⟩, tail)

/-- The code of a clause: the list of its literals. -/
def encodeClause : Clause → Word := writeList encodeLiteral

/-- Parse a clause, as written by `encodeClause`. -/
def readClause : Parser Clause := readList readLiteral

/-- The code of a CNF formula: the list of its clauses. -/
def encode : CNF → Word := writeList encodeClause

/-- Parse a formula, as written by `encode`. -/
def readCNF : Parser CNF := readList readClause

/-- Decode a whole word as a formula: `none` unless the word is exactly the code
`encode f` of a formula `f`, in which case the result is `some f`. -/
def decode (input : Word) : Option CNF :=
  match readCNF input with
  | some (f, []) => some f
  | _ => none

set_option linter.dupNamespace false in
/-- SAT: the words `encode f` with `f` satisfiable (no other word is in SAT). -/
def SAT (input : Word) : Prop :=
  ∃ f, encode f = input ∧ Satisfiable f

/-- 3-SAT: the words `encode f` with `f` satisfiable and `IsThreeCNF f`. -/
def ThreeSAT (input : Word) : Prop :=
  ∃ f, encode f = input ∧ IsThreeCNF f ∧ Satisfiable f

end Complexity.SAT

namespace Complexity.StackPair

/-- The inverse of `pairWords`: read `|x|` in unary, then split off `x`; `none` if the word
is not of that form. -/
def decodePair (word : List Bool) : Option (List Bool × List Bool) :=
  match SAT.readNat word with
  | none => none
  | some (n, rest) => if n ≤ rest.length then some (rest.take n, rest.drop n) else none

end Complexity.StackPair

namespace Complexity.SATVerifier

open Complexity.SAT

/-- Interpret a finite certificate as an assignment, defaulting to false. -/
def assignment (certificate : Word) : Assignment :=
  fun i => certificate[i]?.getD false

/-- Decode a word and check its clauses under the finite certificate. -/
def verify (input certificate : Word) : Bool :=
  match decode input with
  | none => false
  | some f => evalCNF (assignment certificate) f

end Complexity.SATVerifier

namespace PNP.Machine

open Complexity

/-- The proposition **P = NP** for this machine model (a `def`; never asserted). -/
def PEqNP : Prop := InP = InNP

end PNP.Machine

namespace PNP.Machine.Pairing

open Complexity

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

end PNP.Machine.Pairing

namespace PNP.Machine.Arith

open Complexity PNP.Machine.Pairing

/-- The case split on the first bit of a word. -/
def headCase {A : Type} (x : Word) (e z o : A) : A :=
  match x with
  | [] => e
  | false :: _ => z
  | true :: _ => o

end PNP.Machine.Arith

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith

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

end PNP.Machine.CobhamFP

namespace PNP.Machine.CobhamFP.Levin

open Complexity PNP.Machine

/-- The `i`-th word in length-then-binary order: the binary digits of `i + 1`, least
significant first, without the leading one. -/
def wordOfNat (i : ℕ) : Word := (Nat.bits (i + 1)).dropLast

/-- The intended value: the one-bit indicator of SAT (classical decision, as in
`pEqNP_iff_cobham_sat`). -/
noncomputable def satBit (φ : Word) : Word := [@decide (SAT.SAT φ) (Classical.propDecidable _)]

end PNP.Machine.CobhamFP.Levin

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith

/-- Base value of the clamped recursion: `g y` truncated to `|k (pairWords [] y)|`. -/
def clampG (g k : Word → Word) (y : Word) : Word := (g y).take (k (pairWords [] y)).length

/-- Step of the clamped recursion with the bit `b`: on `z = pairWords x (pairWords y a)`, the
value `h z` truncated to `|k (pairWords (b :: x) y)|`. -/
def clampH (b : Bool) (h k : Word → Word) (z : Word) : Word :=
  (h z).take (k (pairWords (b :: pairFst z) (pairFst (pairSnd z)))).length

/-- Clamped limited recursion on notation: `recNotation` with every value truncated to the
length of the bounding function. -/
def clampRec (g h₀ h₁ k : Word → Word) (y : Word) : Word → Word :=
  recNotation (clampG g k) (clampH false h₀ k) (clampH true h₁ k) y

/-- Syntactic Cobham programs: one constructor per constructor of `Cobham`. -/
inductive WTerm
  | id
  | nil
  | cons (b : Bool)
  | fst
  | snd
  | smash
  | comp (f g : WTerm)
  | pair (f g : WTerm)
  | lrn (g h₀ h₁ k : WTerm)
  deriving DecidableEq, Repr

end PNP.Machine.CobhamFP

namespace PNP.Machine.CobhamFP
namespace WTerm

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith

/-- The universal evaluator. `lrn` is evaluated with the clamped rule `clampRec`. -/
def eval : WTerm → Word → Word
  | id => fun x => x
  | nil => fun _ => []
  | cons b => fun x => b :: x
  | fst => pairFst
  | snd => pairSnd
  | smash => CobhamFP.smash
  | comp f g => fun x => f.eval (g.eval x)
  | pair f g => fun x => pairWords (f.eval x) (g.eval x)
  | lrn g h₀ h₁ k => fun w => clampRec g.eval h₀.eval h₁.eval k.eval (pairSnd w) (pairFst w)

/-- Decode one term from the front of a word, with fuel bounding the number of nodes on a
branch; returns the term and the rest of the word. -/
def decodeAux : ℕ → Word → Option (WTerm × Word)
  | 0, _ => none
  | _ + 1, false :: false :: false :: false :: r => some (id, r)
  | _ + 1, false :: false :: false :: true :: r => some (nil, r)
  | _ + 1, false :: false :: true :: false :: r => some (cons false, r)
  | _ + 1, false :: false :: true :: true :: r => some (cons true, r)
  | _ + 1, false :: true :: false :: false :: r => some (fst, r)
  | _ + 1, false :: true :: false :: true :: r => some (snd, r)
  | _ + 1, false :: true :: true :: false :: r => some (smash, r)
  | n + 1, false :: true :: true :: true :: r =>
    (decodeAux n r).bind fun p => (decodeAux n p.2).map fun q => (comp p.1 q.1, q.2)
  | n + 1, true :: false :: false :: false :: r =>
    (decodeAux n r).bind fun p => (decodeAux n p.2).map fun q => (pair p.1 q.1, q.2)
  | n + 1, true :: false :: false :: true :: r =>
    (decodeAux n r).bind fun p => (decodeAux n p.2).bind fun q =>
      (decodeAux n q.2).bind fun u => (decodeAux n u.2).map fun v =>
        (lrn p.1 q.1 u.1 v.1, v.2)
  | _ + 1, _ => none

/-- Decode a whole word: one term, nothing left over. -/
def decode (w : Word) : Option WTerm :=
  match decodeAux w.length w with
  | some (t, []) => some t
  | _ => none

/-- The `i`-th term: decode the `i`-th word, defaulting to `id`. -/
def ofNat (i : ℕ) : WTerm := (decode (Levin.wordOfNat i)).getD id

end WTerm
end PNP.Machine.CobhamFP

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith

/-- Spend `c` units of the budget `n`, failing if `c > n`. -/
def tick (c n : ℕ) : Option ℕ := if c ≤ n then some (n - c) else none

/-- A clocked computation: input and budget to value and unspent budget. -/
abbrev Clocked := Word → ℕ → Option (Word × ℕ)

/-- One clamped recursion value from a step value: call the bound `K` at `z` and truncate. -/
def clampStep (K : Clocked) (z : Word) (p : Word × ℕ) : Option (Word × ℕ) :=
  (K z p.2).map fun r => (p.1.take r.1.length, r.2)

/-- Clocked clamped recursion on notation: each round is charged `1`, then the step function
and the bound. -/
def recSteps (G H₀ H₁ K : Clocked) (y : Word) : Word → ℕ → Option (Word × ℕ)
  | [], n => (G y n).bind (clampStep K (pairWords [] y))
  | b :: x, n => (recSteps G H₀ H₁ K y x n).bind fun p => (tick 1 p.2).bind fun m =>
      ((cond b H₁ H₀) (pairWords x (pairWords y p.1)) m).bind
        (clampStep K (pairWords (b :: x) y))

end PNP.Machine.CobhamFP

namespace PNP.Machine.CobhamFP
namespace WTerm

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith

/-- A base function, charged `1 + |x| + |f x|`. -/
def leaf (f : Word → Word) : Clocked := fun x n =>
  (tick (1 + x.length + (f x).length) n).map fun m => (f x, m)

/-- The step-counting clocked evaluator: budget threaded through the computation. -/
def run : WTerm → Clocked
  | id => leaf fun x => x
  | nil => leaf fun _ => []
  | cons b => leaf fun x => b :: x
  | fst => leaf pairFst
  | snd => leaf pairSnd
  | smash => leaf CobhamFP.smash
  | comp f g => fun x n => (tick (1 + x.length) n).bind fun m =>
      (g.run x m).bind fun p => f.run p.1 p.2
  | pair f g => fun x n => (tick (1 + x.length) n).bind fun m =>
      (f.run x m).bind fun p => (g.run x p.2).bind fun q =>
        (tick (pairWords p.1 q.1).length q.2).map fun r => (pairWords p.1 q.1, r)
  | lrn g h₀ h₁ k => fun w n => (tick (1 + w.length) n).bind fun m =>
      recSteps g.run h₀.run h₁.run k.run (pairSnd w) (pairFst w) m

/-- The step-counting clocked evaluator, value only. -/
def evalSteps (fuel : ℕ) (t : WTerm) (x : Word) : Option Word := (t.run x fuel).map Prod.fst

end WTerm
end PNP.Machine.CobhamFP

namespace PNP.Machine.CobhamFP.SafeRec

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith

/-- Safe-recursion terms of type `(n;s)`: `n` normal, then `s` safe arguments. -/
inductive SafeTerm : ℕ → ℕ → Type
  | zero : SafeTerm 0 0
  | s0 : SafeTerm 0 1
  | s1 : SafeTerm 0 1
  | p : SafeTerm 0 1
  | cnd : SafeTerm 0 4
  | proj (n s : ℕ) (i : Fin (n + s)) : SafeTerm n s
  | scomp {n s k l : ℕ} (h : SafeTerm k l) (rs : Fin k → SafeTerm n 0)
      (ts : Fin l → SafeTerm n s) : SafeTerm n s
  | srec {n s : ℕ} (g : SafeTerm n s) (h₀ h₁ : SafeTerm (n + 1) (s + 1)) : SafeTerm (n + 1) s

/-- The recursion pattern of `srec` on the recursion word: `[] ↦ G`, `b :: y ↦ H b y (rec y)`. -/
def srecFold (G : Word) (H : Bool → Word → Word → Word) : Word → Word
  | [] => G
  | b :: y => H b y (srecFold G H y)

/-- The evaluator, as `kernel.bc_eval`. -/
def eval : {n s : ℕ} → SafeTerm n s → (Fin n → Word) → (Fin s → Word) → Word
  | _, _, .zero, _, _ => []
  | _, _, .s0, _, ys => false :: ys 0
  | _, _, .s1, _, ys => true :: ys 0
  | _, _, .p, _, ys => (ys 0).tail
  | _, _, .cnd, _, ys => headCase (ys 0) (ys 1) (ys 2) (ys 3)
  | _, _, .proj _ _ i, xs, ys => Fin.append xs ys i
  | _, _, .scomp h rs ts, xs, ys =>
      eval h (fun j => eval (rs j) xs Fin.elim0) (fun j => eval (ts j) xs ys)
  | _, _, .srec g h₀ h₁, xs, ys =>
      srecFold (eval g (Fin.tail xs) ys)
        (fun b y acc => bif b then eval h₁ (Fin.cons y (Fin.tail xs)) (Fin.snoc ys acc)
          else eval h₀ (Fin.cons y (Fin.tail xs)) (Fin.snoc ys acc)) (xs 0)

/-- The `i`-th argument of a tuple of `m`: `pairSnd` `i` times, then `pairFst` unless `i` is
the last index. -/
def decArg : (m : ℕ) → Fin m → Word → Word
  | 1, _, w => w
  | _ + 2, ⟨0, _⟩, w => pairFst w
  | m + 2, ⟨i + 1, h⟩, w => decArg (m + 1) ⟨i, Nat.lt_of_succ_lt_succ h⟩ (pairSnd w)

/-- The decoded safe-term function on one word: normal arguments first, then safe ones. -/
def evalW {n s : ℕ} (t : SafeTerm n s) (w : Word) : Word :=
  eval t (fun i => decArg (n + s) (Fin.castAdd s i) w) (fun j => decArg (n + s) (Fin.natAdd n j) w)

end PNP.Machine.CobhamFP.SafeRec

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith

/-- `Option Word` as a word: `none ↦ []`, `some v ↦ true :: v`. -/
def optWord : Option Word → Word
  | none => []
  | some v => true :: v

/-- The universal step-clocked interpreter as a word function. -/
def universalSteps (w : Word) : Word :=
  optWord (WTerm.evalSteps (pairSnd (pairSnd w)).length
    ((WTerm.decode (pairFst w)).getD WTerm.id) (pairFst (pairSnd w)))

end PNP.Machine.CobhamFP

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing

/-- `CobhamDepth k f`: `f` has a Cobham derivation of depth `≤ k`. -/
inductive CobhamDepth : ℕ → (Word → Word) → Prop
  | id (k : ℕ) : CobhamDepth k fun x => x
  | nil (k : ℕ) : CobhamDepth k fun _ => []
  | cons (k : ℕ) (b : Bool) : CobhamDepth k fun x => b :: x
  | fst (k : ℕ) : CobhamDepth k pairFst
  | snd (k : ℕ) : CobhamDepth k pairSnd
  | smash (k : ℕ) : CobhamDepth k smash
  | comp {k : ℕ} {f g : Word → Word} : CobhamDepth k f → CobhamDepth k g →
      CobhamDepth (k + 1) fun x => f (g x)
  | pair {k : ℕ} {f g : Word → Word} : CobhamDepth k f → CobhamDepth k g →
      CobhamDepth (k + 1) fun x => pairWords (f x) (g x)
  | lrn {k : ℕ} {g h₀ h₁ b : Word → Word} : CobhamDepth k g → CobhamDepth k h₀ →
      CobhamDepth k h₁ → CobhamDepth k b →
      (∀ x y, (recNotation g h₀ h₁ y x).length ≤ (b (pairWords x y)).length) →
      CobhamDepth (k + 1) fun w => recNotation g h₀ h₁ (pairSnd w) (pairFst w)

end PNP.Machine.CobhamFP

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith

/-- Read off the value of `universalSteps`: `[] ↦ []` (budget exhausted), `true :: v ↦ v`. -/
def optDecode (w : Word) : Word := w.tail

/-- The polynomial clock `1^{a (|x| + 1)^e}`. -/
def clockWord (a e : ℕ) (x : Word) : Word := List.replicate (powerBound a e x.length) true

/-- The universal reader: interpreter followed by `optDecode`. -/
def univOut (w : Word) : Word := optDecode (universalSteps w)

end PNP.Machine.CobhamFP

namespace PNP.Machine.CobhamFP.Levin

open Complexity PNP.Machine PNP.Machine.Pairing PNP.Machine.Arith

/-- Run term `i` on `φ` with `fuel` steps; `true` iff it returns a certificate accepted by the
SAT verifier. -/
def tryTerm (φ : Word) (fuel i : ℕ) : Bool :=
  match WTerm.evalSteps fuel (WTerm.ofNat i) φ with
  | some v => SATVerifier.verify φ v
  | none => false

/-- **Clocked search over Cobham terms**: terms `i < |φ| + C`, each with budget
`C (|φ| + 1)^K`; `[true]` iff some term outputs a certificate accepted by the verifier. -/
def levinT (C K : ℕ) (φ : Word) : Word :=
  [(List.range (φ.length + C)).any fun i => tryTerm φ (powerBound C K φ.length) i]

end PNP.Machine.CobhamFP.Levin

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine PNP.Machine.Pairing

/-- The one-bit indicator of a language (classical decision). -/
noncomputable def indicator (L : Language) (x : Word) : Word :=
  [@decide (L x) (Classical.propDecidable _)]

end PNP.Machine.CobhamFP

namespace PNP.Machine.CobhamFP

open Complexity PNP.Machine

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

end PNP.Machine.CobhamFP

namespace PNP.Machine.Atom

open Complexity Complexity.SAT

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

end PNP.Machine.Atom

namespace PNP.Machine.Schaefer

/-- The big-endian value of a bit list: `bitsVal [a, b, c] = 4a + 2b + c`. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat * 2 ^ l.length + bitsVal l

theorem bitsVal_lt : ∀ l : List Bool, bitsVal l < 2 ^ l.length := by
  intro l
  induction l with
  | nil => simp [bitsVal]
  | cons b l h =>
    have hb : b.toNat ≤ 1 := by cases b <;> simp
    simp only [bitsVal, List.length_cons, pow_succ]
    nlinarith

/-- A Boolean relation of arity at most `3`, given by its truth table. -/
structure BRel where
  /-- The arity. -/
  arity : ℕ
  arity_le : arity ≤ 3
  /-- The truth table, indexed by `bitsVal`. -/
  table : Fin (2 ^ arity) → Bool

/-- Membership of a bit tuple in a relation (`false` on tuples of the wrong length). -/
def BRel.eval (R : BRel) (t : List Bool) : Bool :=
  if h : t.length = R.arity then R.table ⟨bitsVal t, h ▸ bitsVal_lt t⟩ else false

/-- A Boolean template: a finite list of relations of arity at most `3`. -/
abbrev Template := List BRel

/-- **Positive 1-in-3-SAT**: positive 1-in-3, `{001, 010, 100}`, with the table `oneInThree` of
`Machine/SizeCurve.lean`. -/
def atomRel : BRel := ⟨3, le_rfl, CobhamFP.oneInThree⟩

/-- Positive 1-in-3-SAT template `{oneInThree}`. -/
def atomΓ : Template := [atomRel]

end PNP.Machine.Schaefer

namespace PNP.Machine.BoolLP

open Complexity Complexity.SAT PNP.Machine PNP.Machine.Schaefer PNP.Machine.Atom

/-- The `j`-th column of the matrix whose rows are `rows`. -/
def column {m : ℕ} (rows : Fin m → List Bool) (j : ℕ) : Fin m → Bool :=
  fun i => (rows i).getD j false

/-- The `m`-ary operation `f` preserves `R`: for any `m` tuples of `R` (the rows), the tuple
obtained by applying `f` to each column is in `R`. -/
def PreservesN (m : ℕ) (f : (Fin m → Bool) → Bool) (R : BRel) : Prop :=
  ∀ rows : Fin m → List Bool, (∀ i, R.eval (rows i) = true) →
    R.eval ((List.range R.arity).map fun j => f (column rows j)) = true

/-- `f` is an `m`-ary polymorphism of `Γ`. -/
def PolN (m : ℕ) (Γ : Template) (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ R ∈ Γ, PreservesN m f R

end PNP.Machine.BoolLP

/-! ## Main statements -/

open Complexity PNP.Machine PNP.Machine.CobhamFP

/-! ### Cobham's theorem: Cobham's class is the class of polynomial-time word functions -/

/-- **Cobham's theorem.** A word function is in Cobham's class (`PNP.Machine.CobhamFP.Cobham`:
identity, `[]`, the successors, the pairing projections and `smash`, closed under composition,
pairing and limited recursion on notation) iff it is computed in polynomial time by a machine
of the model `Complexity.Machine` (`Complexity.PolyTime`). -/
theorem CobhamLean.cobham_iff_polyTime : ∀ {f : Word → Word}, Cobham f ↔ PolyTime f := by
  sorry

/-- **Languages.** `L ∈ P` iff its one-bit indicator is in Cobham's class. -/
theorem CobhamLean.inP_iff_cobham :
    ∀ L : Language, InP L ↔ Cobham (fun x => [@decide (L x) (Classical.propDecidable _)]) := by
  sorry

/-! ### Programs: Cobham terms and Bellantoni–Cook safe recursion -/

/-- Cobham's class is exactly the class of functions denoted by Cobham terms. -/
theorem CobhamLean.cobham_iff_exists_wterm :
    ∀ {f : Word → Word}, Cobham f ↔ ∃ t : WTerm, t.eval = f := by
  sorry

/-- **Safe recursion is sound**: every two-tier (Bellantoni–Cook) safe-recursion term denotes a
function in Cobham's class. -/
theorem CobhamLean.safe_to_cobham :
    ∀ {n s : ℕ} (t : SafeRec.SafeTerm n s), Cobham (SafeRec.evalW t) := by
  sorry

/-! ### The universal interpreter and the normal form -/

/-- The universal step-clocked interpreter of Cobham terms runs in polynomial time. -/
theorem CobhamLean.polyTime_universalSteps : PolyTime universalSteps := by
  sorry

/-- **Normal form.** Every function of Cobham's class is the universal interpreter applied to
(code, input, polynomial clock). -/
theorem CobhamLean.cobham_iff_normalForm :
    ∀ {f : Word → Word}, Cobham f ↔ ∃ (c : Word) (a e : ℕ), ∀ x,
      f x = optDecode (universalSteps (pairWords c (pairWords x (clockWord a e x)))) := by
  sorry

/-- **Normal form with bounded nesting depth**: one interpreter of fixed recursion depth `K`. -/
theorem CobhamLean.exists_depth_normalForm :
    ∃ K, CobhamDepth K univOut ∧ ∀ f : Word → Word, Cobham f →
      ∃ (c : Word) (a e : ℕ), ∀ x, f x = univOut (pairWords c (pairWords x (clockWord a e x))) := by
  sorry

/-! ### Levin's universal search over Cobham terms -/

/-- Each clocked Levin search `levinT C K` is in Cobham's class. -/
theorem CobhamLean.cobham_levinT : ∀ C K : ℕ, Cobham (Levin.levinT C K) := by
  sorry

/-- **Levin optimality**: if `P = NP`, some clocked Levin search decides SAT. -/
theorem CobhamLean.levinT_optimality :
    PEqNP → ∃ C K, ∀ φ, Levin.levinT C K φ = Levin.satBit φ := by
  sorry

/-! ### Positive 1-in-3-SAT: reductions and NP-completeness -/

/-- Every NP language reduces to positive 1-in-3-SAT (Cook–Levin, then a clause gadget). -/
theorem CobhamLean.polyRed_oneInThreeSAT :
    ∀ {L : Language}, InNP L → PolyRed L PNP.Machine.Atom.OneInThreeSAT := by
  sorry

/-- 3-SAT reduces to positive 1-in-3-SAT. -/
theorem CobhamLean.threeSAT_polyRed_oneInThreeSAT :
    PolyRed SAT.ThreeSAT PNP.Machine.Atom.OneInThreeSAT := by
  sorry

/-- **Positive 1-in-3-SAT is NP-complete.** -/
theorem CobhamLean.oneInThreeSAT_np_complete : NPComplete PNP.Machine.Atom.OneInThreeSAT := by
  sorry

/-- If `P = NP`, positive 1-in-3-SAT is decided by a Cobham reduction to SAT followed by Levin search. -/
theorem CobhamLean.pEqNP_oneInThreeSAT_levin :
    PEqNP → ∃ (r : Word → Word) (C K : ℕ), Cobham r ∧
      (∀ x, PNP.Machine.Atom.OneInThreeSAT x ↔ SAT.SAT (r x)) ∧
      Cobham (fun x => Levin.levinT C K (r x)) ∧
      ∀ x, indicator PNP.Machine.Atom.OneInThreeSAT x = Levin.levinT C K (r x) := by
  sorry

/-- **The polymorphisms of the 1-in-3 relation are the projections.** -/
theorem CobhamLean.polN_atomΓ_eq_proj :
    ∀ {n : ℕ} {f : (Fin n → Bool) → Bool},
      PNP.Machine.BoolLP.PolN n PNP.Machine.Schaefer.atomΓ f → ∃ i, f = fun x => x i := by
  sorry

/-! ### Statements equivalent to `P = NP`, stated in the framework (not results about P vs NP) -/

/-- `P = NP` iff the indicator of SAT is in Cobham's class. -/
theorem CobhamLean.pEqNP_iff_cobham_sat :
    PEqNP ↔ Cobham (fun x => [@decide (SAT.SAT x) (Classical.propDecidable _)]) := by
  sorry

/-- `P = NP` iff some clocked Levin search decides SAT. -/
theorem CobhamLean.pEqNP_iff_exists_levinT :
    PEqNP ↔ ∃ C K, ∀ φ, Levin.levinT C K φ = Levin.satBit φ := by
  sorry

