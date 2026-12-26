module
public import Hamming.Exhaust

@[expose] public section
/-!
A query marks third columns for which two specified outside points have
different distances to every row. The last coordinate of either point
may be a fixed letter below k-4 or the third letter in a specified row.
-/
namespace Hamming.Equality

open Mask

abbrev Word := List ℕ
abbrev Task := Word × ℕ × List Word
abbrev Batch := List Task
def rows (A B C : Word) := A.zip (B.zip C)
def output (A : Word) (qs : Batch) : List (List Row) :=
  qs.flatMap fun q => q.2.2.map (rows A q.1)

/-- The row-equality mask, taking a disjunction over the first n letters. -/
def coinc (k r s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (plane k r n &&& plane k s n) ||| coinc k r s n

def choosePlane (k r p : ℕ) := if p < 9 then plane k r p else coinc k r (p-9) k

def ready (k r p : ℕ) : ℕ :=
  match r,p with
  | 0,0 => choosePlane k 0 0
  | 0,1 => choosePlane k 0 1
  | 0,2 => choosePlane k 0 2
  | 0,3 => choosePlane k 0 3
  | 0,4 => choosePlane k 0 4
  | 0,9 => choosePlane k 0 9
  | 0,10 => choosePlane k 0 10
  | 0,11 => choosePlane k 0 11
  | 0,12 => choosePlane k 0 12
  | 0,13 => choosePlane k 0 13
  | 0,14 => choosePlane k 0 14
  | 0,15 => choosePlane k 0 15
  | 0,16 => choosePlane k 0 16
  | 0,17 => choosePlane k 0 17
  | 1,0 => choosePlane k 1 0
  | 1,1 => choosePlane k 1 1
  | 1,2 => choosePlane k 1 2
  | 1,3 => choosePlane k 1 3
  | 1,4 => choosePlane k 1 4
  | 1,9 => choosePlane k 1 9
  | 1,10 => choosePlane k 1 10
  | 1,11 => choosePlane k 1 11
  | 1,12 => choosePlane k 1 12
  | 1,13 => choosePlane k 1 13
  | 1,14 => choosePlane k 1 14
  | 1,15 => choosePlane k 1 15
  | 1,16 => choosePlane k 1 16
  | 1,17 => choosePlane k 1 17
  | 2,0 => choosePlane k 2 0
  | 2,1 => choosePlane k 2 1
  | 2,2 => choosePlane k 2 2
  | 2,3 => choosePlane k 2 3
  | 2,4 => choosePlane k 2 4
  | 2,9 => choosePlane k 2 9
  | 2,10 => choosePlane k 2 10
  | 2,11 => choosePlane k 2 11
  | 2,12 => choosePlane k 2 12
  | 2,13 => choosePlane k 2 13
  | 2,14 => choosePlane k 2 14
  | 2,15 => choosePlane k 2 15
  | 2,16 => choosePlane k 2 16
  | 2,17 => choosePlane k 2 17
  | 3,0 => choosePlane k 3 0
  | 3,1 => choosePlane k 3 1
  | 3,2 => choosePlane k 3 2
  | 3,3 => choosePlane k 3 3
  | 3,4 => choosePlane k 3 4
  | 3,9 => choosePlane k 3 9
  | 3,10 => choosePlane k 3 10
  | 3,11 => choosePlane k 3 11
  | 3,12 => choosePlane k 3 12
  | 3,13 => choosePlane k 3 13
  | 3,14 => choosePlane k 3 14
  | 3,15 => choosePlane k 3 15
  | 3,16 => choosePlane k 3 16
  | 3,17 => choosePlane k 3 17
  | 4,0 => choosePlane k 4 0
  | 4,1 => choosePlane k 4 1
  | 4,2 => choosePlane k 4 2
  | 4,3 => choosePlane k 4 3
  | 4,4 => choosePlane k 4 4
  | 4,9 => choosePlane k 4 9
  | 4,10 => choosePlane k 4 10
  | 4,11 => choosePlane k 4 11
  | 4,12 => choosePlane k 4 12
  | 4,13 => choosePlane k 4 13
  | 4,14 => choosePlane k 4 14
  | 4,15 => choosePlane k 4 15
  | 4,16 => choosePlane k 4 16
  | 4,17 => choosePlane k 4 17
  | 5,0 => choosePlane k 5 0
  | 5,1 => choosePlane k 5 1
  | 5,2 => choosePlane k 5 2
  | 5,3 => choosePlane k 5 3
  | 5,4 => choosePlane k 5 4
  | 5,9 => choosePlane k 5 9
  | 5,10 => choosePlane k 5 10
  | 5,11 => choosePlane k 5 11
  | 5,12 => choosePlane k 5 12
  | 5,13 => choosePlane k 5 13
  | 5,14 => choosePlane k 5 14
  | 5,15 => choosePlane k 5 15
  | 5,16 => choosePlane k 5 16
  | 5,17 => choosePlane k 5 17
  | 6,0 => choosePlane k 6 0
  | 6,1 => choosePlane k 6 1
  | 6,2 => choosePlane k 6 2
  | 6,3 => choosePlane k 6 3
  | 6,4 => choosePlane k 6 4
  | 6,9 => choosePlane k 6 9
  | 6,10 => choosePlane k 6 10
  | 6,11 => choosePlane k 6 11
  | 6,12 => choosePlane k 6 12
  | 6,13 => choosePlane k 6 13
  | 6,14 => choosePlane k 6 14
  | 6,15 => choosePlane k 6 15
  | 6,16 => choosePlane k 6 16
  | 6,17 => choosePlane k 6 17
  | 7,0 => choosePlane k 7 0
  | 7,1 => choosePlane k 7 1
  | 7,2 => choosePlane k 7 2
  | 7,3 => choosePlane k 7 3
  | 7,4 => choosePlane k 7 4
  | 7,9 => choosePlane k 7 9
  | 7,10 => choosePlane k 7 10
  | 7,11 => choosePlane k 7 11
  | 7,12 => choosePlane k 7 12
  | 7,13 => choosePlane k 7 13
  | 7,14 => choosePlane k 7 14
  | 7,15 => choosePlane k 7 15
  | 7,16 => choosePlane k 7 16
  | 7,17 => choosePlane k 7 17
  | 8,0 => choosePlane k 8 0
  | 8,1 => choosePlane k 8 1
  | 8,2 => choosePlane k 8 2
  | 8,3 => choosePlane k 8 3
  | 8,4 => choosePlane k 8 4
  | 8,9 => choosePlane k 8 9
  | 8,10 => choosePlane k 8 10
  | 8,11 => choosePlane k 8 11
  | 8,12 => choosePlane k 8 12
  | 8,13 => choosePlane k 8 13
  | 8,14 => choosePlane k 8 14
  | 8,15 => choosePlane k 8 15
  | 8,16 => choosePlane k 8 16
  | 8,17 => choosePlane k 8 17
  | r,p => choosePlane k r p

theorem ready_eq (k r p : ℕ) : ready k r p = choosePlane k r p := by
  unfold ready
  split <;> rfl

def acceptRow (all X Y u v : ℕ) : ℕ :=
  if u = v then
    if u = 0 then 0 else X ^^^ Y
  else if u = 0 then
    if v = 1 then all ^^^ (X ||| Y) else all ^^^ X
  else if v = 0 then
    if u = 1 then all ^^^ (X ||| Y) else all ^^^ Y
  else if u = v+1 then all ^^^ (X &&& (all ^^^ Y))
  else if v = u+1 then all ^^^ (Y &&& (all ^^^ X))
  else all

def sieve (k x y z w i j : ℕ) : Word → Word → ℕ → ℕ
  | a::A, b::B, r =>
    acceptRow (full k) (ready k r i) (ready k r j)
      (miss x a + miss y b) (miss z a + miss w b) &&&
      sieve k x y z w i j A B (r+1)
  | _, _, _ => full k

def legal (k p : ℕ) : Bool :=
  if p < 9 then decide (p < k-4) else decide (p-9 < k)

def has (k : ℕ) (A : Word) (x : ℕ) : Bool := decide (x < k-4) || A.contains x

def query (k : ℕ) (A B : Word) (t : ℕ) : ℕ :=
  let x := t &&& 15
  let y := (t >>> 4) &&& 15
  let z := (t >>> 8) &&& 15
  let w := (t >>> 12) &&& 15
  let i := (t >>> 16) &&& 31
  let j := (t >>> 21) &&& 31
  if has k A x && has k B y && has k A z && has k B w && legal k i && legal k j
  then sieve k x y z w i j A B 0 else 0

def unionQueries (k : ℕ) (A B : Word) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, t => query k A B t ||| unionQueries k A B n (t >>> 26)

def selects (k : ℕ) : Word → ℕ → ℕ
  | [], _ => full k
  | v::C, r => plane k r v &&& selects k C (r+1)

def positive (k : ℕ) : List Word → ℕ
  | [] => 0
  | C::cs =>
    (if C.length = k then selects k C 0 else 0) ||| positive k cs

def verify (k : ℕ) (A : Word) (q : Task) : Bool :=
  let bad := unionQueries k A q.1 (q.2.1 &&& 255) (q.2.1 >>> 8)
  (bad ||| positive k q.2.2) == full k

def Checked (k : ℕ) (A : Word) (qs : Batch) := ∀ q ∈ qs, verify k A q = true

theorem join {k : ℕ} {A : Word} {l r : Batch} (hl : Checked k A l) (hr : Checked k A r) :
    Checked k A (l ++ r) :=
  fun q h => (List.mem_append.mp h).elim (hl q) (hr q)

theorem batch {k : ℕ} {A : Word} {qs : Batch}
    (h : qs.all (verify k A) = true) : Checked k A qs := List.all_eq_true.mp h

end Hamming.Equality

