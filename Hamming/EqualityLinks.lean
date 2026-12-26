module
public import Hamming.EqualityMask

@[expose] public section
namespace Hamming.Equality
open Mask

/-- Split the target list by stored paths, with the low path bit first. -/
inductive Tree where
  | leaf (v : Word)
  | node (l r : Tree)

def Tree.all : Tree → List Word
  | .leaf v => [v]
  | .node l r => l.all ++ r.all

def Tree.pick : Tree → ℕ → Word
  | .leaf v, _ => v
  | .node l r, n => if n &&& 1 = 0 then l.pick (n >>> 1) else r.pick (n >>> 1)

def decode : ℕ → ℕ → Word
  | 0, _ => []
  | k+1, n => (n &&& 15) :: decode k (n >>> 4)

/-- The low nibble counts transpositions, each following byte encodes a swap. -/
def usable (A : Word) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, t => A.contains (t &&& 15) && A.contains ((t >>> 4) &&& 15) &&
      usable A n (t >>> 8)

def applyMoves : ℕ → ℕ → ℕ → ℕ
  | 0, _, i => i
  | n+1, t, i =>
    let x := t &&& 15
    let y := (t >>> 4) &&& 15
    applyMoves n (t >>> 8) (if i = x then y else if i = y then x else i)

def link (k : ℕ) (A : Word) (tree : Tree) (code : ℕ) : Bool :=
  let B := decode k code
  let r := (code >>> 36) &&& 15
  let s := (code >>> 104) &&& 15
  let f := code >>> 40
  let g := code >>> 108
  usable A r f && usable B s g &&
    decide (((A.map (applyMoves r f)).zip (B.map (applyMoves s g))).Perm
      (A.zip (tree.pick (code >>> 172))))

def Linked (k : ℕ) (A : Word) (tree : Tree) (codes : List ℕ) :=
  ∀ n ∈ codes, link k A tree n = true

theorem viaLinks {k : ℕ} {A : Word} {tree : Tree} {codes : List ℕ}
    (h : codes.all (link k A tree) = true) : Linked k A tree codes :=
  List.all_eq_true.mp h

theorem joinLinks {k : ℕ} {A : Word} {tree : Tree} {l r : List ℕ}
    (hl : Linked k A tree l) (hr : Linked k A tree r) : Linked k A tree (l ++ r) :=
  fun t h => (List.mem_append.mp h).elim (hl t) (hr t)

/-- Restricted growth columns in increasing order within each constant A-block. -/
def options : Word → ℕ → ℕ → ℕ → List Word
  | [], _, _, _ => [[]]
  | a::A, m, x, y => (List.range (m+1)).flatMap fun j =>
      if a = x ∧ j < y then []
      else (options A (max m (j+1)) a j).map (j :: ·)

def choices (A : Word) := options A 0 0 0

def firstCol (k cap : ℕ) : List Word :=
  (choices (List.replicate k 0)).filter fun A =>
    A.all (· < cap) && (List.range cap).all (fun i => decide (A.count (i+1) ≤ A.count i))

end Hamming.Equality
