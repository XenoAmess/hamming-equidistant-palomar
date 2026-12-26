module
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Canonical words for triples of partitions

Order columns by nondecreasing support. Order rows so that the first column
has consecutive blocks of nonincreasing lengths. Keep all ties, name each
column by first appearance and minimize the column-major word.
-/

namespace Hamming

abbrev Row := ℕ × ℕ × ℕ

end Hamming

namespace Hamming.Partition

variable {k : ℕ}

def Growth (w : Fin k → ℕ) : Prop :=
  ∀ i, ∀ x < w i, ∃ j < i, w j = x

end Hamming.Partition

namespace Hamming.Automorph

noncomputable instance permFintype (n : ℕ) : Fintype (Equiv.Perm (Fin n)) :=
  Fintype.ofInjective (fun g => ⇑g) (fun _ _ h => Equiv.ext (congrFun h))

abbrev Axis := Fin 3
abbrev Order := Axis × Axis × Axis

def indices : List Order := [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]

def get (x : Row) (i : Axis) : ℕ :=
  if i.val = 0 then x.1 else if i.val = 1 then x.2.1 else x.2.2

def turn (p : Order) (x : Row) : Row := (get x p.1, get x p.2.1, get x p.2.2)

abbrev Match := Row × Row

def test (x y : Row) (h : Match) : Bool :=
  ((x.1 == h.1.1) == (y.1 == h.2.1)) &&
  ((x.2.1 == h.1.2.1) == (y.2.1 == h.2.2.1)) &&
  ((x.2.2 == h.1.2.2) == (y.2.2 == h.2.2.2))

def paths : List Row → List Row → List Match → List (List Row)
  | [], _, _ => [[]]
  | x :: X, Y, H => (Y.filter fun y => H.all (test x y)).flatMap fun y =>
      (paths X (Y.erase y) ((x,y)::H)).map (y :: ·)

def count : List Row → List Row → List Match → ℕ
  | [], _, _ => 1
  | x :: X, Y, H => (Y.map fun y =>
      if H.all (test x y) then count X (Y.erase y) ((x,y)::H) else 0).sum

def order (L : List Row) : ℕ :=
  (indices.map fun p => count (L.map (turn p)) L []).sum

/-- For output axis k its source axis is p.1 k. The row at source index i
is carried to the row at target index p.2 i. -/
def Preserves (L : List Row) (p : Equiv.Perm Axis × Equiv.Perm (Fin L.length)) : Prop :=
  ∀ (i j : Fin L.length) (k : Axis),
    get (L.get i) (p.1 k) = get (L.get j) (p.1 k) ↔
      get (L.get (p.2 i)) k = get (L.get (p.2 j)) k

abbrev Stabilizer (L : List Row) :=
  {p : Equiv.Perm Axis × Equiv.Perm (Fin L.length) // Preserves L p}

end Hamming.Automorph

namespace Hamming.Canonical

open Partition
open scoped Classical

noncomputable section

variable {k : ℕ}

/-- A triple of partitions, represented by arbitrary natural-number labels. -/
abbrev Board (k : ℕ) := Fin 3 → Fin k → ℕ

abbrev OrderPair (k : ℕ) := Equiv.Perm (Fin 3) × Equiv.Perm (Fin k)

def turn (A : Board k) (u : OrderPair k) : Board k :=
  fun c i => A (u.1 c) (u.2 i)

def SameBlocks (A B : Board k) : Prop :=
  ∀ c i j, A c i = A c j ↔ B c i = B c j

/-- One common row permutation and an arbitrary permutation of the three columns. -/
def Iso (A B : Board k) : Prop := ∃ u, SameBlocks (turn A u) B

def support (f : Fin k → ℕ) : ℕ := (Finset.univ.image f).card

def mass (f : Fin k → ℕ) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun j => f j = f i).card

def Consecutive (f : Fin k → ℕ) : Prop :=
  ∀ i j l, i ≤ j → j ≤ l → f i = f l → f i = f j

-- Fin 3 numerals in the two source modules use separately named nonzero proofs.
-- Reproduce the second local witness in this single-file specification.
local instance (priority := 1100) Ordered._proof_1 : @NeZero ℕ Zero.ofOfNat0 (2 + 1) :=
  @Nat.instNeZeroSucc 2

/-- The weak inequalities impose no tie-breaker. Positions inside a block are free. -/
def Ordered (A : Board k) : Prop :=
  Monotone (fun c => support (A c)) ∧ Antitone (mass (A 0)) ∧ Consecutive (A 0)

-- §4 Every column order with nondecreasing support admits a valid row order.
theorem layout (A : Board k) (p : Equiv.Perm (Fin 3))
    (hp : Monotone (fun c => support (A (p c)))) :
    ∃ q : Equiv.Perm (Fin k), Ordered (turn A (p,q)) := by sorry

-- §4 At least one pair of orders is admissible.
theorem ordered_exists (A : Board k) : ∃ u, Ordered (turn A u) := by sorry

/-- Each letter receives its index in the order of first appearance, starting at zero. -/
def Names (f w : Fin k → ℕ) : Prop :=
  Growth w ∧ ∀ i j, w i = w j ↔ f i = f j

def nameByFirst (f : Fin k → ℕ) : Fin k → ℕ :=
  if h : ∃ w, Names f w then Classical.choose h else f

-- §4 The first-appearance labelling exists and is unique.
theorem naming (f : Fin k → ℕ) : Names f (nameByFirst f) ∧
    ∀ w, Names f w → nameByFirst f = w := by sorry

def normalize (A : Board k) : Board k := fun c => nameByFirst (A c)

def concatenate (A : Board k) : List ℕ :=
  List.ofFn (A 0) ++ (List.ofFn (A 1) ++ List.ofFn (A 2))

def record (A : Board k) : List ℕ := concatenate (normalize A)

-- §4 Reading three successive columns is injective for a fixed row count.
theorem concatenate_injective : Function.Injective (@concatenate k) := by sorry

-- §4 After labelling, two records agree exactly when their ordered partitions agree.
theorem record_iff (A B : Board k) : record A = record B ↔ SameBlocks A B := by sorry

def admissible (A : Board k) : Finset (OrderPair k) :=
  Finset.univ.filter fun u => Ordered (turn A u)

def words (A : Board k) : Finset (List ℕ) :=
  (admissible A).image fun u => record (turn A u)

def canon (A : Board k) : List ℕ :=
  if h : (words A).Nonempty then (words A).min' h else []

-- §4 Include every tied order of columns, equal-sized blocks and rows inside blocks.
theorem mem_words (A : Board k) (w : List ℕ) :
    w ∈ words A ↔ ∃ u, Ordered (turn A u) ∧ record (turn A u) = w := by sorry

-- §4 The canonical word is attained and is lexicographically least among all eligible records.
theorem least (A : Board k) :
    (∃ u, Ordered (turn A u) ∧ record (turn A u) = canon A) ∧
    ∀ u, Ordered (turn A u) → canon A ≤ record (turn A u) := by sorry

/-- Precompose a fixed ordering by a varying pair of permutations. -/
def precompose (u : OrderPair k) : OrderPair k ≃ OrderPair k where
  toFun v := (v.1.trans u.1, v.2.trans u.2)
  invFun v := (v.1.trans u.1.symm, v.2.trans u.2.symm)
  left_inv v := by simp [Equiv.trans_assoc]
  right_inv v := by simp [Equiv.trans_assoc]

-- §4 An isomorphism transports eligible orders bijectively and preserves their records.
theorem transport {A B : Board k} {u : OrderPair k} (h : SameBlocks (turn A u) B)
    (v : OrderPair k) :
    (Ordered (turn A (precompose u v)) ↔ Ordered (turn B v)) ∧
    record (turn A (precompose u v)) = record (turn B v) := by sorry

-- §4 Isomorphic triples have the same set of attainable records.
theorem words_iso {A B : Board k} (h : Iso A B) : words A = words B := by sorry

-- §4 Two triples have the same canonical word exactly when they are isomorphic.
theorem canon_iff (A B : Board k) : canon A = canon B ↔ Iso A B := by sorry

-- §4 The canonical word records three letters per row.
theorem length_canon (A : Board k) : (canon A).length = 3 * k := by sorry

-- §4 The classification by canonical words holds across different row counts.
theorem canon_iff_any {l : ℕ} (A : Board k) (B : Board l) :
    canon A = canon B ↔ ∃ h : k = l, Iso A (h.symm ▸ B) := by sorry

/-- Count permutation pairs, allowing simultaneous symmetries of rows and columns. -/
def stabilizer (A : Board k) : Finset (OrderPair k) :=
  Finset.univ.filter fun u => SameBlocks (turn A u) A

def occurrences (A : Board k) (w : List ℕ) : Finset (OrderPair k) :=
  (admissible A).filter fun u => record (turn A u) = w

/-- Postcompose a fixed ordering by a varying symmetry. -/
def postcompose (u : OrderPair k) : OrderPair k ≃ OrderPair k where
  toFun v := (u.1.trans v.1, u.2.trans v.2)
  invFun v := (u.1.symm.trans v.1, u.2.symm.trans v.2)
  left_inv v := by simp [← Equiv.trans_assoc]
  right_inv v := by simp [← Equiv.trans_assoc]

-- §5 Fixing an admissible image gives a coset of the simultaneous row and column stabilizer.
theorem coset (A : Board k) (u : OrderPair k) (hu : Ordered (turn A u)) (v : OrderPair k) :
    v ∈ stabilizer A ↔ postcompose u v ∈ occurrences A (record (turn A u)) := by sorry

-- §5 Each attainable word occurs as many times as the order of the stabilizer.
theorem multiplicity (A : Board k) {w : List ℕ} (hw : w ∈ words A) :
    (occurrences A w).card = (stabilizer A).card := by sorry

-- §5 The multiplicity of the lexicographically least word is the stabilizer order.
theorem canon_multiplicity (A : Board k) :
    (occurrences A (canon A)).card = (stabilizer A).card := by sorry

def columns (L : List Row) : Board L.length :=
  fun c i => Automorph.get (L.get i) c

-- §5 The least-word multiplicity equals the size of the catalogue stabilizer.
theorem canon_stabilizer (L : List Row) :
    (occurrences (columns L) (canon (columns L))).card =
      Fintype.card (Automorph.Stabilizer L) := by sorry

-- §5 For distinct rows the catalogue search computes the least-word multiplicity.
theorem canon_order {L : List Row} (nd : L.Nodup) :
    (occurrences (columns L) (canon (columns L))).card = Automorph.order L := by sorry

end

end Hamming.Canonical
