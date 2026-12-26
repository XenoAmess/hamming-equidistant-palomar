module
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.List.Lex

@[expose] public section

namespace Hamming

variable {a b c : ℕ}

abbrev Point (a b c : ℕ) := Fin a × Fin b × Fin c

def dist (x y : Point a b c) : ℕ :=
  (if x.1 = y.1 then 0 else 1) + (if x.2.1 = y.2.1 then 0 else 1) +
  (if x.2.2 = y.2.2 then 0 else 1)

def Equalizes (S : Finset (Point a b c)) : Prop :=
  ∀ x ∉ S, ∀ y ∉ S, x ≠ y → ∃ z ∈ S, dist x z = dist y z

namespace Automorph

noncomputable instance permFintype (n : ℕ) : Fintype (Equiv.Perm (Fin n)) :=
  Fintype.ofInjective (fun g => ⇑g) (fun _ _ h => Equiv.ext (congrFun h))

end Automorph

namespace Cross
open Finset
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 512

abbrev Matrix (a b : ℕ) := Fin a → Fin b → ℕ

abbrev Family (a b c : ℕ) := Finset (Point a b c) → Prop

def rename (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) (r : Equiv.Perm (Fin c))
    (S : Finset (Point a b c)) : Finset (Point a b c) :=
  S.image fun x => (p x.1, q x.2.1, r x.2.2)

def Stable (P : Family a b c) : Prop :=
  ∀ p q r S, P S → P (rename p q r S)

def cell (S : Finset (Point a b c)) (i : Fin a) (j : Fin b) : Finset (Fin c) :=
  univ.filter fun x => (i, j, x) ∈ S

def counts (S : Finset (Point a b c)) : Matrix a b :=
  fun i j => (cell S i j).card

def FullThird (S : Finset (Point a b c)) : Prop := ∀ x, ∃ i j, (i, j, x) ∈ S

abbrev Labelled (m : Matrix a b) (P : Family a b c) :=
  {S : Finset (Point a b c) // counts S = m ∧ FullThird S ∧ P S}

abbrev Slot (m : Matrix a b) := Σ i : Fin a, Σ j : Fin b, Fin (m i j)

def rows {m : Matrix a b} (f : Slot m → Fin c) : Finset (Point a b c) :=
  univ.image fun z => (z.1, z.2.1, f z)

def Distinct {m : Matrix a b} (f : Slot m → Fin c) : Prop :=
  ∀ i j, Function.Injective fun t => f ⟨i,j,t⟩

abbrev Word (m : Matrix a b) (P : Family a b c) :=
  {f : Slot m → Fin c // Distinct f ∧ Function.Surjective f ∧ P (rows f)}

def cellFactor (m : Matrix a b) := ∏ i, ∏ j, (m i j).factorial

def partition {a b c : ℕ} {m : Matrix a b} (f : Slot m → Fin c) (x y : Slot m) : Bool := decide (f x = f y)

abbrev Partitions (m : Matrix a b) (P : Family a b c) :=
  {R : Slot m → Slot m → Bool // ∃ w : Word m P, partition w.val = R}

def Full (S : Finset (Point a b c)) : Prop :=
  (∀ i, ∃ j x, (i,j,x) ∈ S) ∧ (∀ j, ∃ i x, (i,j,x) ∈ S) ∧ FullThird S

abbrev Fixed (k : ℕ) (P : Family a b c) :=
  {S : Finset (Point a b c) // S.card = k ∧ Full S ∧ P S}

variable {P : Family a b c}

-- §8 Forgetting the order of distinct letters in each cell removes the cell factorials.
theorem count_orders (m : Matrix a b) (P : Family a b c) :
    Fintype.card (Word m P) = Fintype.card (Labelled m P) * cellFactor m := by sorry

-- §8 Each third partition has exactly c! labellings, also after a symmetric test.
theorem count_names (m : Matrix a b) (hP : Stable P) :
    Fintype.card (Word m P) = Fintype.card (Partitions m P) * c.factorial := by sorry

-- §8 The cell factorials divide the label count summed over all passing partitions.
theorem cell_dvd (m : Matrix a b) (hP : Stable P) :
    cellFactor m ∣ Fintype.card (Partitions m P) * c.factorial := by sorry

variable {n : ℕ} {α : Type}

abbrev Tied (f : Fin n → α) :=
  {p : Equiv.Perm (Fin n) // ∀ i j, i < j → f i = f j → p i < p j}

def den [DecidableEq α] (f : Fin n → α) :=
  ∏ k ∈ Finset.univ.image f, (Finset.univ.filter fun i => f i = k).card.factorial

variable [DecidableEq α]

-- §8 Each family of tied keys removes the factorials of the tie class sizes.
theorem tied_count (f : Fin n → α) : Fintype.card (Tied f) * den f = n.factorial := by sorry

def sizeKey (m : Matrix a b) (i : Fin a) := ∑ j, m i j

def vectorKey (m : Matrix a b) (j : Fin b) := List.ofFn fun i => m i j

def Ordered (m : Matrix a b) : Prop :=
  Antitone (sizeKey m) ∧ Antitone (vectorKey m)

def reindex (m : Matrix a b) (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) :
    Matrix a b := fun i j => m (p i) (q j)

def Canonical (m : Matrix a b) (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) : Prop :=
  Ordered (reindex m p q) ∧
  (∀ i j, i < j → sizeKey (reindex m p q) i = sizeKey (reindex m p q) j → p i < p j) ∧
  (∀ i j, i < j → vectorKey (reindex m p q) i = vectorKey (reindex m p q) j → q i < q j)

-- §8 Every table can be sorted by first block size and then by intersection vector.
theorem canonical_exists (m : Matrix a b) : ∃ p q, Canonical m p q := by sorry

-- §8 Breaking ties by actual labels gives a unique pair of orders.
theorem canonical_unique {m : Matrix a b} {p p' : Equiv.Perm (Fin a)}
    {q q' : Equiv.Perm (Fin b)} (h : Canonical m p q) (h' : Canonical m p' q') :
    p = p' ∧ q = q' := by sorry

def natMatrix (m : Fin a → Fin b → Fin (c+1)) : Matrix a b :=
  fun i j => (m i j).val

def Admissible (k : ℕ) (m : Matrix a b) : Prop :=
  Ordered m ∧ (∑ i, sizeKey m i) = k ∧
    (∀ i, ∃ j, 0 < m i j) ∧ (∀ j, ∃ i, 0 < m i j)

abbrev Table (a b c k : ℕ) :=
  {m : Fin a → Fin b → Fin (c+1) // Admissible k (natMatrix m)}

abbrev Assignments (m : Matrix a b) (P : Family a b c) :=
  Tied (sizeKey m) × Tied (vectorKey m) × Labelled m P

def divisor (m : Matrix a b) := den (sizeKey m) * den (vectorKey m) * cellFactor m

def weight (m : Matrix a b) (P : Family a b c) :=
  Fintype.card (Partitions m P) * (a.factorial * b.factorial * c.factorial) / divisor m

-- §8 The exact coefficient after clearing both tie factors and the cell factorials.
theorem weight_identity (m : Matrix a b) (hP : Stable P) :
    Fintype.card (Assignments m P) * divisor m =
      Fintype.card (Partitions m P) * (a.factorial * b.factorial * c.factorial) := by sorry

-- §8 The separate integer divisions give the same weight as dividing once.
theorem weight_staged (m : Matrix a b) (hP : Stable P) :
    weight m P = Fintype.card (Partitions m P) * c.factorial / cellFactor m *
      (a.factorial / den (sizeKey m)) * (b.factorial / den (vectorKey m)) := by sorry

def census (k : ℕ) (P : Family a b c) :=
  ∑ d : Table a b c k, weight (natMatrix d.val) P

-- §8 The weighted sum counts precisely the full-support sets passing a symmetric test.
theorem second_enumeration (k : ℕ) (hP : Stable P) :
    Fintype.card (Fixed k P) = census k P := by sorry

variable {x y z : ℕ}

def tested (u : Fin a ↪ Fin x) (v : Fin b ↪ Fin y) (w : Fin c ↪ Fin z) :
    Family a b c :=
  fun S => Equalizes (S.image fun t => (u t.1, v t.2.1, w t.2.2))

-- §8 This counts equalizers on prescribed supports within any larger box.
theorem equalizer_enumeration (k : ℕ) (u : Fin a ↪ Fin x) (v : Fin b ↪ Fin y)
    (w : Fin c ↪ Fin z) :
    Fintype.card (Fixed k (tested u v w)) = census k (tested u v w) := by sorry

-- §8 Before the test, summing over support choices counts all k-subsets of the box.
theorem unfiltered (a b c k : ℕ) :
    (a*b*c).choose k =
      ∑ i : Fin (a+1), ∑ j : Fin (b+1), ∑ t : Fin (c+1),
        a.choose i * b.choose j * c.choose t *
          census k (fun _ : Finset (Point i j t) => True) := by sorry

def threeDiagonal : Matrix 3 3 := fun i j => if i = j then 3 else 0

-- §8 A nonempty table on 333 with nine slots has fractional weight 216/1296.
theorem fractional_example :
    Admissible 9 threeDiagonal ∧
    Nonempty (Partitions threeDiagonal (fun _ : Finset (Point 3 3 3) => True)) ∧
    divisor threeDiagonal = 1296 ∧
    ¬ divisor threeDiagonal ∣ (3).factorial * (3).factorial * (3).factorial := by sorry

end
end Cross
end Hamming
