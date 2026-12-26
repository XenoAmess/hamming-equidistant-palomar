module
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion

@[expose] public section

namespace Hamming
variable {a b c : ℕ}

abbrev Point (a b c : ℕ) := Fin a × Fin b × Fin c
def dist (x y : Point a b c) : ℕ :=
  (if x.1 = y.1 then 0 else 1) + (if x.2.1 = y.2.1 then 0 else 1) +
  (if x.2.2 = y.2.2 then 0 else 1)
def Equalizes (S : Finset (Point a b c)) : Prop :=
  ∀ x ∉ S, ∀ y ∉ S, x ≠ y → ∃ z ∈ S, dist x z = dist y z

abbrev Row := ℕ × ℕ × ℕ
def D (x y : Row) : ℕ :=
  (if x.1 = y.1 then 0 else 1) + (if x.2.1 = y.2.1 then 0 else 1) +
  (if x.2.2 = y.2.2 then 0 else 1)
def Inside (a b c : ℕ) (x : Row) : Prop := x.1 < a ∧ x.2.1 < b ∧ x.2.2 < c
def EqualList (a b c : ℕ) (L : List Row) : Prop :=
  ∀ x y, Inside a b c x → Inside a b c y →
    ∃ z ∈ L, x = z ∨ y = z ∨ D x z = D y z

abbrev Base (a b : ℕ) := Fin a × Fin b
def lift (u : Base a b) (i : Fin c) : Point a b c := (u.1,u.2,i)
def projected (u : Base a b) (z : Point a b c) : ℕ :=
  (if u.1 = z.1 then 0 else 1) + (if u.2 = z.2.1 then 0 else 1)

namespace Binary
abbrev Cell (b c : ℕ) := Fin b × Fin c
abbrev Board (b c : ℕ) := Cell b c → Fin 2
def transversal (f : Board b c) : Finset (Point 2 b c) :=
  Finset.univ.image fun u => (f u, u)
def other (x : Fin 2) : Fin 2 := if x = 0 then 1 else 0
open scoped Classical in
noncomputable def number (b c : ℕ) :=
  Fintype.card {S : Finset (Point 2 b c) // Equalizes S ∧ S.card = b*c}
end Binary

namespace Examples
open Binary

-- §2 Either constant matrix attains the bound on a board with both sides at least three.
theorem constant_board (hb : 3 ≤ b) (hc : 3 ≤ c) (t : Fin 2) :
    let S := transversal (fun _ : Cell b c => t)
    Equalizes S ∧ S.card = b*c := by sorry

-- §2 Either constant first row and its complement work when there are at least three columns.
theorem constant_first (hc : 3 ≤ c) (t : Fin 2) :
    let S := transversal (fun u : Cell 2 c => if u.1 = 0 then t else other t)
    Equalizes S ∧ S.card = 2*c := by sorry

-- §2 The two rows 01 and 10 give the four-element example.
theorem alternating :
    let S := transversal (fun u : Cell 2 2 => if u.1 = u.2 then 0 else 1)
    Equalizes S ∧ S.card = 4 := by sorry

def rate (b c : ℕ) : ℚ :=
  ((b*(b-1)*(c*(c-1)) : ℕ) : ℚ) / ((2^((2*b-3)+(2*c-3)) : ℕ) : ℚ)

def ratio (b : ℕ) : ℚ := ((b+1 : ℕ) : ℚ) / ((4*(b-1) : ℕ) : ℚ)

-- §2 The union bound controls the fraction of binary boards that fail.
theorem fraction_bound (hb : 3 ≤ b) (hc : 3 ≤ c) :
    ((2^(b*c) - number b c : ℕ) : ℚ) / ((2^(b*c) : ℕ) : ℚ) ≤ rate b c := by sorry

-- §2 Increasing a side multiplies the bound by a factor of at most one half.
theorem ratio_half (hb : 3 ≤ b) : ratio b ≤ 1/2 := by sorry

-- §2 Exact multiplier for one more row.
theorem rate_row (hb : 3 ≤ b) (c : ℕ) : rate (b+1) c = rate b c * ratio b := by sorry

-- §2 Exact multiplier for one more column.
theorem rate_col (b : ℕ) (hc : 3 ≤ c) : rate b (c+1) = rate b c * ratio c := by sorry

-- §2 The value at (3,3) and the uniform improvement everywhere else.
theorem rate_bounds : rate 3 3 = 9/16 ∧
    ∀ b c, 3 ≤ b → 3 ≤ c → (b,c) ≠ (3,3) → rate b c ≤ 9/32 := by sorry

-- §3 A pair distinguished by all projections must cover every letter above its two cells.
theorem fiber_covers (S : Finset (Point a b c)) (ok : Equalizes S)
    (u v : Base a b) (ne : u ≠ v) (h : ∀ z ∈ S, projected u z ≠ projected v z) :
    ∀ i : Fin c, lift u i ∈ S ∨ lift v i ∈ S := by sorry

def I (S : Finset (Point a b c)) (x : Point a b c) := S.filter fun z => x.1 = z.1
def J (S : Finset (Point a b c)) (x : Point a b c) := S.filter fun z => x.2.1 = z.2.1
def K (S : Finset (Point a b c)) (x : Point a b c) := S.filter fun z => x.2.2 = z.2.2
def score (x z : Point a b c) : ℕ :=
  (if x.1 = z.1 then 1 else 0) + (if x.2.1 = z.2.1 then 1 else 0) +
  (if x.2.2 = z.2.2 then 1 else 0)
def scores (S : Finset (Point a b c)) (x : Point a b c) (d : ℕ) :=
  S.filter fun z => score x z = d

-- §3 The match score complements the Hamming distance.
theorem score_dist (x z : Point a b c) : score x z + dist x z = 3 := by sorry

-- §3 The triple intersection detects exactly the vertices to skip.
theorem skip_iff (S : Finset (Point a b c)) (x : Point a b c) :
    x ∈ S ↔ (I S x ∩ J S x ∩ K S x).Nonempty := by sorry

-- §3 For an outside vertex the three match classes use union, symmetric difference and intersections.
theorem score_classes (S : Finset (Point a b c)) (x : Point a b c) (hx : x ∉ S) :
    scores S x 0 = S \ (I S x ∪ J S x ∪ K S x) ∧
    scores S x 1 = symmDiff (symmDiff (I S x) (J S x)) (K S x) ∧
    scores S x 2 = (I S x ∩ J S x) ∪ (I S x ∩ K S x) ∪ (J S x ∩ K S x) := by sorry

-- §3 The test finds a witness exactly when corresponding match classes intersect.
theorem witness_iff (S : Finset (Point a b c)) (x y : Point a b c) (hx : x ∉ S) (_hy : y ∉ S) :
    (∃ z ∈ S, dist x z = dist y z) ↔ ∃ d ≤ 2, (scores S x d ∩ scores S y d).Nonempty := by sorry

def outsidePairs (S : Finset (Point a b c)) := Finset.powersetCard 2 Sᶜ

def failures (S : Finset (Point a b c)) :=
  (outsidePairs S).filter fun P => ¬∃ z ∈ S, ∀ x ∈ P, ∀ y ∈ P, score x z = score y z

def rows₇ : Finset (Point 3 4 4) :=
  {(0,0,0),(1,0,0),(2,0,0),(0,1,0),(0,2,0),(0,0,1),(0,0,2)}
def rows₈ : Finset (Point 4 4 4) :=
  {(0,0,0),(1,0,0),(2,0,0),(3,0,0),(0,1,0),(0,2,0),(0,0,1),(0,0,2)}
def rows₉ : Finset (Point 4 4 4) :=
  {(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),(1,0,0),(1,1,1),(2,0,0)}

-- §3 The seven rows in the 3 by 4 by 4 box pass all 820 unordered outside pairs.
theorem seven_check : rows₇.card = 7 ∧ (outsidePairs rows₇).card = 820 ∧
    (failures rows₇).card = 0 ∧ Equalizes rows₇ := by sorry

-- §3 The eight rows in the 4 by 4 by 4 box pass all 1540 unordered outside pairs.
theorem eight_check : rows₈.card = 8 ∧ (outsidePairs rows₈).card = 1540 ∧
    (failures rows₈).card = 0 ∧ Equalizes rows₈ := by sorry

-- §3 The nine rows in the 4 by 4 by 4 box pass all 1485 unordered outside pairs.
theorem nine_check : rows₉.card = 9 ∧ (outsidePairs rows₉).card = 1485 ∧
    (failures rows₉).card = 0 ∧ Equalizes rows₉ := by sorry

def sevenList : List Row :=
  [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,0),(1,0,0),(2,0,0)]

def permits (m : ℕ) : Prop :=
  EqualList (3+(m.testBit 0).toNat) (3+(m.testBit 1).toNat) (3+(m.testBit 2).toNat) sevenList

def maximal (m : ℕ) : Prop :=
  m < 8 ∧ permits m ∧ ∀ p < 8, permits p → m &&& p = m → p = m

-- §4 With three spare letters the two distinct outside words 003 and 331 have no witness.
theorem spare_failure : Inside 4 4 4 (0,0,3) ∧ Inside 4 4 4 (3,3,1) ∧
    (0,0,3) ≠ (3,3,1) ∧ (0,0,3) ∉ sevenList ∧ (3,3,1) ∉ sevenList ∧
    ∀ z ∈ sevenList, D (0,0,3) z ≠ D (3,3,1) z := by sorry

-- §4 The seven rows admit every choice of at most two spare directions.
theorem admissible_flags (m : ℕ) (hm : m < 8) : permits m ↔ m ≠ 7 := by sorry

-- §4 Exactly the three incomparable masks 3, 5 and 6 are maximal for this template.
theorem maximal_flags (m : ℕ) : maximal m ↔ m ∈ [3,5,6] := by sorry

end Examples
end Hamming
