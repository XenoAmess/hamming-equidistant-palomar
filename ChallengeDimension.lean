module
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Permutation

@[expose] public section
namespace Hamming
abbrev Point (a b c : ℕ) := Fin a × Fin b × Fin c

variable {a b c : ℕ}
def dist (x y : Point a b c) : ℕ :=
  (if x.1 = y.1 then 0 else 1) + (if x.2.1 = y.2.1 then 0 else 1) +
  (if x.2.2 = y.2.2 then 0 else 1)

def Equalizes (S : Finset (Point a b c)) : Prop :=
  ∀ x ∉ S, ∀ y ∉ S, x ≠ y → ∃ z ∈ S, dist x z = dist y z

def Exact (a b c k : ℕ) : Prop :=
  (∃ S : Finset (Point a b c), Equalizes S ∧ S.card = k) ∧
  (∀ S : Finset (Point a b c), Equalizes S → k ≤ S.card)

def value (a b c : ℕ) : ℕ :=
  if a = 2 then b*c else if a ≤ 4 then a+4 else if a ≤ 6 then 9 else 7

-- §1 Cartesian product metric
/-- One edge of the Cartesian product of the three simple complete graphs. -/
def Adjacent (x y : Point a b c) : Prop :=
  (x.1 ≠ y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 = y.2.2) ∨
  (x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 = y.2.2) ∨
  (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 ≠ y.2.2)

inductive Walk : Point a b c → Point a b c → ℕ → Prop
  | nil (x) : Walk x x 0
  | cons {x y z n} : Adjacent x y → Walk y z n → Walk x z (n+1)

theorem shortest (x y : Point a b c) :
    Walk x y (dist x y) ∧ ∀ n, Walk x y n → dist x y ≤ n := by sorry
abbrev Base (a b : ℕ) := Fin a × Fin b

def lift (u : Base a b) (i : Fin c) : Point a b c := (u.1,u.2,i)

def projected (u : Base a b) (z : Point a b c) : ℕ :=
  (if u.1 = z.1 then 0 else 1) + (if u.2 = z.2.1 then 0 else 1)

def fibers (S : Finset (Point a b c)) (u v : Base a b) :=
  S.filter fun z => (z.1,z.2.1) = u ∨ (z.1,z.2.1) = v

theorem fiber_bound (S : Finset (Point a b c)) (ok : Equalizes S)
    (u v : Base a b) (ne : u ≠ v) (h : ∀ z ∈ S, projected u z ≠ projected v z) :
    c ≤ (fibers S u v).card := by sorry
-- §3 Enlargement, construction, and the exact minimum
theorem Equalizes.mono {S T : Finset (Point a b c)} (h : Equalizes S)
    (sub : S ⊆ T) : Equalizes T := by sorry
theorem nonbinary_upper (ha : 3 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ S : Finset (Point a b c), Equalizes S ∧ S.card = value a b c := by sorry
theorem dimension (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    Exact a b c (value a b c) := by sorry
-- §8 Completeness of normalization and column encoding
abbrev Row := ℕ × ℕ × ℕ
def RG (L : List ℕ) : Prop :=
  ∀ (l : List ℕ) (x : ℕ) (t : List ℕ), L = l ++ x :: t → ∀ y : ℕ, y < x → y ∈ l

def Shape (A : List ℕ) : Prop :=
  RG A ∧ A.Pairwise (· ≤ ·) ∧ ∀ x y : ℕ, x < y → A.count y ≤ A.count x

def D (x y : Row) : ℕ :=
  (if x.1 = y.1 then 0 else 1) + (if x.2.1 = y.2.1 then 0 else 1) +
  (if x.2.2 = y.2.2 then 0 else 1)

def Inside (a b c : ℕ) (x : Row) : Prop := x.1 < a ∧ x.2.1 < b ∧ x.2.2 < c

def EqualList (a b c : ℕ) (L : List Row) : Prop :=
  ∀ x y, Inside a b c x → Inside a b c y →
    ∃ z ∈ L, x = z ∨ y = z ∨ D x z = D y z
/-- The rows of L come from S by permuting the letters independently in each
factor and reordering the rows. Each permutation preserves its alphabet. -/
def Renamed {a b c : ℕ} (S : Finset (Point a b c)) (L : List Row) : Prop :=
  ∃ f g h : Equiv.Perm ℕ, (∀ i, f i < a ↔ i < a) ∧ (∀ i, g i < b ↔ i < b) ∧
    (∀ i, h i < c ↔ i < c) ∧
    L.Perm (S.toList.map fun z => (f z.1.val, g z.2.1.val, h z.2.2.val))
theorem normalize_orbit {a b c k : ℕ} (S : Finset (Point a b c))
    (hs : Equalizes S) (hk : S.card = k) (hk0 : 0 < k) :
    ∃ A B C : List ℕ, A.length = k ∧ B.length = k ∧ C.length = k ∧
      Shape A ∧ RG B ∧ RG C ∧
      (A.zip B).Pairwise (fun x y => x.1 = y.1 → x.2 ≤ y.2) ∧
      (∀ i ∈ A, i < a) ∧ (∀ i ∈ B, i < b) ∧ (∀ i ∈ C, i < c) ∧
      Renamed S (A.zip (B.zip C)) ∧ (A.zip (B.zip C)).Nodup ∧ EqualList a b c (A.zip (B.zip C)) := by sorry
theorem normalize_sorted {a b c k : ℕ} (S : Finset (Point a b c))
    (hs : Equalizes S) (hk : S.card = k) (hk0 : 0 < k) :
    ∃ A B C : List ℕ, A.length = k ∧ B.length = k ∧ C.length = k ∧
      Shape A ∧ RG B ∧ RG C ∧
      (A.zip B).Pairwise (fun x y => x.1 = y.1 → x.2 ≤ y.2) ∧
      (∀ i ∈ A, i < a) ∧ (∀ i ∈ B, i < b) ∧ (∀ i ∈ C, i < c) ∧
      EqualList a b c (A.zip (B.zip C)) := by sorry
namespace Plane

def size : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, m => m * size n m + size n (m+1)

/-- Prefix the bits of y by m copies of the low w bits of x. -/
def copies : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, y => y
  | m+1, w, x, y => (x &&& (2^w - 1)) ||| (copies m w x y <<< w)

/-- The first row when the old blocks have width a and the new block has width b. -/
def head (m a b v : ℕ) : ℕ :=
  if v < m then (2^a - 1) <<< (v*a)
  else if v = m then (2^b - 1) <<< (m*a)
  else 0

def bits : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | n+1, m, 0, v => head m (size n m) (size n (m+1)) v
  | n+1, m, r+1, v => copies m (size n m) (bits n m r v) (bits n (m+1) r v)
end Plane
/-- Number of bits reserved for all length-k columns. -/
def width (k : ℕ) : ℕ := Plane.size k 0

/-- Bits selecting the columns with letter v in row r. -/
def plane (k r v : ℕ) : ℕ := Plane.bits k 0 r v

theorem cover_plane {k : ℕ} (C : List ℕ) (len : C.length = k) (rg : RG C) :
    ∃ bit : ℕ, bit < width k ∧ ∀ r : ℕ, r < k →
      ∀ v : ℕ, (plane k r v).testBit bit = true ↔ C[r]? = some v := by sorry
theorem width_six : width 6 = 203 := by sorry
theorem width_seven : width 7 = 877 := by sorry
theorem width_eight : width 8 = 4140 := by sorry
end Hamming
