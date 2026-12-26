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

namespace Mask
def full (k : ℕ) : ℕ := 2 ^ width k - 1

def sel (k r v : ℕ) : ℕ :=
  match r,v with
  | 0, 0 => plane k 0 0
  | 0, 1 => plane k 0 1
  | 0, 2 => plane k 0 2
  | 0, 3 => plane k 0 3
  | 0, 4 => plane k 0 4
  | 0, 5 => plane k 0 5
  | 0, 6 => plane k 0 6
  | 0, 7 => plane k 0 7
  | 1, 0 => plane k 1 0
  | 1, 1 => plane k 1 1
  | 1, 2 => plane k 1 2
  | 1, 3 => plane k 1 3
  | 1, 4 => plane k 1 4
  | 1, 5 => plane k 1 5
  | 1, 6 => plane k 1 6
  | 1, 7 => plane k 1 7
  | 2, 0 => plane k 2 0
  | 2, 1 => plane k 2 1
  | 2, 2 => plane k 2 2
  | 2, 3 => plane k 2 3
  | 2, 4 => plane k 2 4
  | 2, 5 => plane k 2 5
  | 2, 6 => plane k 2 6
  | 2, 7 => plane k 2 7
  | 3, 0 => plane k 3 0
  | 3, 1 => plane k 3 1
  | 3, 2 => plane k 3 2
  | 3, 3 => plane k 3 3
  | 3, 4 => plane k 3 4
  | 3, 5 => plane k 3 5
  | 3, 6 => plane k 3 6
  | 3, 7 => plane k 3 7
  | 4, 0 => plane k 4 0
  | 4, 1 => plane k 4 1
  | 4, 2 => plane k 4 2
  | 4, 3 => plane k 4 3
  | 4, 4 => plane k 4 4
  | 4, 5 => plane k 4 5
  | 4, 6 => plane k 4 6
  | 4, 7 => plane k 4 7
  | 5, 0 => plane k 5 0
  | 5, 1 => plane k 5 1
  | 5, 2 => plane k 5 2
  | 5, 3 => plane k 5 3
  | 5, 4 => plane k 5 4
  | 5, 5 => plane k 5 5
  | 5, 6 => plane k 5 6
  | 5, 7 => plane k 5 7
  | 6, 0 => plane k 6 0
  | 6, 1 => plane k 6 1
  | 6, 2 => plane k 6 2
  | 6, 3 => plane k 6 3
  | 6, 4 => plane k 6 4
  | 6, 5 => plane k 6 5
  | 6, 6 => plane k 6 6
  | 6, 7 => plane k 6 7
  | 7, 0 => plane k 7 0
  | 7, 1 => plane k 7 1
  | 7, 2 => plane k 7 2
  | 7, 3 => plane k 7 3
  | 7, 4 => plane k 7 4
  | 7, 5 => plane k 7 5
  | 7, 6 => plane k 7 6
  | 7, 7 => plane k 7 7
  | r,v => plane k r v

def uses (k v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sel k n v ||| uses k v n

def available (k i : ℕ) : ℕ :=
  if i < k-3 then full k else uses k i k

def miss (x y : ℕ) : ℕ := if x = y then 0 else 1

-- Third-coordinate choices making this row a bad witness.
def accept (k r i j u v : ℕ) : ℕ :=
  let X := sel k r i
  let Y := sel k r j
  if i = j then
    if u = v then 0 else if u = 0 ∨ v = 0 then full k ^^^ X else full k
  else if u = v then
    if u = 0 then 0 else X ||| Y
  else
    let badX := if u = 0 ∨ u = v+1 then X else 0
    let badY := if v = 0 ∨ v = u+1 then Y else 0
    full k ^^^ (badX ||| badY)

def kill (k x y i z w j : ℕ) : List ℕ → List ℕ → ℕ → ℕ
  | a::A, b::B, r =>
    accept k r i j (miss x a + miss y b) (miss z a + miss w b) &&&
    kill k x y i z w j A B (r+1)
  | _, _, _ => available k i &&& available k j

def fits (k : ℕ) (A : List ℕ) (x : ℕ) : Bool := decide (x < k-3) || A.contains x

def probe (k : ℕ) (A B : List ℕ) (t : ℕ) : ℕ :=
  let x := t &&& 7
  let y := (t >>> 3) &&& 7
  let z := (t >>> 6) &&& 7
  let w := (t >>> 9) &&& 7
  let i := (t >>> 12) &&& 7
  let j := (t >>> 15) &&& 7
  if fits k A x && fits k B y && fits k A z && fits k B w then
    kill k x y i z w j A B 0
  else 0

def scan (k : ℕ) (A B : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, t => probe k A B t ||| scan k A B n (t >>> 18)

def check (k : ℕ) (A B : List ℕ) (t : ℕ) : Bool :=
  scan k A B (t &&& 255) (t >>> 8) == full k

abbrev Batch := List (List ℕ × ℕ)

def Done (k : ℕ) (A : List ℕ) (bs : List (List ℕ)) :=
  ∀ B ∈ bs, ∃ t, check k A B t = true

variable {k bit a b c : ℕ} {A B C : List ℕ}
-- §3 A full rejection mask rules out the projected pair of columns.
theorem check_sound (ha : k-3 ≤ a) (hb : k-3 ≤ b) (hc : k-3 ≤ c)
    (ba : ∀ i ∈ A, i < a) (bb : ∀ i ∈ B, i < b) (bc : ∀ i ∈ C, i < c)
    (len : C.length = k) (rg : RG C) (good : EqualList a b c (A.zip (B.zip C)))
    {t : ℕ} (ht : check k A B t = true) : False := by sorry
def words : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n+1, m => (List.range (m+1)).flatMap fun i =>
    (words n (max m (i+1))).map (i :: ·)

def ordered : List ℕ → List ℕ → Bool
  | a::a'::A, b::b'::B =>
    (a != a' || decide (b ≤ b')) && ordered (a'::A) (b'::B)
  | _, _ => true

def first (k : ℕ) := (words k 0).filter fun A =>
  decide (A.Pairwise (· ≤ ·)) && A.all (· < 6) &&
    (List.range 5).all (fun i => decide (A.count (i+1) ≤ A.count i))

def second (k : ℕ) (A : List ℕ) := (words k 0).filter (ordered A)

def Closed (k : ℕ) (A : List ℕ) := Done k A (second k A)
def All (k : ℕ) := ∀ A ∈ first k, Closed k A

-- §3 Every six-row pair of normalized columns has a rejection certificate.
theorem all6 : All 6 := by sorry
-- §3 Every seven-row pair of normalized columns has a rejection certificate.
theorem all7 : All 7 := by sorry
-- §3 Every eight-row pair of normalized columns has a rejection certificate.
theorem all8 : All 8 := by sorry
-- §3 The normalized search excludes actual equalizers in the indicated range.
theorem exclude {k a b c : ℕ} (cert : All k) (pos : 0 < k) (ha : k-3 ≤ a)
    (hb : k-3 ≤ b) (hc : k-3 ≤ c) (cap : a ≤ 6 ∨ k ≤ 6)
    (S : Finset (Point a b c)) (he : Equalizes S) (hk : S.card = k) : False := by sorry
end Mask
-- §3 Each restricted growth word occupies one bit.
theorem partition_sizes :
    width 6 = 203 ∧ width 7 = 877 ∧ width 8 = 4140 ∧ width 9 = 21147 := by sorry
-- §3 The first three searches exclude the stated sizes of equalizers.
theorem exclusions {a b c k : ℕ} (S : Finset (Point a b c))
    (sizes : (k = 6 ∧ 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c) ∨
             (k = 7 ∧ 4 ≤ a ∧ a ≤ 6 ∧ 4 ≤ b ∧ 4 ≤ c) ∨
             (k = 8 ∧ 5 ≤ a ∧ a ≤ 6 ∧ 5 ≤ b ∧ 5 ≤ c))
    (h : S.card = k) : ¬ Equalizes S := by sorry
-- §3 The independent counts give the total number of rejections.
theorem recheck_total (total pass : Fin 4 → ℕ)
    (ht : total 0 = 19635 ∧ total 1 = 263431 ∧ total 2 = 4977521 ∧ total 3 = 91958051)
    (hp : pass 0 = 0 ∧ pass 1 = 3363 ∧ pass 2 = 330 ∧ pass 3 = 11265) :
    (total 0 - pass 0) + (total 1 - pass 1) + (total 2 - pass 2) +
      (total 3 - pass 3) = 97203680 := by sorry
end Hamming
