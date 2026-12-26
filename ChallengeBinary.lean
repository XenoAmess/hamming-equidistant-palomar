module
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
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

def Exact (a b c k : ℕ) : Prop :=
  (∃ S : Finset (Point a b c), Equalizes S ∧ S.card = k) ∧
  (∀ S : Finset (Point a b c), Equalizes S → k ≤ S.card)

-- §1 (1), §2 Theorem 2. The equidistant dimension is bc when the least order is two.
theorem binary_exact {b c : ℕ} (hb : 2 ≤ b) (hbc : b ≤ c) : Exact 2 b c (b*c) := by sorry

namespace Binary

abbrev Cell (b c : ℕ) := Fin b × Fin c

abbrev Board (b c : ℕ) := Cell b c → Fin 2

def transversal (f : Board b c) : Finset (Point 2 b c) :=
  Finset.univ.image fun u => (f u, u)

-- Binary.lean first uses Fin 2 numerals here. The later predicates share its NeZero proof.
def other (x : Fin 2) : Fin 2 := if x = 0 then 1 else 0

def frame (u v w : Cell b c) : Prop :=
  (u.1 = w.1 ∧ u.2 ≠ w.2 ∧ v.2 ≠ w.2) ∨
  (u.2 = w.2 ∧ u.1 ≠ w.1 ∧ v.1 ≠ w.1)

def Forbidden (f : Board b c) (u v : Cell b c) : Prop :=
  u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ f u = 0 ∧ f v = 1 ∧
  (∀ w, frame u v w → f w = 1) ∧ (∀ w, frame v u w → f w = 0)

def Complementary (f : Board 2 c) : Prop := ∀ j, f (0,j) ≠ f (1,j)

def NoTwice (f : Board 2 c) : Prop :=
  ∀ x : Fin 2, (Finset.univ.filter fun j => f (0,j) = x).card ≠ 2

-- §2 Theorem 2. For sides at least three, bases are exactly the transversals avoiding (2).
theorem large_bases (hb : 3 ≤ b) (hc : 3 ≤ c) (S : Finset (Point 2 b c)) :
    Equalizes S ∧ S.card = b*c ↔ ∃ f : Board b c,
      S = transversal f ∧ ¬ ∃ u v, Forbidden f u v := by sorry

-- §2 Theorem 2. Two-row bases are exactly complementary transversals with neither first-row bit occurring twice.
theorem two_bases (S : Finset (Point 2 2 c)) :
    Equalizes S ∧ S.card = 2*c ↔ ∃ f : Board 2 c,
      S = transversal f ∧ Complementary f ∧ NoTwice f := by sorry

open Finset
open scoped Classical
noncomputable section

-- §2 Theorem 2. The two-row count includes the overlap of the two exclusions at c = 4.
theorem two_count (c : ℕ) :
    Fintype.card {S : Finset (Point 2 2 c) // Equalizes S ∧ S.card = 2*c} =
      2^c + (if c = 4 then 6 else 0) - 2 * c.choose 2 := by sorry

abbrev Pair (b c : ℕ) := Cell b c × Cell b c

def pairs (b c : ℕ) : Finset (Pair b c) :=
  univ.filter fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2

section
-- BoardCount.lean starts a fresh proof cache. Reproduce its local numeral proof
-- so that the single-file challenge gives asks the same dependencies in Lean 4.37.1.
local instance (priority := 2000) asks._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1+1) :=
  @Nat.instNeZeroSucc 1

def asks (J : Finset (Pair b c)) (w : Cell b c) (z : Fin 2) : Prop :=
  ∃ p ∈ J, (z = 0 ∧ (w = p.1 ∨ frame p.2 p.1 w)) ∨
           (z = 1 ∧ (w = p.2 ∨ frame p.1 p.2 w))
end

def fixed (J : Finset (Pair b c)) := univ.filter fun w => ∃ z, asks J w z

def Consistent (J : Finset (Pair b c)) :=
  ∀ w z t, asks J w z → asks J w t → z = t

-- §2 Inclusion-exclusion counts the bases by consistent systems of forbidden pairs.
theorem board_count (hb : 3 ≤ b) (hc : 3 ≤ c) :
    (Fintype.card {S : Finset (Point 2 b c) // Equalizes S ∧ S.card = b*c} : ℤ) =
      ∑ J ∈ (pairs b c).powerset, (-1 : ℤ)^J.card *
        (if Consistent J then (2 : ℤ)^(b*c - (fixed J).card) else 0) := by sorry

-- §2 One forbidden pair prescribes two centres and four disjoint arms.
theorem frame_card {p : Pair b c} (hp : p ∈ pairs b c) :
    (fixed {p}).card = (2*b-3) + (2*c-3) := by sorry

def number (b c : ℕ) :=
  Fintype.card {S : Finset (Point 2 b c) // Equalizes S ∧ S.card = b*c}

-- §2 The transversal representation bounds the count by the number of binary matrices.
theorem upper_number (b c : ℕ) : number b c ≤ 2^(b*c) := by sorry

-- §2 The union bound on failed transversals counts ordered pairs of centres.
theorem union_bound (hb : 3 ≤ b) (hc : 3 ≤ c) :
    2^(b*c) ≤ number b c + b*(b-1)*(c*(c-1))*2^(b*c-((2*b-3)+(2*c-3))) := by sorry

-- §2 For sides at least three, the success rate is at least 7/16, or 23/32 outside the 3 by 3 case.
theorem number_bounds (hb : 3 ≤ b) (hc : 3 ≤ c) :
    7*2^(b*c) ≤ 16*number b c ∧
    (4 ≤ b ∨ 4 ≤ c → 23*2^(b*c) ≤ 32*number b c) := by sorry

-- §1 Theorem 1, §6. With two fixed binary factors, only the step from 2 to 3 ties.
theorem two_growth (hc : 2 ≤ c) :
    if c = 2 then number 2 c = number 2 (c+1)
    else number 2 c < number 2 (c+1) := by sorry

-- §1 Theorem 1, §6. A fixed binary factor and a fixed order of at least three give strict growth.
theorem board_growth (hb : 3 ≤ b) (hc : 2 ≤ c) : number b c < number b (c+1) := by sorry

end
end Binary
end Hamming
