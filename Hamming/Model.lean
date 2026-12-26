module
public import Hamming.Basic

@[expose] public section
namespace Hamming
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
end Hamming
