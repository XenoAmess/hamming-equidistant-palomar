module
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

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

theorem Equalizes.mono {S T : Finset (Point a b c)} (h : Equalizes S)
    (sub : S ⊆ T) : Equalizes T := by
  intro x hx y hy ne
  obtain ⟨z, hz, e⟩ := h x (fun p => hx (sub p)) y (fun p => hy (sub p)) ne
  exact ⟨z, sub hz, e⟩

end Hamming
