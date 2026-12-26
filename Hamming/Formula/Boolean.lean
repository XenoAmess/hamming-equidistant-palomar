module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset

@[expose] public section
namespace Hamming.Formula

open Finset
variable {α : Type*} [DecidableEq α]

/-- Boolean Möbius coefficient of a function of the exhausted columns. -/
def coefficient (f : Finset α → ℤ) (x : Finset α) : ℤ :=
  ∑ y ∈ x.powerset, (-1 : ℤ) ^ (x.card - y.card) * f y

private theorem split_sum {i : α} {s : Finset α} (hi : i ∉ s) (f : Finset α → ℤ) :
    (∑ x ∈ (insert i s).powerset, f x) =
      (∑ x ∈ s.powerset, f x) + ∑ x ∈ s.powerset, f (insert i x) := by
  rw [powerset_insert, sum_union, sum_image]
  · intro x hx y hy he
    have xi := notMem_mono (mem_powerset.mp hx) hi
    have yi := notMem_mono (mem_powerset.mp hy) hi
    simpa [xi, yi] using congrArg (fun t : Finset α => t.erase i) he
  · rw [disjoint_left]
    intro x hx hm
    obtain ⟨y,_,rfl⟩ := mem_image.mp hm
    exact hi (mem_powerset.mp hx (mem_insert_self ..))

private theorem coefficient_step (f : Finset α → ℤ) {i : α} {s : Finset α} (hi : i ∉ s) :
    coefficient f (insert i s) =
      coefficient (fun t => f (insert i t)) s - coefficient f s := by
  unfold coefficient
  rw [split_sum hi, card_insert_of_notMem hi, sub_eq_add_neg, ← sum_neg_distrib, add_comm]
  congr 1
  · apply sum_congr rfl
    intro x hx
    rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hx) hi), Nat.add_sub_add_right]
  · apply sum_congr rfl
    intro x hx
    rw [Nat.succ_sub (card_le_card (mem_powerset.mp hx)), pow_succ]
    simp

/-- Summing the coefficients over all subsets of the exhausted set
recovers the original function, for every choice of available columns. -/
theorem boolean_inversion (f : Finset α → ℤ) (e : Finset α) :
    (∑ x ∈ e.powerset, coefficient f x) = f e := by
  induction e using Finset.induction_on generalizing f with
  | empty => simp [coefficient]
  | @insert i s hi ih =>
    rw [split_sum hi]
    have h (x) (hx : x ∈ s.powerset) := coefficient_step f (notMem_mono (mem_powerset.mp hx) hi)
    rw [sum_congr rfl h, sum_sub_distrib, ih, ih]
    exact add_sub_cancel ..

end Hamming.Formula
