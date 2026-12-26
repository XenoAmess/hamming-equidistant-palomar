module
public import Hamming.Assembly
public import Hamming.Loss
public import Hamming.Special

@[expose] public section
/-! Interpreting the change formulas in terms of the actual old and new families. -/
namespace Hamming.Survival

open Finset Assembly
open scoped Classical

variable {x y n k d : ℕ}

theorem family_card (h : Exact x y n k) :
    (family x y n k).card = N x y n := by
  rw [N,Fintype.card_subtype, family]
  exact congrArg Finset.card (filter_congr fun S _ => (basis_iff h S).symm)

theorem extend_last (x y n d : ℕ) : Extends (x,y,n) (x,y,n+d) :=
  ⟨le_rfl,le_rfl,Nat.le_add_right _ _⟩

theorem surviving_eq_R (h : Exact x y n k) (d : ℕ) :
    (surviving x y n k d).card = R (extend_last x y n d) := by
  rw [R,Fintype.card_subtype]
  apply congrArg Finset.card
  ext S
  simp only [surviving,mem_filter,mem_family,mem_univ,true_and,basis_iff h]
  rfl

theorem lost_card (lo : 3 ≤ min (min x y) n) :
    (family x y n (size (x,y,n)) \ surviving x y n (size (x,y,n)) 1).card = Loss.lost x y n := by
  have h : Exact x y n (size (x,y,n)) := exact_min (u:=(x,y,n)) lo
  rw [card_sdiff_of_subset (show surviving x y n (size (x,y,n)) 1 ⊆ family x y n (size (x,y,n))
        from filter_subset _ _),family_card h,surviving_eq_R h,nonbinary_count lo,
    nonbinary_survival (u:=(x,y,n)) lo]
  rfl

theorem fresh_card (lo : 3 ≤ min (min x y) n)
    (same : size (x,y,n) = size (x,y,n+1)) :
    (family x y (n+1) (size (x,y,n)) \ avoiding x y (size (x,y,n)) (added n 1)).card =
      Loss.fresh x y n := by
  have h : Exact x y n (size (x,y,n)) := exact_min (u:=(x,y,n)) lo
  have lo' : 3 ≤ min (min x y) (n+1) := by omega
  have h' : Exact x y (n+1) (size (x,y,n)) := by
    rw [same]
    exact exact_min (u:=(x,y,n+1)) lo'
  rw [card_sdiff_of_subset (show avoiding x y (size (x,y,n)) (added n 1) ⊆
        family x y (n+1) (size (x,y,n)) from filter_subset _ _),
    family_card h',nonbinary_count lo',← surviving_card,surviving_eq_R h,nonbinary_survival (u:=(x,y,n)) lo]
  rfl

end Hamming.Survival

namespace Hamming.Special

open Assembly Finset
open scoped Classical

theorem counts_334 :
    (Survival.family 3 3 4 7).card = 110844 ∧
    (Survival.surviving 3 3 4 7 1).card = 110808 ∧
    (Survival.family 3 3 4 7 \ Survival.surviving 3 3 4 7 1).card = 36 ∧
    (Survival.family 3 3 5 7 \ Survival.avoiding 3 3 7 (Survival.added 4 1)).card = 166212 := by
  obtain ⟨_,old,_,_,_,_,_,_,lost,fresh,survive⟩ := Loss.examples
  have h : Exact 3 3 4 7 := exact_min (u:=(3,3,4)) (by decide)
  refine ⟨?_,?_,?_,?_⟩
  · rw [Survival.family_card h,nonbinary_count (by decide)]
    exact old
  · rw [Survival.surviving_eq_R h,
      nonbinary_survival (u:=(3,3,4)) (by decide)]
    exact survive
  · exact (Survival.lost_card (x:=3) (y:=3) (n:=4) (by decide)).trans lost
  · exact (Survival.fresh_card (x:=3) (y:=3) (n:=4) (by decide) rfl).trans fresh

theorem all_failures_334 :
    examples = Survival.family 3 3 4 7 \ Survival.surviving 3 3 4 7 1 :=
  all_failures counts_334.2.2.1

end Hamming.Special
