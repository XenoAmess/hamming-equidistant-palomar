module
public import Hamming.Formula.Check
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
namespace Hamming.Formula

theorem regroup (u v : Row) (S : Finset Row) (parts : List Part)
    (h : ∀ p ∈ parts, p.support ∈ S) :
    (parts.map (evalPart u v)).sum =
      ∑ s ∈ S, weight u s * totalCoeff parts s (spare v s) := by
  induction parts with
  | nil => simp [totalCoeff]
  | cons p tail ih =>
    have h₁ := h p (List.mem_cons_self ..)
    have h₂ : ∀ q ∈ tail, q.support ∈ S := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have split (s : Row) :
        weight u s * totalCoeff (p :: tail) s (spare v s) =
          (if p.support = s then weight u s * p.coeff (spare v s) else 0) +
            weight u s * totalCoeff tail s (spare v s) := by
      by_cases e : p.support = s <;> simp [totalCoeff, e, Nat.mul_add]
    simp only [List.map_cons, List.sum_cons, split, Finset.sum_add_distrib, Finset.sum_ite_eq,
      ite_eq_left h₁, ih h₂]
    rfl

theorem same_coeff (u v : Row) (k : ℕ) (h : agrees k = true)
    (b : k - 4 ≤ minSide v) :
    ((source k).map (evalPart u v)).sum = ((target k).map (evalPart u v)).sum := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
  let S := (Changes.termSupports k).toFinset
  have hs : ∀ p ∈ source k, p.support ∈ S := fun p hp =>
    List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.all_eq_true.mp hl p hp))
  have ht : ∀ p ∈ target k, p.support ∈ S := by
    intro p hp
    obtain ⟨t,tm,rfl⟩ := List.mem_map.mp hp
    exact List.mem_toFinset.mpr (List.mem_eraseDups.mpr (List.mem_map_of_mem tm))
  rw [regroup u v S _ hs, regroup u v S _ ht]
  apply Finset.sum_congr rfl
  intro s sm
  have he := of_decide_eq_true (List.all_eq_true.mp hr s (List.mem_toFinset.mp sm))
  apply congrArg (weight u s * ·)
  unfold spare
  unfold minSide at b
  apply he <;> simp only [decide_eq_true_eq] <;> omega

end Hamming.Formula
