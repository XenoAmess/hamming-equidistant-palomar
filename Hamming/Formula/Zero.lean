module
public import Hamming.Formula.Fixed

@[expose] public section
namespace Hamming.Formula

open Assembly Orbit Embedding
open Changes (fixed)
open scoped Classical
noncomputable section

variable {s v : Row} {k : ℕ}

private theorem sorted_mem (sort : s.1 ≤ s.2.1 ∧ s.2.1 ≤ s.2.2)
    (hs : s ∈ Changes.censusSupports k) :
    ∃ p ∈ fixed, p.1 = k ∧ p.2.1 = s := by
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hs)
  obtain ⟨h,eq⟩ := List.mem_filter.mp hp
  have a : ∀ q ∈ fixed, ∀ r ∈ Changes.orientations q.2.1,
      r.1 ≤ r.2.1 ∧ r.2.1 ≤ r.2.2 → q.2.1 = r := by decide +kernel
  exact ⟨p,h,beq_iff_eq.mp eq,a p h s he sort⟩

private theorem params (range : (k = 7 ∧ s.1 ≤ 3) ∨ (k = 8 ∧ s.1 ≤ 4) ∨
    (k = 9 ∧ s.1 ≤ 6)) :
    3 ≤ minSide (leastBox k s) ∧ minSide (leastBox k s) ≤ 6 ∧
      size (leastBox k s) = k ∧ Changes.validate k = true := by
  have a := Changes.support_sets
  simp only [Bool.and_eq_true] at a
  rcases range with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · have eq : minSide (leastBox 7 s) = 3 := by simp only [minSide, leastBox]; omega
    unfold size
    rw [eq]
    exact ⟨by decide,by decide,rfl,a.1.1⟩
  · have eq : minSide (leastBox 8 s) = 4 := by simp only [minSide, leastBox]; omega
    unfold size
    rw [eq]
    exact ⟨by decide,by decide,rfl,a.1.2⟩
  · have eq : minSide (leastBox 9 s) = 5 ∨ minSide (leastBox 9 s) = 6 := by
      simp only [minSide, leastBox]
      omega
    unfold size
    rcases eq with e|e <;> rw [e] <;> exact ⟨by decide,by decide,rfl,a.2⟩

/-- On every other sorted support in the three census ranges, the
prescribed-support count is zero, also after any further enlargement. -/
theorem unlisted_zero (sort : s.1 ≤ s.2.1 ∧ s.2.1 ≤ s.2.2)
    (range : (k = 7 ∧ s.1 ≤ 3) ∨ (k = 8 ∧ s.1 ≤ 4) ∨ (k = 9 ∧ s.1 ≤ 6))
    (absent : ¬ ∃ p ∈ fixed, p.1 = k ∧ p.2.1 = s)
    (hv : Extends (leastBox k s) v) (hs : Extends s v) :
    Fintype.card {S : Finset (Pt s) //
      S.card = k ∧ Equalizes (S.image (incl hs)) ∧ FullSupport s S} = 0 := by
  obtain ⟨lo,hi,hk,scope⟩ := params range
  have a := (dimension lo hi).1
  unfold size at hk
  rw [hk] at a
  have z : ((source k).filter fun p => p.support == s) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp e
    have term := List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp a).1 p hp)
    have listed := List.contains_iff_mem.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp scope).1 p.support term)
    rw [beq_iff_eq.mp e] at listed
    exact absent (sorted_mem sort listed)
  have h : Extends s (leastBox k s) := ⟨le_max_right ..,le_max_right ..,le_max_right ..⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < scale by decide)
  rw [scaled_family h hv hs lo hi hk, totalCoeff, z]
  rfl

end
end Hamming.Formula
