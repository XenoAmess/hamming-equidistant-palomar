module
public import Hamming.Dimension

@[expose] public section
namespace Hamming
open Mask

/-- There is one bit for each restricted growth word. -/
theorem partition_sizes :
    width 6 = 203 ∧ width 7 = 877 ∧ width 8 = 4140 ∧ width 9 = 21147 :=
  ⟨width_six, width_seven, width_eight, by decide +kernel⟩

/-- The three empty rows of the search table as a statement on actual sets. -/
theorem exclusions {a b c k : ℕ} (S : Finset (Point a b c))
    (sizes : (k = 6 ∧ 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c) ∨
             (k = 7 ∧ 4 ≤ a ∧ a ≤ 6 ∧ 4 ≤ b ∧ 4 ≤ c) ∨
             (k = 8 ∧ 5 ≤ a ∧ a ≤ 6 ∧ 5 ≤ b ∧ 5 ≤ c))
    (h : S.card = k) : ¬ Equalizes S := by
  intro good
  rcases sizes with ⟨rfl,u,v,w⟩ | ⟨rfl,u,cap,v,w⟩ | ⟨rfl,u,cap,v,w⟩
  · exact exclude all6 (by decide) u v w (.inr le_rfl) S good h
  · exact exclude all7 (by decide) u v w (.inl cap) S good h
  · exact exclude all8 (by decide) u v w (.inl cap) S good h

/-- Arithmetic of the rejection count, given the measured numbers of arrays
and successful arrays in the four lines of data/cross.txt. -/
theorem recheck_total (total pass : Fin 4 → ℕ)
    (ht : total 0 = 19635 ∧ total 1 = 263431 ∧ total 2 = 4977521 ∧ total 3 = 91958051)
    (hp : pass 0 = 0 ∧ pass 1 = 3363 ∧ pass 2 = 330 ∧ pass 3 = 11265) :
    (total 0 - pass 0) + (total 1 - pass 1) + (total 2 - pass 2) +
      (total 3 - pass 3) = 97203680 := by omega

end Hamming
