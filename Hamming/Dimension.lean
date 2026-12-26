module
public import Hamming.Table.All6
public import Hamming.Table.All7
public import Hamming.Table.All8
public import Hamming.Binary
public import Hamming.Upper

@[expose] public section
namespace Hamming
open Mask
variable {a b c : ℕ}

private theorem lower_at {k : ℕ} (cert : All k) (pos : 0 < k) (ha : k-3 ≤ a)
    (hb : k-3 ≤ b) (hc : k-3 ≤ c) (cap : a ≤ 6 ∨ k ≤ 6)
    (hs : k ≤ a * (b*c)) (S : Finset (Point a b c)) (he : Equalizes S) :
    k + 1 ≤ S.card := by
  by_contra h
  have hu : k ≤ (Finset.univ : Finset (Point a b c)).card := by simpa [Point] using hs
  obtain ⟨T,st,_,ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S)
    (show S.card ≤ k by omega) hu
  exact exclude cert pos ha hb hc cap T (he.mono st) ht

theorem dimension (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    Exact a b c (value a b c) := by
  by_cases e : a = 2
  · subst a
    exact binary_exact hab hbc
  have h : 3 ≤ a := by omega
  have sz : 3*(3*3) ≤ a*(b*c) :=
    Nat.mul_le_mul h (Nat.mul_le_mul (by omega) (by omega))
  refine ⟨nonbinary_upper h hab hbc, ?_⟩
  by_cases f : a = 4
  · rw [show value a b c = 7+1 by subst a; rfl]
    exact lower_at all7 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases g : a = 5 ∨ a = 6
  · rw [show value a b c = 8+1 by rcases g with rfl|rfl <;> rfl]
    exact lower_at all8 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show value a b c = 6+1 by unfold value; split_ifs <;> omega]
  exact lower_at all6 (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
end Hamming
