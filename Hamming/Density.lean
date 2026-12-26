module
public import Hamming.DensityArrays
public import Hamming.DensityWords
public import Hamming.DensityFormula
public import Hamming.Dimension

@[expose] public section
namespace Hamming.Density
open scoped Classical

/-- Count the actual minimum sets directly from the defining quantifiers. -/
noncomputable def minimumCount (a b c : ℕ) :=
  Fintype.card {S : Finset (Point a b c) // Equalizes S ∧
    ∀ T : Finset (Point a b c), Equalizes T → S.card ≤ T.card}

variable {a b c k : ℕ}

private def flip (x : Point a b c) : Point a c b := (x.1,x.2.2,x.2.1)

private theorem flipped {S : Finset (Point a b c)} (h : Equalizes S) :
    Equalizes (S.image flip) ∧ (S.image flip).card = S.card := by
  have inj : Function.Injective (flip (a := a) (b := b) (c := c)) :=
    fun _ _ e => congrArg flip e
  refine ⟨?_, Finset.card_image_of_injective _ inj⟩
  intro x hx y hy ne
  have outside (x : Point a c b) (hx : x ∉ S.image flip) : flip x ∉ S :=
    fun h => hx (Finset.mem_image_of_mem flip h)
  obtain ⟨z,hz,eq⟩ := h _ (outside x hx) _ (outside y hy) (fun e => ne (congrArg flip e))
  exact ⟨_, Finset.mem_image_of_mem flip hz, by
    simpa [dist,flip,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using! eq⟩

private theorem swap_exact (h : Exact a c b k) : Exact a b c k := by
  obtain ⟨⟨S,hs,hk⟩,lower⟩ := h
  obtain ⟨he,hc⟩ := flipped hs
  refine ⟨⟨_,he,hc.trans hk⟩,?_⟩
  intro T ht
  exact (lower _ (flipped ht).1).trans (flipped ht).2.le

theorem dimension_rows (ha : 3 ≤ a) (hb : a ≤ b) (hc : a ≤ c) : Exact a b c (rows a) := by
  have eq (x y : ℕ) : value a x y = rows a := by
    simp [rows,value,show a ≠ 2 by omega]
  rcases le_total b c with h | h
  · rw [← eq b c]; exact dimension (by omega) hb h
  · rw [← eq c b]; exact swap_exact (dimension (by omega) hc h)

theorem minimumCount_eq (ha : 3 ≤ a) (hb : a ≤ b) (hc : a ≤ c) :
    minimumCount a b c = equalizerCount a (rows a) b c := by
  obtain ⟨⟨U,hu,ku⟩,lower⟩ := dimension_rows ha hb hc
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro S
  constructor
  · rintro ⟨hs,hmin⟩
    exact ⟨Nat.le_antisymm ((hmin U hu).trans ku.le) (lower S hs),hs⟩
  · rintro ⟨hk,hs⟩
    exact ⟨hs,fun T ht => hk.le.trans (lower T ht)⟩

theorem leading_eq (a : ℕ) (ha : 3 ≤ a) : words a (rows a) = leading a := by
  by_cases hi : 7 ≤ a
  · rw [show rows a = 7 by unfold rows value; split_ifs <;> omega,
        show leading a = a.descFactorial 7 by unfold leading; split_ifs <;> first | rfl | omega,
        ← injections]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fits_iff hi))
  rcases (show a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 by omega) with rfl|rfl|rfl|rfl
  · exact words3
  · exact words4
  · exact words5
  · exact words6

/-- Joint density of minimum distance-equalizer sets. This proof uses the
dimension theorem and projection criterion, independently of the explicit count. -/
theorem minimum_limit (a : ℕ) (ha : 3 ≤ a) :
    Limit (minimumCount a) a (rows a) (leading a) (a^rows a) := by
  have hk : 7 ≤ rows a := by unfold rows value; split_ifs <;> omega
  rw [← leading_eq a ha]
  apply from_numerator (C := a^rows a * (2*rows a*rows a))
    (by omega : 0 < a) (by omega : 0 < a)
  intro b c m hb hc mb mc
  rw [minimumCount_eq ha hb hc]
  exact array_bound a _ hk b c m mb mc

end Hamming.Density
