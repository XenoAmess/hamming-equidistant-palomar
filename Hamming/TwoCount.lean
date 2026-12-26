module
public import Hamming.Binary
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
namespace Hamming.Binary

open Finset
open scoped Classical
variable {c : ℕ}

def pattern (s : Finset (Fin c)) : Board 2 c :=
  fun u => if u.2 ∈ s then u.1 else if u.1 = 0 then 1 else 0

theorem zeroes (s : Finset (Fin c)) :
    univ.filter (fun j => pattern s (0,j) = 0) = s := by
  ext j
  by_cases h : j ∈ s <;> simp [pattern, h]

theorem ones (s : Finset (Fin c)) :
    univ.filter (fun j => pattern s (0,j) = 1) = sᶜ := by
  ext j
  by_cases h : j ∈ s <;> simp [pattern, h]

theorem pattern_inj : Function.Injective (pattern (c := c)) := by
  intro s t h
  rw [← zeroes s, h, zeroes t]

theorem pattern_good (s : Finset (Fin c)) :
    NoTwice (pattern s) ↔ s.card ≠ 2 ∧ sᶜ.card ≠ 2 := by
  constructor
  · intro h
    exact ⟨by simpa only [zeroes] using h 0, by simpa only [ones] using h 1⟩
  · intro h x
    rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
    · rw [zeroes]; exact h.left
    · rw [ones]; exact h.right

theorem pattern_comp (s : Finset (Fin c)) : Complementary (pattern s) := by
  intro j
  by_cases h : j ∈ s <;> simp [pattern, h]

theorem comp_pattern (f : Board 2 c) (h : Complementary f) :
    ∃ s, f = pattern s := by
  refine ⟨univ.filter (fun j => f (0,j) = 0), ?_⟩
  funext ⟨i,j⟩
  have := h j
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    simp [pattern] <;> split <;> omega

/-- The two bad cardinality conditions overlap precisely for c = 4. -/
theorem two_count (c : ℕ) :
    Fintype.card {S : Finset (Point 2 2 c) // Equalizes S ∧ S.card = 2*c} =
      2^c + (if c = 4 then 6 else 0) - 2 * c.choose 2 := by
  let A := powersetCard 2 (univ : Finset (Fin c))
  let B := A.image (fun s => sᶜ)
  have ma (s) : s ∈ A ↔ s.card = 2 := by simp [A]
  have mb (s) : s ∈ B ↔ sᶜ.card = 2 := by
    constructor
    · intro h
      obtain ⟨t, ht, rfl⟩ := mem_image.mp h
      simpa using (ma t).mp ht
    · intro h
      exact mem_image.mpr ⟨sᶜ, (ma _).mpr h, compl_compl _⟩
  have ca : A.card = c.choose 2 := by simp [A]
  have cb : B.card = c.choose 2 := by
    rw [card_image_of_injective A (fun x y e => by simpa using congrArg (fun s => sᶜ) e)]
    exact ca
  have ci : (A ∩ B).card = if c = 4 then 6 else 0 := by
    split
    · next eq =>
      have ab : A ∩ B = A := by
        ext s
        rw [mem_inter, ma, mb, card_compl, Fintype.card_fin]
        omega
      rw [ab, ca, eq]
      decide
    · next ne =>
      suffices A ∩ B = ∅ by simp [this]
      ext s
      rw [mem_inter, ma, mb, card_compl, Fintype.card_fin]
      simp only [notMem_empty, iff_false]
      omega
  have good : (univ.filter (fun S : Finset (Point 2 2 c) => Equalizes S ∧ S.card = 2*c)) =
      (A ∪ B)ᶜ.image (transversal ∘ pattern) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, two_bases, mem_image, mem_compl, mem_union,
      ma, mb, not_or, Function.comp_apply]
    constructor
    · rintro ⟨f, rfl, hc, h⟩
      obtain ⟨s,rfl⟩ := comp_pattern f hc
      exact ⟨s, (pattern_good _).mp h, rfl⟩
    · rintro ⟨s,h,rfl⟩
      exact ⟨pattern s, rfl, pattern_comp s, (pattern_good _).mpr h⟩
  rw [Fintype.card_subtype, good, card_image_of_injective _ (transversal_injective.comp pattern_inj),
    card_compl, Fintype.card_finset, Fintype.card_fin]
  have h := card_union_add_card_inter A B
  rw [ca, cb, ci] at h
  omega

end Hamming.Binary
