module
public import Hamming.Realize.Check
public import Hamming.Placement

@[expose] public section
namespace Hamming.Realize

/-- Realizability in the middle range. The three sides follow the template's
column order, so the smallest one may occur in any position. -/
def Realizable (t : Entry) (a : ℕ) : Prop :=
  3 ≤ a ∧ a ≤ 6 ∧ t.rows.Nodup ∧ t.rows.length = value a a a ∧
  ∃ x y z : ℕ, min x (min y z) = a ∧
    (∀ r ∈ t.rows, Inside x y z r) ∧ EqualList x y z t.rows

theorem value_at_minimum {a : ℕ} (h : 3 ≤ a) (b c : ℕ) :
    value a a a = value a b c := by
  simp [value, show a ≠ 2 by omega]

variable {t : Entry}

theorem Valid.full (h : Valid t) : Full t := h.fields.2.2.2.2.2.1

theorem Valid.support_iff (h : Valid t) (x y z : ℕ) :
    (∀ r ∈ t.rows, Inside x y z r) ↔
      t.support.1 ≤ x ∧ t.support.2.1 ≤ y ∧ t.support.2.2 ≤ z := by
  obtain ⟨hi,hj,hk⟩ := h.full
  constructor
  · intro hs
    refine ⟨?_,?_,?_⟩
    · by_contra bad
      obtain ⟨r, hr, he⟩ := hi x (List.mem_range.mpr (by omega))
      have := (hs r hr).1
      omega
    · by_contra bad
      obtain ⟨r, hr, he⟩ := hj y (List.mem_range.mpr (by omega))
      have := (hs r hr).2.1
      omega
    · by_contra bad
      obtain ⟨r, hr, he⟩ := hk z (List.mem_range.mpr (by omega))
      have := (hs r hr).2.2
      omega
  · rintro ⟨hx,hy,hz⟩ r hr
    obtain ⟨hi,hj,hk⟩ := h.rows.2 r hr
    exact ⟨hi.trans_le hx,hj.trans_le hy,hk.trans_le hz⟩

theorem Valid.check_iff (h : Valid t) (x y z : Bool) :
    EqualList (t.support.1+x.toNat) (t.support.2.1+y.toNat)
      (t.support.2.2+z.toNat) t.rows ↔ accepts t (mask x y z) = true := by
  have ht := h.checked x y z
  unfold test at ht
  cases e : accepts t (mask x y z) <;> simp [e] at ht ⊢ <;> exact ht

theorem compressed_side {s n : ℕ} (hs : s ≤ n) :
    min n (s+1) = s + (decide (s < n)).toNat := by
  by_cases h : s < n
  · simp [h]; exact h
  · have : s = n := by omega
    simp [this]

/-- The maximal-flag field decides the actual outside-pair test on every box
large enough to contain the rows, including unbounded extensions. -/
theorem Valid.equal_iff (h : Valid t) {x y z : ℕ}
    (hx : t.support.1 ≤ x) (hy : t.support.2.1 ≤ y) (hz : t.support.2.2 ≤ z) :
    EqualList x y z t.rows ↔ fit t x y z = true := by
  rw [Boxes.compress h.fields.1 h.rows.2, compressed_side hx, compressed_side hy,
    compressed_side hz]
  exact h.check_iff _ _ _

theorem Valid.smallest_box (h : Valid t) (a : ℕ) :
    (∃ x y z : ℕ, min x (min y z) = a ∧
      (∀ r ∈ t.rows, Inside x y z r) ∧ EqualList x y z t.rows) ↔
    t.support.1 ≤ a ∧
      fit t (max a t.support.1) (max a t.support.2.1) (max a t.support.2.2) = true := by
  rw [← h.equal_iff (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)]
  obtain ⟨_,_,_,h12,h23,_⟩ := h.fields
  constructor
  · rintro ⟨x,y,z,hm,hs,he⟩
    obtain ⟨hx,hy,hz⟩ := (h.support_iff x y z).mp hs
    exact ⟨by omega, Boxes.restrict he (by omega) (by omega) (by omega)⟩
  · rintro ⟨h1,he⟩
    exact ⟨_,_,_, by omega, (h.support_iff _ _ _).mpr
      ⟨le_max_right _ _,le_max_right _ _,le_max_right _ _⟩, he⟩

theorem Valid.realizes_iff (h : Valid t) (a : ℕ) :
    Realizable t a ↔ a ∈ t.minima := by
  obtain ⟨_,_,_,_,_,_,_,_,hm⟩ := h.fields
  have small : a ∈ [3,4,5,6] ↔ 3 ≤ a ∧ a ≤ 6 := by simp; omega
  rw [Realizable, h.smallest_box a, hm, List.mem_filter, small]
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq, h.rows.1, true_and, and_assoc]

end Hamming.Realize
