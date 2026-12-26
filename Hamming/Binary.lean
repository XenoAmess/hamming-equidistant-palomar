module
public import Hamming.Basic

@[expose] public section
namespace Hamming

namespace Binary

variable {b c : ℕ}

abbrev Cell (b c : ℕ) := Fin b × Fin c
abbrev Board (b c : ℕ) := Cell b c → Fin 2

def transversal (f : Board b c) : Finset (Point 2 b c) :=
  Finset.univ.image fun u => (f u, u)

@[simp] theorem mem_transversal (f : Board b c) (x : Fin 2) (u : Cell b c) :
    (x, u) ∈ transversal f ↔ f u = x := by
  simp [transversal]

theorem transversal_injective : Function.Injective (transversal (b := b) (c := c)) := by
  intro f g h
  funext u
  rw [← mem_transversal, h]
  simp

theorem card_transversal (f : Board b c) : (transversal f).card = b * c := by
  unfold transversal
  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  simp

/-- Each vertical binary edge has an endpoint in an equalizer. -/
theorem meets (S : Finset (Point 2 b c)) (hs : Equalizes S) (u : Cell b c) :
    ∃ x : Fin 2, (x, u) ∈ S := by
  by_cases h : (0, u) ∈ S
  · exact ⟨0, h⟩
  by_cases k : (1, u) ∈ S
  · exact ⟨1, k⟩
  obtain ⟨⟨z, w⟩, _, he⟩ := hs _ h _ k (by simp)
  rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl <;> simp [dist] at he

theorem contains_transversal (S : Finset (Point 2 b c)) (hs : Equalizes S) :
    ∃ f : Board b c, transversal f ⊆ S := by
  let f := fun u => Classical.choose (meets S hs u)
  refine ⟨f, ?_⟩
  rintro ⟨x, u⟩ hx
  rw [← (mem_transversal f x u).mp hx]
  exact Classical.choose_spec (meets S hs u)

theorem lower (S : Finset (Point 2 b c)) (hs : Equalizes S) : b*c ≤ S.card := by
  obtain ⟨f, hf⟩ := contains_transversal S hs
  rw [← card_transversal f]
  exact Finset.card_le_card hf

theorem of_card_eq (S : Finset (Point 2 b c)) (hs : Equalizes S) (h : S.card = b*c) :
    ∃ f : Board b c, S = transversal f := by
  obtain ⟨f, hf⟩ := contains_transversal S hs
  exact ⟨f, (Finset.eq_of_subset_of_card_le hf (by rw [card_transversal, h])).symm⟩

def other (x : Fin 2) : Fin 2 := if x = 0 then 1 else 0

theorem other_eq (x y : Fin 2) : other x = y ↔ x ≠ y := by
  unfold other
  split <;> omega

/-- Distance from the unselected endpoint over u to the selected endpoint over w. -/
def score (f : Board b c) (u w : Cell b c) : ℕ :=
  (if f u = f w then 1 else 0) + (if u.1 = w.1 then 0 else 1) +
    (if u.2 = w.2 then 0 else 1)

theorem score_eq (f : Board b c) (u w : Cell b c) :
    score f u w = dist (other (f u), u) (f w, w) := by
  simp [score, dist, other_eq]

theorem equalizes_iff_score (f : Board b c) : Equalizes (transversal f) ↔
    ∀ u v : Cell b c, u ≠ v → ∃ w, score f u w = score f v w := by
  have h (u : Cell b c) : (other (f u), u) ∉ transversal f := by
    rw [mem_transversal, eq_comm, other_eq]
    simp
  constructor
  · intro he u v huv
    obtain ⟨⟨x, w⟩, hx, e⟩ := he _ (h u) _ (h v) (by simp [huv])
    rw [mem_transversal] at hx
    exact ⟨w, by rw [score_eq, score_eq, hx]; exact e⟩
  · rintro he ⟨x, u⟩ hx ⟨y, v⟩ hy ne
    rw [mem_transversal] at hx hy
    rw [← (other_eq _ _).mpr hx] at ne ⊢
    rw [← (other_eq _ _).mpr hy] at ne ⊢
    obtain ⟨w, e⟩ := he u v (fun h => ne (by rw [h]))
    rw [score_eq, score_eq] at e
    exact ⟨(f w, w), by simp, e⟩

theorem third {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (h : i ≠ j) :
    ∃ t, i ≠ t ∧ j ≠ t := by
  have hl : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_pair h, Finset.card_univ, Fintype.card_fin]
    exact hn
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  exact ⟨t, fun he => ht (by simp [he]), fun he => ht (by simp [he])⟩

/-- The portion of the row and column of u outside the rectangle spanned by u and v. -/
def frame (u v w : Cell b c) : Prop :=
  (u.1 = w.1 ∧ u.2 ≠ w.2 ∧ v.2 ≠ w.2) ∨
  (u.2 = w.2 ∧ u.1 ≠ w.1 ∧ v.1 ≠ w.1)

theorem score_frame {f : Board b c} {u v w : Cell b c}
    (hi : u.1 ≠ v.1) (hj : u.2 ≠ v.2) (hf : f u ≠ f v) (hw : f u = f w) :
    score f u w = score f v w ↔ frame u v w := by
  have hv : f v ≠ f w := by rwa [← hw, ne_comm]
  simp only [score, hw, hv, frame]
  grind

def Clear (f : Board b c) : Prop :=
  ∀ u v, u.1 ≠ v.1 → u.2 ≠ v.2 → f u ≠ f v →
    ∃ w, (frame u v w ∧ f u = f w) ∨ (frame v u w ∧ f v = f w)

theorem clear_of_equalizes {f : Board b c} (he : Equalizes (transversal f)) : Clear f := by
  intro u v hi hj hf
  obtain ⟨w, hw⟩ := (equalizes_iff_score f).mp he u v (fun h => hi (by rw [h]))
  by_cases heq : f u = f w
  · exact ⟨w, Or.inl ⟨(score_frame hi hj hf heq).mp hw, heq⟩⟩
  · have hv : f v = f w := by omega
    exact ⟨w, Or.inr ⟨(score_frame (Ne.symm hi) (Ne.symm hj) (Ne.symm hf) hv).mp hw.symm, hv⟩⟩

theorem equalizes_of_clear {f : Board b c}
    (row : ∀ i j k, j ≠ k → f (i,j) = f (i,k) → ∃ t, j ≠ t ∧ k ≠ t)
    (col : ∀ j i l, i ≠ l → f (i,j) = f (l,j) → ∃ t, i ≠ t ∧ l ≠ t)
    (h : Clear f) : Equalizes (transversal f) := by
  rw [equalizes_iff_score]
  rintro ⟨i,j⟩ ⟨l,k⟩ ne
  by_cases hi : i = l
  · subst l
    have hj : j ≠ k := fun e => ne (by rw [e])
    by_cases hf : f (i,j) = f (i,k)
    · obtain ⟨t, ht, ht'⟩ := row i j k hj hf
      exact ⟨(i,t), by simp [score, hf, ht, ht']⟩
    · exact ⟨(i,j), by simp [score, (Ne.symm hf), (Ne.symm hj)]⟩
  by_cases hj : j = k
  · subst k
    by_cases hf : f (i,j) = f (l,j)
    · obtain ⟨t, ht, ht'⟩ := col j i l hi hf
      exact ⟨(t,j), by simp [score, hf, ht, ht']⟩
    · exact ⟨(i,j), by simp [score, (Ne.symm hf), (Ne.symm hi)]⟩
  by_cases hf : f (i,j) = f (l,k)
  · exact ⟨(i,k), by simp [score, hf, (Ne.symm hi), hj]⟩
  obtain ⟨w, hw | hw⟩ := h (i,j) (l,k) hi hj hf
  · exact ⟨w, (score_frame hi hj hf hw.2).mpr hw.1⟩
  · exact ⟨w, ((score_frame (Ne.symm hi) (Ne.symm hj) (Ne.symm hf) hw.2).mpr hw.1).symm⟩

/-- The oriented obstruction (2) in the paper. -/
def Forbidden (f : Board b c) (u v : Cell b c) : Prop :=
  u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ f u = 0 ∧ f v = 1 ∧
  (∀ w, frame u v w → f w = 1) ∧ (∀ w, frame v u w → f w = 0)

theorem clear_iff (f : Board b c) : Clear f ↔ ¬ ∃ u v, Forbidden f u v := by
  constructor
  · rintro h ⟨u, v, hi, hj, h0, h1, a, d⟩
    obtain ⟨w, hw | hw⟩ := h u v hi hj (by omega)
    · have := a w hw.1
      have := hw.2
      omega
    · have := d w hw.1
      have := hw.2
      omega
  · intro h u v hi hj hf
    by_contra bad
    have a (w) (hw : frame u v w) : f w = f v := by
      have : f u ≠ f w := fun e => bad ⟨w, Or.inl ⟨hw, e⟩⟩
      omega
    have d (w) (hw : frame v u w) : f w = f u := by
      have : f v ≠ f w := fun e => bad ⟨w, Or.inr ⟨hw, e⟩⟩
      omega
    by_cases h0 : f u = 0
    · have h1 : f v = 1 := by omega
      exact h ⟨u, v, hi, hj, h0, h1, fun w hw => (a w hw).trans h1,
        fun w hw => (d w hw).trans h0⟩
    · have h1 : f u = 1 := by omega
      have hv : f v = 0 := by omega
      exact h ⟨v, u, hi.symm, hj.symm, hv, h1, fun w hw => (d w hw).trans h1,
        fun w hw => (a w hw).trans hv⟩

theorem large_iff (hb : 3 ≤ b) (hc : 3 ≤ c) (f : Board b c) :
    Equalizes (transversal f) ↔ ¬ ∃ u v, Forbidden f u v := by
  rw [← clear_iff]
  exact ⟨clear_of_equalizes, equalizes_of_clear (fun _ _ _ h _ => third hc h)
    (fun _ _ _ h _ => third hb h)⟩

def Complementary (f : Board 2 c) : Prop := ∀ j, f (0,j) ≠ f (1,j)

def NoTwice (f : Board 2 c) : Prop :=
  ∀ x : Fin 2, (Finset.univ.filter fun j => f (0,j) = x).card ≠ 2

theorem noTwice_iff (f : Board 2 c) : NoTwice f ↔
    ∀ j k, j ≠ k → f (0,j) = f (0,k) →
      ∃ t, j ≠ t ∧ k ≠ t ∧ f (0,j) = f (0,t) := by
  constructor
  · intro h j k hj e
    by_contra bad
    apply h (f (0,j))
    apply Finset.card_eq_two.mpr
    refine ⟨j, k, hj, ?_⟩
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro ht
      by_cases htj : t = j
      · exact Or.inl htj
      right
      by_contra htk
      exact bad ⟨t, Ne.symm htj, Ne.symm htk, ht.symm⟩
    · rintro (rfl | rfl)
      · rfl
      · exact e.symm
  · intro h x hx
    obtain ⟨j, k, hj, hset⟩ := Finset.card_eq_two.mp hx
    have hh (t) : f (0,t) = x ↔ t = j ∨ t = k := by
      simpa using (show t ∈ (Finset.univ.filter fun l => f (0,l) = x) ↔ t ∈ ({j,k} : Finset _) by
        rw [hset])
    have ej := (hh j).mpr (Or.inl rfl)
    have ek := (hh k).mpr (Or.inr rfl)
    obtain ⟨t, a, d, et⟩ := h j k hj (ej.trans ek.symm)
    exact ((hh t).mp (et.symm.trans ej)).elim (Ne.symm a) (Ne.symm d)

theorem complementary_of_equalizes {f : Board 2 c} (he : Equalizes (transversal f)) :
    Complementary f := by
  intro j e
  obtain ⟨⟨i,t⟩, hw⟩ := (equalizes_iff_score f).mp he (0,j) (1,j) (by simp)
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [score, e] at hw

theorem Complementary.column {f : Board 2 c} (h : Complementary f)
    {i l : Fin 2} (hi : i ≠ l) (j : Fin c) : f (i,j) ≠ f (l,j) := by
  rcases (show (i = 0 ∧ l = 1) ∨ (i = 1 ∧ l = 0) by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h j
  · exact (h j).symm

theorem Complementary.row {f : Board 2 c} (h : Complementary f) (i : Fin 2)
    (j k : Fin c) : f (i,j) = f (i,k) ↔ f (0,j) = f (0,k) := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rfl
  · have hj := h j
    have hk := h k
    omega

theorem noTwice_of_clear {f : Board 2 c} (h : Complementary f) (hc : Clear f) :
    NoTwice f := by
  rw [noTwice_iff]
  intro j k hj hf
  have he : f (0,j) ≠ f (1,k) := by rw [hf]; exact h k
  obtain ⟨⟨i,t⟩, h1 | h2⟩ := hc (0,j) (1,k) (by simp) hj he
  · simp only [frame] at h1
    rcases h1 with ⟨⟨rfl, a, d⟩ | ⟨_, a, d⟩, e⟩
    · exact ⟨t, a, d, e⟩
    · omega
  · simp only [frame] at h2
    rcases h2 with ⟨⟨rfl, a, d⟩ | ⟨_, a, d⟩, e⟩
    · exact ⟨t, d, a, hf.trans ((h.row 1 k t).mp e)⟩
    · omega

theorem two_iff (f : Board 2 c) :
    Equalizes (transversal f) ↔ Complementary f ∧ NoTwice f := by
  constructor
  · intro he
    have h := complementary_of_equalizes he
    exact ⟨h, noTwice_of_clear h (clear_of_equalizes he)⟩
  · rintro ⟨h, ht⟩
    rw [noTwice_iff] at ht
    apply equalizes_of_clear
    · intro i j k hj hf
      obtain ⟨t, a, d, _⟩ := ht j k hj ((h.row i j k).mp hf)
      exact ⟨t, a, d⟩
    · intro j i l hi hf
      exact False.elim (h.column hi j hf)
    · rintro ⟨i,j⟩ ⟨l,k⟩ hi hj hf
      have hk : f (i,k) ≠ f (l,k) := h.column hi k
      have he : f (i,j) = f (i,k) := by omega
      obtain ⟨t, a, d, et⟩ := ht j k hj ((h.row i j k).mp he)
      exact ⟨(i,t), Or.inl ⟨Or.inl ⟨rfl, a, d⟩, (h.row i j t).mpr et⟩⟩

/-- With both board dimensions at least three, exactly the matrices avoiding (2) work. -/
theorem large_bases (hb : 3 ≤ b) (hc : 3 ≤ c) (S : Finset (Point 2 b c)) :
    Equalizes S ∧ S.card = b*c ↔ ∃ f : Board b c,
      S = transversal f ∧ ¬ ∃ u v, Forbidden f u v := by
  constructor
  · rintro ⟨he, hcard⟩
    obtain ⟨f, rfl⟩ := of_card_eq S he hcard
    exact ⟨f, rfl, (large_iff hb hc f).mp he⟩
  · rintro ⟨f, rfl, h⟩
    exact ⟨(large_iff hb hc f).mpr h, card_transversal f⟩

/-- With two rows the first row determines the second and no bit has multiplicity two. -/
theorem two_bases (S : Finset (Point 2 2 c)) :
    Equalizes S ∧ S.card = 2*c ↔ ∃ f : Board 2 c,
      S = transversal f ∧ Complementary f ∧ NoTwice f := by
  constructor
  · rintro ⟨he, hcard⟩
    obtain ⟨f, rfl⟩ := of_card_eq S he hcard
    exact ⟨f, rfl, (two_iff f).mp he⟩
  · rintro ⟨f, rfl, h⟩
    exact ⟨(two_iff f).mpr h, card_transversal f⟩

theorem exists_board (hb : 2 ≤ b) (hbc : b ≤ c) :
    ∃ f : Board b c, Equalizes (transversal f) := by
  by_cases h : b = 2
  · subst b
    by_cases hc : c = 2
    · subst c
      let f : Board 2 2 := fun u => if u.1 = u.2 then 0 else 1
      refine ⟨f, (two_iff f).mpr ⟨?_, (noTwice_iff f).mpr ?_⟩⟩
      · intro j
        simp only [f]
        split <;> split <;> omega
      · intro j k hj hf
        simp only [f] at hf
        split at hf <;> split at hf <;> omega
    · refine ⟨Prod.fst, (two_iff _).mpr ⟨fun _ => by simp, (noTwice_iff _).mpr ?_⟩⟩
      intro j k hj _
      obtain ⟨t, a, d⟩ := third (by omega) hj
      exact ⟨t, a, d, rfl⟩
  · refine ⟨fun _ => 0, (large_iff (by omega) (by omega) _).mpr ?_⟩
    rintro ⟨u, v, _, _, _, h1, _⟩
    simp at h1

end Binary

theorem binary_exact {b c : ℕ} (hb : 2 ≤ b) (hbc : b ≤ c) : Exact 2 b c (b*c) := by
  obtain ⟨f, hf⟩ := Binary.exists_board hb hbc
  exact ⟨⟨Binary.transversal f, hf, Binary.card_transversal f⟩, Binary.lower⟩

end Hamming
