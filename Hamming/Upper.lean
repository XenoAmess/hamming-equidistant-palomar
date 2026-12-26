module
public import Hamming.Basic

@[expose] public section
namespace Hamming

variable {a b c : ℕ}

-- Clip all letters beyond the target alphabet to its last letter.
private def clip {m n : ℕ} (hm : 0 < m) (x : Fin n) : Fin m :=
  ⟨min x.val (m - 1), by omega⟩

-- A row letter below r is preserved when the smaller box has a spare
-- letter for overflow, or when there can be no overflow.
private theorem clip_match {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ≤ m) (spare : m ≤ n ∨ r < n)
    (x : Fin m) (z : Fin n) (hz : z.val < r) :
    clip hn x = z ↔ x = clip hm z := by
  rw [← Fin.val_eq_val, ← Fin.val_eq_val]
  simp only [clip]
  omega

-- The first column uses letters below r, and each of the other two
-- columns uses letters below 3.  Test even coincident outside words:
-- two different words can have the same clipped image.
private theorem transfer {d r : ℕ} (hd : 0 < d) (ha : 0 < a)
    (hb : 3 ≤ b) (hc : 3 ≤ c) (hr : r ≤ a) (spare : a ≤ d ∨ r < d)
    (T : Finset (Point d 4 4))
    (rows : ∀ z ∈ T, z.1.val < r ∧ z.2.1.val < 3 ∧ z.2.2.val < 3)
    (test : ∀ x ∉ T, ∀ y ∉ T, ∃ z ∈ T, dist x z = dist y z) :
    ∃ S : Finset (Point a b c), Equalizes S ∧ S.card = T.card := by
  have hb' : 0 < b := by omega
  have hc' : 0 < c := by omega
  have four : 0 < 4 := by decide
  let project (x : Point a b c) : Point d 4 4 :=
    (clip hd x.1, clip four x.2.1, clip four x.2.2)
  let liftRow (z : Point d 4 4) : Point a b c :=
    (clip ha z.1, clip hb' z.2.1, clip hc' z.2.2)
  have compat (x : Point a b c) (z : Point d 4 4) (hz : z ∈ T) :
      (project x = z ↔ x = liftRow z) ∧ dist (project x) z = dist x (liftRow z) := by
    obtain ⟨h₁, h₂, h₃⟩ := rows z hz
    have e₁ := clip_match ha hd hr spare x.1 z.1 h₁
    have e₂ := clip_match hb' four hb (.inr (by decide)) x.2.1 z.2.1 h₂
    have e₃ := clip_match hc' four hc (.inr (by decide)) x.2.2 z.2.2 h₃
    simp only [project, liftRow, Prod.ext_iff, dist, e₁, e₂, e₃, and_self]
  refine ⟨T.image liftRow, ?_, Finset.card_image_of_injOn ?_⟩
  · have outside (x : Point a b c) (hx : x ∉ T.image liftRow) : project x ∉ T := by
      intro h
      exact hx (Finset.mem_image.mpr ⟨project x, h, ((compat x _ h).1.mp rfl).symm⟩)
    intro x hx y hy _
    obtain ⟨z, hz, e⟩ := test _ (outside x hx) _ (outside y hy)
    exact ⟨liftRow z, Finset.mem_image_of_mem _ hz,
      (compat x z hz).2.symm.trans (e.trans (compat y z hz).2)⟩
  · intro z hz w hw e
    exact ((compat (liftRow z) z hz).1.mpr rfl).symm.trans
      ((compat (liftRow z) w hw).1.mpr e)

private theorem diagonal (ha : 7 ≤ a) (hb : 7 ≤ b) (hc : 7 ≤ c) :
    ∃ S : Finset (Point a b c), Equalizes S ∧ S.card = 7 := by
  let row (i : Fin 7) : Point a b c := (i.castLE ha, i.castLE hb, i.castLE hc)
  have inj : Function.Injective row :=
    fun _ _ h => Fin.castLE_injective ha (congrArg Prod.fst h)
  refine ⟨Finset.univ.image row, ?_, (Finset.card_image_of_injective _ inj).trans
    (Finset.card_fin 7)⟩
  intro x _ y _ _
  let used := [x.1.val, x.2.1.val, x.2.2.val, y.1.val, y.2.1.val, y.2.2.val]
  have few : used.toFinset.card < (Finset.range 7).card := by
    rw [Finset.card_range]
    exact Nat.lt_of_le_of_lt used.toFinset_card_le (by simp [used])
  obtain ⟨i, hi, hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card few
  let j : Fin 7 := ⟨i, Finset.mem_range.mp hi⟩
  refine ⟨row j, Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩
  simp [used] at hfree
  simp [dist, row, j, ← Fin.val_eq_val, Ne.symm, hfree]

private def rows₇ : Finset (Point 3 4 4) :=
  {(0, 0, 0), (1, 0, 0), (2, 0, 0), (0, 1, 0), (0, 2, 0), (0, 0, 1), (0, 0, 2)}

private def rows₈ : Finset (Point 4 4 4) :=
  {(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0),
   (0, 1, 0), (0, 2, 0), (0, 0, 1), (0, 0, 2)}

private def rows₉ : Finset (Point 4 4 4) :=
  {(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 2, 0),
   (1, 0, 0), (1, 1, 1), (2, 0, 0)}

private theorem check₇ : ∀ x ∉ rows₇, ∀ y ∉ rows₇,
    ∃ z ∈ rows₇, dist x z = dist y z := by decide +kernel

private theorem check₈ : ∀ x ∉ rows₈, ∀ y ∉ rows₈,
    ∃ z ∈ rows₈, dist x z = dist y z := by decide +kernel

private theorem check₉ : ∀ x ∉ rows₉, ∀ y ∉ rows₉,
    ∃ z ∈ rows₉, dist x z = dist y z := by decide +kernel

/-- Attainment of the dimension bound for three nonbinary factors. -/
theorem nonbinary_upper (ha : 3 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ S : Finset (Point a b c), Equalizes S ∧ S.card = value a b c := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  by_cases h₃ : a = 3
  · subst a
    rw [show value 3 b c = rows₇.card by rfl]
    exact transfer (r := 3) (by decide) (by decide) hb hc (by decide) (.inl le_rfl)
      rows₇ (by decide +kernel) check₇
  by_cases h₄ : a = 4
  · subst a
    rw [show value 4 b c = rows₈.card by rfl]
    exact transfer (r := 4) (by decide) (by decide) hb hc (by decide) (.inl le_rfl)
      rows₈ (by decide +kernel) check₈
  by_cases h₆ : a ≤ 6
  · have card : rows₉.card = 9 := by decide +kernel
    rw [show value a b c = rows₉.card by rw [card]; unfold value; split_ifs <;> omega]
    exact transfer (r := 3) (by decide) (by omega) hb hc ha (.inr (by decide))
      rows₉ (by decide +kernel) check₉
  rw [show value a b c = 7 by unfold value; split_ifs <;> omega]
  exact diagonal (by omega) (by omega) (by omega)

end Hamming
