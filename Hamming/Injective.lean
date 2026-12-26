module
public import Hamming.Basic

@[expose] public section
namespace Hamming
namespace Injective

/- There are d = r+1 coordinates. Each suffix coordinate i has its own
   alphabet Fin (b i). The row index runs through Fin k. -/
abbrev Tail {r : ℕ} (b : Fin r → ℕ) := (i : Fin r) → Fin (b i)
abbrev Word (a : ℕ) {r : ℕ} (b : Fin r → ℕ) := Fin a × Tail b

variable {a k r : ℕ} {b : Fin r → ℕ}

def dist (x y : Word a b) : ℕ :=
  (if x.1 = y.1 then 0 else 1) + (Finset.univ.filter fun i => x.2 i ≠ y.2 i).card

def Equalizes (R : Fin k → Word a b) : Prop :=
  ∀ x y, (∀ t, x ≠ R t) → (∀ t, y ≠ R t) → x ≠ y →
    ∃ t, dist x (R t) = dist y (R t)

def Columns (R : Fin k → Word a b) : Prop :=
  ∀ i, Function.Injective fun t => (R t).2 i

def rows (R : Fin k → Word a b) (α : Fin a) : Finset (Fin k) :=
  Finset.univ.filter fun t => α = (R t).1

def count (R : Fin k → Word a b) (α : Fin a) : ℕ := (rows R α).card

def Bound (R : Fin k → Word a b) : Prop :=
  ∀ α β : Fin a, α ≠ β → count R α + count R β ≤ k - 2*(r+1) + 1

def others (R : Fin k → Word a b) (α β : Fin a) : Finset (Fin k) :=
  Finset.univ \ (rows R α ∪ rows R β)

@[simp] theorem mem_rows (R : Fin k → Word a b) (α : Fin a) (t : Fin k) :
    t ∈ rows R α ↔ α = (R t).1 := by simp [rows]

@[simp] theorem mem_others (R : Fin k → Word a b) (α β : Fin a) (t : Fin k) :
    t ∈ others R α β ↔ α ≠ (R t).1 ∧ β ≠ (R t).1 := by
  simp [others]

theorem card_others (R : Fin k → Word a b) {α β : Fin a} (ne : α ≠ β) :
    (others R α β).card = k - (count R α + count R β) := by
  have hd : Disjoint (rows R α) (rows R β) := by
    rw [Finset.disjoint_left]
    intro t h g
    exact ne (((mem_rows _ _ _).mp h).trans ((mem_rows _ _ _).mp g).symm)
  rw [others, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_union_of_disjoint hd, Finset.card_univ, Fintype.card_fin]
  rfl

def touched (R : Fin k → Word a b) (z : Tail b) : Finset (Fin k) :=
  Finset.univ.filter fun t => ∃ i, z i = (R t).2 i

@[simp] theorem mem_touched (R : Fin k → Word a b) (z : Tail b) (t : Fin k) :
    t ∈ touched R z ↔ ∃ i, z i = (R t).2 i := by simp [touched]

theorem touched_le {R : Fin k → Word a b} (inj : Columns R) (z : Tail b) :
    (touched R z).card ≤ r := by
  let g (t : ↥(touched R z)) := Classical.choose ((mem_touched R z t).mp t.property)
  have hg (t : ↥(touched R z)) : z (g t) = (R t).2 (g t) :=
    Classical.choose_spec ((mem_touched R z t).mp t.property)
  have hi : Function.Injective g := by
    intro t u e
    apply Subtype.ext
    apply inj (g u)
    have ht := hg t
    rw [e] at ht
    exact ht.symm.trans (hg u)
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective g hi

theorem suffix_full (R : Fin k → Word a b) (z : Tail b) (t : Fin k) :
    (Finset.univ.filter fun i => z i ≠ (R t).2 i).card = r ↔ t ∉ touched R z := by
  have hu : (Finset.univ : Finset (Fin r)).card = r := by simp
  have hh := Finset.card_filter_eq_iff (s := Finset.univ) (p := fun i => z i ≠ (R t).2 i)
  rw [hu] at hh
  rw [hh]
  simp

theorem dist_full (R : Fin k → Word a b) (x : Word a b) (t : Fin k) :
    dist x (R t) = r+1 ↔ x.1 ≠ (R t).1 ∧ t ∉ touched R x.2 := by
  rw [dist, ← suffix_full]
  have h := Finset.card_le_univ (Finset.univ.filter fun i => x.2 i ≠ (R t).2 i)
  rw [Fintype.card_fin] at h
  split <;> omega

theorem sufficient {R : Fin k → Word a b} (hk : 2*(r+1)+1 ≤ k)
    (inj : Columns R) (bound : Bound R) : Equalizes R := by
  intro x y _ _ _
  let U := touched R x.2 ∪ touched R y.2
  have hu : U.card ≤ 2*r := by
    have := Finset.card_union_le (touched R x.2) (touched R y.2)
    have hx := touched_le inj x.2
    have hy := touched_le inj y.2
    unfold U
    omega
  have avoid (t) (h : t ∉ U) : t ∉ touched R x.2 ∧ t ∉ touched R y.2 := by
    simpa [U] using h
  by_cases e : x.1 = y.1
  · have hl : U.card < (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
    obtain ⟨hx, hy⟩ := avoid _ ht
    exact ⟨t, by rw [dist, dist, e, (suffix_full _ _ _).mpr hx, (suffix_full _ _ _).mpr hy]⟩
  · have hl : U.card < (others R x.1 y.1).card := by
      rw [card_others _ e]
      have := bound _ _ e
      omega
    obtain ⟨t, h, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
    obtain ⟨hx, hy⟩ := avoid _ ht
    obtain ⟨ax, ay⟩ := (mem_others _ _ _ _).mp h
    exact ⟨t, ((dist_full _ _ _).mpr ⟨ax, hx⟩).trans ((dist_full _ _ _).mpr ⟨ay, hy⟩).symm⟩

/-- Copying coordinates from the rows of X realizes exactly X as the set touched.
Repeating rows fills unused positions without creating any new matches. -/
theorem realize {R : Fin k → Word a b} (inj : Columns R) (X : Finset (Fin k))
    (h : 0 < X.card) (hr : X.card ≤ r) : ∃ z, touched R z = X := by
  have : Nonempty ↥X := (Finset.card_pos.mp h).to_subtype
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥X ≤ Fintype.card (Fin r) by
      rw [Fintype.card_coe, Fintype.card_fin]; exact hr)
  let g : Fin r → ↥X := Function.invFun e
  have hg : Function.Surjective g := (Function.leftInverse_invFun e.injective).surjective
  refine ⟨fun i => (R (g i)).2 i, ?_⟩
  ext t
  rw [mem_touched]
  constructor
  · rintro ⟨i, hi⟩
    have he : (g i).val = t := inj i hi
    rw [← he]
    exact (g i).property
  · intro ht
    obtain ⟨i, hi⟩ := hg ⟨t,ht⟩
    exact ⟨i, by simp [hi]⟩

theorem outside {R : Fin k → Word a b} (inj : Columns R) (α : Fin a)
    {X : Finset (Fin k)} (z : Tail b) (hz : touched R z = X)
    (ho : 1 < X.card ∨ ∃ t ∈ X, α ≠ (R t).1) : ∀ t, (α,z) ≠ R t := by
  intro t ht
  have one (u) (hu : u ∈ X) : u = t := by
    rw [← hz, mem_touched] at hu
    obtain ⟨i, hi⟩ := hu
    apply inj i
    change (R u).2 i = (R t).2 i
    rw [← ht]
    exact hi.symm
  rcases ho with hc | ⟨u, hu, he⟩
  · obtain ⟨u, hu, v, hv, ne⟩ := Finset.one_lt_card.mp hc
    exact ne ((one u hu).trans (one v hv).symm)
  · apply he
    rw [one u hu, ← ht]

/-- The rows matching at least one coordinate of x and those matching at least
one coordinate of y partition the indices. -/
theorem block {R : Fin k → Word a b} (inj : Columns R) {α β : Fin a} (ne : α ≠ β)
    (X Y : Finset (Fin k)) (hx : 0 < X.card) (hx' : X.card ≤ r)
    (hy : 0 < Y.card) (hy' : Y.card ≤ r)
    (ox : 1 < X.card ∨ ∃ t ∈ X, α ≠ (R t).1)
    (oy : 1 < Y.card ∨ ∃ t ∈ Y, β ≠ (R t).1)
    (part : ∀ t, (α ≠ (R t).1 ∧ t ∉ X) ↔ ¬(β ≠ (R t).1 ∧ t ∉ Y)) :
    ¬ Equalizes R := by
  obtain ⟨z, hz⟩ := realize inj X hx hx'
  obtain ⟨w, hw⟩ := realize inj Y hy hy'
  intro he
  obtain ⟨t, e⟩ := he (α,z) (β,w) (outside inj _ _ hz ox) (outside inj _ _ hw oy)
    (fun heq => ne (Prod.mk.inj heq).1)
  have h := part t
  rw [← hz, ← hw, ← dist_full R (α,z) t, ← dist_full R (β,w) t, e] at h
  exact iff_not_self h

/-- No other rows remain. Choose one common suffix meeting two different rows. -/
theorem no_other {R : Fin k → Word a b} (inj : Columns R) {α β : Fin a}
    (ne : α ≠ β) (hr : 2 ≤ r) (hk : 2 ≤ k)
    (h : (others R α β).card = 0) : ¬ Equalizes R := by
  obtain ⟨X, _, hx⟩ := Finset.exists_subset_card_eq
    (show 2 ≤ (Finset.univ : Finset (Fin k)).card by simpa)
  obtain ⟨z,hz⟩ := realize inj X (by omega) (by omega)
  intro he
  obtain ⟨t,e⟩ := he (α,z) (β,z) (outside inj _ _ hz (Or.inl (by omega)))
    (outside inj _ _ hz (Or.inl (by omega))) (fun heq => ne (Prod.mk.inj heq).1)
  have ht : t ∉ others R α β := by simp [Finset.card_eq_zero.mp h]
  rw [mem_others] at ht
  simp only [dist, Nat.add_right_cancel_iff] at e
  split at e <;> split at e <;> grind

/-- One remaining row. One suffix uses this row, the other two rows of letter α. -/
theorem one_other {R : Fin k → Word a b} (inj : Columns R) {α β : Fin a}
    (ne : α ≠ β) (hr : 2 ≤ r) (h : (others R α β).card = 1)
    (ha : 2 ≤ count R α) : ¬ Equalizes R := by
  obtain ⟨X, hX, hx⟩ := Finset.exists_subset_card_eq (show 2 ≤ (rows R α).card from ha)
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (others R α β).card by omega)
  refine block inj ne X (others R α β) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inr ⟨u, hu, ((mem_others _ _ _ _).mp hu).2⟩) ?_
  intro t
  have hx' (ht : t ∈ X) : α = (R t).1 := (mem_rows _ _ _).mp (hX ht)
  rw [mem_others]
  grind

/-- Partition the remaining rows into two nonempty groups of size at most r. -/
theorem many_others {R : Fin k → Word a b} (inj : Columns R) {α β : Fin a}
    (ne : α ≠ β) (hr : 2 ≤ r) (h : 2 ≤ (others R α β).card)
    (hl : (others R α β).card ≤ 2*r) : ¬ Equalizes R := by
  let D := others R α β
  change 2 ≤ D.card at h
  change D.card ≤ 2*r at hl
  obtain ⟨X,hX,hx⟩ := Finset.exists_subset_card_eq (show min r (D.card-1) ≤ D.card by omega)
  have hy := Finset.card_sdiff_of_subset hX
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (D \ X).card by omega)
  refine block inj ne X (D \ X) (by omega) (by omega) (by omega) (by omega)
    (Or.inr ⟨u,hu,((mem_others _ _ _ _).mp (hX hu)).1⟩)
    (Or.inr ⟨v,hv,((mem_others _ _ _ _).mp (Finset.mem_sdiff.mp hv).1).2⟩) ?_
  intro t
  have hx' (ht : t ∈ X) : α ≠ (R t).1 ∧ β ≠ (R t).1 := (mem_others _ _ _ _).mp (hX ht)
  rw [Finset.mem_sdiff]
  unfold D
  rw [mem_others]
  grind

theorem necessary {R : Fin k → Word a b} (hr : 2 ≤ r) (hk : 2*(r+1)+1 ≤ k)
    (inj : Columns R) (he : Equalizes R) : Bound R := by
  intro α β ne
  by_contra h
  have hd := card_others R ne
  by_cases hz : (others R α β).card = 0
  · exact no_other inj ne hr (by omega) hz he
  by_cases ho : (others R α β).card = 1
  · by_cases ha : 2 ≤ count R α
    · exact one_other inj ne hr ho ha he
    · have hd' := card_others R ne.symm
      exact one_other inj ne.symm hr (by omega) (by omega) he
  exact many_others inj ne hr (by omega) (by omega) he

/-- Theorem 8 for mixed alphabets. The bound ranges over all distinct first
letters, including letters that do not occur in the rows. -/
theorem equalizes_iff {R : Fin k → Word a b} (hr : 2 ≤ r) (hk : 2*(r+1)+1 ≤ k)
    (inj : Columns R) : Equalizes R ↔ Bound R :=
  ⟨necessary hr hk inj, sufficient hk inj⟩

/-- Set formulation, with no chosen ordering on its rows. -/
theorem finset_iff (S : Finset (Word a b)) (hr : 2 ≤ r) (hk : 2*(r+1)+1 ≤ S.card)
    (inj : ∀ i, Set.InjOn (fun z : Word a b => z.2 i) ↑S) :
    (∀ x ∉ S, ∀ y ∉ S, x ≠ y → ∃ z ∈ S, dist x z = dist y z) ↔
    (∀ α β : Fin a, α ≠ β →
      (S.filter fun z => α = z.1).card + (S.filter fun z => β = z.1).card ≤
        S.card - 2*(r+1) + 1) := by
  let R : Fin S.card → Word a b := fun t => (S.equivFin.symm t).val
  have hR (t) : R t ∈ S := (S.equivFin.symm t).property
  have hi : Function.Injective R := by
    intro t u e
    exact S.equivFin.symm.injective (Subtype.ext e)
  have hs (x) (hx : x ∈ S) : ∃ t, R t = x := by
    exact ⟨S.equivFin ⟨x,hx⟩, by simp [R]⟩
  have hc : Columns R := by
    intro i t u e
    exact hi (inj i (hR t) (hR u) e)
  have hcount (α : Fin a) : (S.filter fun z => α = z.1).card = count R α := by
    symm
    refine Finset.card_bij (fun t _ => R t) ?_ (fun _ _ _ _ e => hi e) ?_
    · intro t ht
      exact Finset.mem_filter.mpr ⟨hR t, (mem_rows _ _ _).mp ht⟩
    · intro z hz
      obtain ⟨hz, e⟩ := Finset.mem_filter.mp hz
      obtain ⟨t, rfl⟩ := hs z hz
      exact ⟨t, (mem_rows _ _ _).mpr e, rfl⟩
  simp only [hcount]
  change _ ↔ Bound R
  rw [← equalizes_iff hr hk hc]
  have ho (x) : x ∉ S ↔ ∀ t, x ≠ R t := by
    constructor
    · intro hx t e
      exact hx (e.symm ▸ hR t)
    · intro h hx
      obtain ⟨t,e⟩ := hs x hx
      exact h t e.symm
  constructor
  · intro he x y hx hy ne
    obtain ⟨z,hz,e⟩ := he x ((ho x).mpr hx) y ((ho y).mpr hy) ne
    obtain ⟨t, rfl⟩ := hs z hz
    exact ⟨t,e⟩
  · intro he x hx y hy ne
    obtain ⟨t,e⟩ := he x y ((ho x).mp hx) ((ho y).mp hy) ne
    exact ⟨R t,hR t,e⟩

/-- Pick a letter of maximum multiplicity among a nonempty set of letters. -/
theorem max_letter (R : Fin k → Word a b) (U : Finset (Fin a)) (hu : U.Nonempty) :
    ∃ α ∈ U, ∀ β ∈ U, count R β ≤ count R α := by
  let P (n : ℕ) := ∃ α ∈ U, count R α = n
  have hl (α) : count R α ≤ k := by
    simpa only [count, Fintype.card_fin] using Finset.card_le_univ (rows R α)
  obtain ⟨x,hx⟩ := hu
  obtain ⟨α, hα, e⟩ := Nat.findGreatest_spec (P := P) (hl x) ⟨x,hx,rfl⟩
  refine ⟨α, hα, ?_⟩
  intro β hβ
  rw [e]
  exact Nat.le_findGreatest (hl β) ⟨β,hβ,rfl⟩

/-- The pairwise bound is the bound for the two largest multiplicities.
The second selected letter may have multiplicity zero. -/
theorem two_largest (R : Fin k → Word a b) (ha : 2 ≤ a) :
    ∃ α β : Fin a, α ≠ β ∧ (∀ γ, count R γ ≤ count R α) ∧
      (∀ γ, γ ≠ α → count R γ ≤ count R β) ∧
      (Bound R ↔ count R α + count R β ≤ k - 2*(r+1) + 1) := by
  have hu : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0, by omega⟩, by simp⟩
  obtain ⟨α, hα, hm⟩ := max_letter R _ hu
  have hv : ((Finset.univ : Finset (Fin a)).erase α).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hα, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨β, hβ, hn⟩ := max_letter R _ hv
  have ne := (Finset.mem_erase.mp hβ).1.symm
  have hp (γ) := hm γ (Finset.mem_univ γ)
  have hq (γ) (h : γ ≠ α) := hn γ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ γ⟩)
  refine ⟨α,β,ne,hp,hq, fun h => h _ _ ne, ?_⟩
  intro h x y n
  by_cases e : x = α
  · subst x
    have := hq y n.symm
    omega
  · have := hq x e
    have := hp y
    omega

end Injective
end Hamming
