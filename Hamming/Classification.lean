module
public import Hamming.AssemblyLoss

@[expose] public section
namespace Hamming.Classification

open Assembly Automorph Orbit Realize Formula
open scoped Classical
noncomputable section

variable {u : Row} {t : Entry}

private theorem min_orders (u : Row) (σ : Equiv.Perm Axis) :
    min (orders u σ).1 (min (orders u σ).2.1 (orders u σ).2.2) = minSide u := by
  have le (v : Row) (τ : Equiv.Perm Axis) : minSide v ≤ minSide (orders v τ) := by
    have each (k : Axis) : minSide v ≤ get v k := by
      rcases Embedding.axis_cases k with rfl|rfl|rfl
      · exact (min_le_left ..).trans (min_le_left ..)
      · exact (min_le_left ..).trans (min_le_right ..)
      · exact min_le_right ..
    exact le_min (le_min (each _) (each _)) (each _)
  rw [← min_assoc]
  have rev := le (orders u σ) σ.symm
  rw [Embedding.orders_inv] at rev
  exact le_antisymm rev (le u σ)

/-- Every presentation uses distinct letters for the blocks of each column,
so each support fits in its assigned alphabet. -/
theorem assigned_support (ht : t ∈ table) (p : Presentation t.rows u) :
    t.support.1 ≤ (orders u p.1).1 ∧ t.support.2.1 ≤ (orders u p.1).2.1 ∧
    t.support.2.2 ≤ (orders u p.1).2.2 := by
  have bounds (k : Axis) : get t.support k ≤ get (orders u p.1) k := by
    let a := Embedding.split t.rows u p.1 p.2
    have covers := Embedding.covers (verified t ht)
    rw [Embedding.get_orders]
    obtain ⟨i,rfl⟩ := p.1.surjective k
    rw [Equiv.symm_apply_apply]
    rcases Embedding.axis_cases i with rfl|rfl|rfl
    · exact ((covers _).relabel a.1 le_rfl).1
    · exact ((covers _).relabel a.2.1 le_rfl).1
    · exact ((covers _).relabel a.2.2 le_rfl).1
  exact ⟨bounds 0,bounds 1,bounds 2⟩

/-- On a presented set the flag test is equivalent to the original
outside-pair condition, including when no spare letter is available. -/
theorem flag_iff (ht : t ∈ table) (p : Presentation t.rows u) :
    Equalizes (image p) ↔
      fit t (orders u p.1).1 (orders u p.1).2.1 (orders u p.1).2.2 = true := by
  have h := verified t ht
  have hs : (image p).Nonempty := by
    apply Finset.card_pos.mp
    rw [image_card p h.rows.1]
    exact lt_of_lt_of_le (by decide : 0 < 7) h.fields.2.1
  have sv := Assembly.survives_iff (Extends.refl u) (image p) hs
  rw [show incl (Extends.refl u) = id from rfl, Finset.image_id] at sv
  exact sv.symm.trans (Embedding.survives_iff (m:=u) h le_rfl le_rfl le_rfl p)

/-- Theorem 5. The minima field and the maximal flags select exactly the
minimum distance-equalizer sets. The shortest side may be in any position. -/
theorem basis_iff (lo : 3 ≤ minSide u) (hi : minSide u ≤ 6) (S : Finset (Pt u)) :
    Basis S ↔ ∃ t ∈ table, minSide u ∈ t.minima ∧
      ∃ p : Presentation t.rows u, image p = S ∧
        fit t (orders u p.1).1 (orders u p.1).2.1 (orders u p.1).2.2 = true := by
  rw [Assembly.basis_iff (exact_min lo)]
  constructor
  · rintro ⟨he,hk⟩
    obtain ⟨t,ht,p,hp,len⟩ := Assembly.complete S lo hi he hk
    have valid := verified t ht
    have flag := (flag_iff ht p).mp (hp ▸ he)
    obtain ⟨b₁,b₂,b₃⟩ := assigned_support ht p
    refine ⟨t,ht,?_,p,hp,flag⟩
    apply (realizes_iff t ht _).mp
    exact ⟨lo,hi,valid.rows.1,len,_,_,_,min_orders u p.1,
      (valid.support_iff _ _ _).mpr ⟨b₁,b₂,b₃⟩,(valid.equal_iff b₁ b₂ b₃).mpr flag⟩
  · rintro ⟨t,ht,hm,p,rfl,hf⟩
    have h := (realizes_iff t ht _).mpr hm
    exact ⟨(flag_iff ht p).mpr hf,(image_card p h.2.2.1).trans h.2.2.2.1⟩

variable {x y n k : ℕ}

private theorem unique_size {a b c i j : ℕ} (h : Exact a b c i) (h' : Exact a b c j) :
    i = j := by
  obtain ⟨S,hs,cs⟩ := h.1
  obtain ⟨T,ht,ct⟩ := h'.1
  exact le_antisymm ((h.2 T ht).trans ct.le) ((h'.2 S hs).trans cs.le)

private theorem binary_any (hy : 2 ≤ y) (hn : 2 ≤ n) : Exact 2 y n (y*n) := by
  rcases Nat.le_total y n with h|h
  · exact binary_exact hy h
  rw [Nat.mul_comm]
  exact (exchange23 2 y n).2 _ (binary_exact hn h)

/-- A common minimum size is impossible if either box has a binary
factor. This includes all ties among the shortest sides. -/
theorem same_dimension_iff (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 2 ≤ n) :
    (∃ k, Exact x y n k ∧ Exact x y (n+1) k) ↔
      3 ≤ min (min x y) n ∧ ¬ (n < min x y ∧ (n = 3 ∨ n = 4 ∨ n = 6)) := by
  by_cases bx : x = 2
  · subst x
    constructor
    · rintro ⟨k,old,new⟩
      have h := (unique_size (binary_any hy hn) old).trans
        (unique_size new (binary_any hy (Nat.le_succ_of_le hn)))
      rw [Nat.mul_succ] at h
      omega
    · omega
  by_cases by' : y = 2
  · subst y
    constructor
    · rintro ⟨k,old,new⟩
      have h := (unique_size ((exchange12 x 2 n).2 _ (binary_any hx hn)) old).trans
        (unique_size new ((exchange12 x 2 (n+1)).2 _ (binary_any hx (Nat.le_succ_of_le hn))))
      rw [Nat.mul_succ] at h
      omega
    · omega
  by_cases bn : n = 2
  · subst n
    constructor
    · rintro ⟨k,old,new⟩
      have ho : Exact x y 2 (x*y) :=
        (exchange23 x y 2).2 _ ((exchange12 x 2 y).2 _ (binary_any hx hy))
      have lo : 3 ≤ minSide (x,y,3) := by simp only [minSide]; omega
      have h := (unique_size ho old).trans (unique_size new (exact_min lo))
      have hm : minSide (x,y,3) = 3 := by simp only [minSide]; omega
      have big := Nat.mul_le_mul (show 3 ≤ x by omega) (show 3 ≤ y by omega)
      rw [size,hm] at h
      change x*y = 7 at h
      omega
    · omega
  have lo : 3 ≤ min (min x y) n := by omega
  have old := exact_min (u:=(x,y,n)) lo
  have new := exact_min (u:=(x,y,n+1)) (show 3 ≤ min (min x y) (n+1) by omega)
  rw [← changes_iff lo,not_not]
  constructor
  · rintro ⟨k,ho,hnew⟩
    exact ⟨lo,(unique_size old ho).trans (unique_size hnew new)⟩
  · rintro ⟨_,eq⟩
    rw [eq] at old
    exact ⟨_,old,new⟩

/-- Abstract. With the unchanged orders sorted, a drop at fixed minimum
size occurs precisely at a tied three-letter minimum. -/
theorem same_decline_iff (hx : 2 ≤ x) (hxy : x ≤ y) (hn : 2 ≤ n) :
    ((∃ k, Exact x y n k ∧ Exact x y (n+1) k) ∧ N x y (n+1) < N x y n) ↔
      n = 3 ∧ x = 3 := by
  rw [same_dimension_iff hx (hx.trans hxy) hn,(sign_iff hx hxy hn).1, Changes.decline]
  omega

/-- For either order of the fixed axes, once the two exact sizes agree
the growing alphabet and one other shortest alphabet must both have order three. -/
theorem decline_given_exact (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 2 ≤ n)
    (old : Exact x y n k) (new : Exact x y (n+1) k) :
    N x y (n+1) < N x y n ↔ n = 3 ∧ min x y = 3 := by
  rcases Nat.le_total x y with hxy|hyx
  · rw [min_eq_left hxy,← same_decline_iff hx hxy hn]
    exact (and_iff_right (show ∃ j, Exact x y n j ∧ Exact x y (n+1) j from ⟨k,old,new⟩)).symm
  rw [min_eq_right hyx,(exchange12 x y (n+1)).1,(exchange12 x y n).1,
    ← same_decline_iff hy hyx hn]
  have fixed : ∃ j, Exact y x n j ∧ Exact y x (n+1) j :=
    ⟨k,(exchange12 y x n).2 _ old,(exchange12 y x (n+1)).2 _ new⟩
  exact (and_iff_right fixed).symm

end
end Hamming.Classification
