module
public import Hamming.EmbeddingAxes

@[expose] public section
/-! Count presentations in the original box that survive in a larger box.
The embeddings of the occupied letters are chosen in the original box.
Only the spare-letter test uses the dimensions of the larger box. -/

namespace Hamming.Embedding
open Hamming.Automorph Hamming.Orbit Hamming.Realize Hamming.Formula
open scoped Classical
noncomputable section

variable {t : Entry} {n m : Row}

/-- Transport equalization, including points of the set itself, along a
distance-preserving bijection of the two boxes. -/
theorem transfer {L : List Row} (p : Presentation L n) (u : Row)
    (e : Equiv.Perm Row)
    (he : ∀ i, e (L.get i) = encode (n:=n) (p.2.val i))
    (hb : ∀ x, Inside u.1 u.2.1 u.2.2 x ↔ Inside m.1 m.2.1 m.2.2 (e x))
    (hd : ∀ x y, D (e x) (e y) = D x y) :
    Survives (n:=n) m (image p) ↔ EqualList u.1 u.2.1 u.2.2 L := by
  constructor
  · intro hs x y hx hy
    obtain ⟨z, hz, hw⟩ := hs (e x) (e y) ((hb x).mp hx) ((hb y).mp hy)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    refine ⟨L.get i, List.get_mem _ _, ?_⟩
    simpa only [← he, e.injective.eq_iff, hd] using hw
  · intro hs x y hx hy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨z, hz, hw⟩ := hs x y ((hb x).mpr hx) ((hb y).mpr hy)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hz
    refine ⟨p.2.val i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    simpa only [← he, e.injective.eq_iff, hd] using hw

def reorder (σ : Equiv.Perm Axis) : Equiv.Perm Row where
  toFun x := orders x σ.symm
  invFun x := orders x σ
  left_inv x := orders_inv x σ.symm
  right_inv x := orders_inv x σ

/-- Every presentation for an orientation is subject to the same spare-letter
test. No coordinate is required to have an unused letter. -/
theorem survives_iff (h : Valid t)
    (h1 : n.1 ≤ m.1) (h2 : n.2.1 ≤ m.2.1) (h3 : n.2.2 ≤ m.2.2)
    (p : Presentation t.rows n) :
    Survives (n:=n) m (image p) ↔
      fit t (orders m p.1).1 (orders m p.1).2.1 (orders m p.1).2.2 = true := by
  let a := split t.rows n p.1 p.2
  obtain ⟨s1, e1, b1, r1⟩ := (covers h _).relabel a.1 h1
  obtain ⟨s2, e2, b2, r2⟩ := (covers h _).relabel a.2.1 h2
  obtain ⟨s3, e3, b3, r3⟩ := (covers h _).relabel a.2.2 h3
  have bounds (k : Axis) : get t.support k ≤ get (orders m p.1) k := by
    rw [get_orders]
    obtain ⟨j, rfl⟩ := p.1.surjective k
    rw [Equiv.symm_apply_apply]
    rcases axis_cases j with rfl | rfl | rfl
    · exact s1
    · exact s2
    · exact s3
  refine Iff.trans ?_ (h.equal_iff (bounds 0) (bounds 1) (bounds 2))
  let e := e1.prodCongr (e2.prodCongr e3)
  refine transfer p (orders m p.1) ((reorder p.1).trans e) ?_ ?_ ?_
  · intro i
    exact Prod.ext (r1 i) (Prod.ext (r2 i) (r3 i))
  · intro x
    rw [inside_orders]
    change Inside _ _ _ (orders x p.1.symm) ↔
      Inside _ _ _ (e1 (orders x p.1.symm).1, e2 (orders x p.1.symm).2.1,
        e3 (orders x p.1.symm).2.2)
    simp only [Inside, b1, b2, b3]
  · intro x y
    have hd (v w : Row) : D (e v) (e w) = D v w := by
      simp only [D, e, Equiv.prodCongr_apply, Prod.map, e1.injective.eq_iff, e2.injective.eq_iff,
        e3.injective.eq_iff]
    exact (hd _ _).trans (D_orders x y p.1.symm)

/-- Group by orientation, retaining precisely the assignments that survive. -/
def survivingEquiv (h : Valid t)
    (h1 : n.1 ≤ m.1) (h2 : n.2.1 ≤ m.2.1) (h3 : n.2.2 ≤ m.2.2) :
    {p : Presentation t.rows n // Survives (n:=n) m (image p)} ≃
      Σ σ : Equiv.Perm Axis, {_p : Presented t.rows n σ //
        fit t (orders m σ).1 (orders m σ).2.1 (orders m σ).2.2 = true} where
  toFun p := ⟨p.val.1, p.val.2, (survives_iff h h1 h2 h3 p.val).mp p.property⟩
  invFun q := ⟨⟨q.1, q.2.val⟩, (survives_iff h h1 h2 h3 ⟨q.1, q.2.val⟩).mpr q.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Total number of surviving presentations, before quotienting by the
stabilizer. The statement also applies to the original box when `m = n`. -/
theorem total_card (h : Valid t)
    (h1 : n.1 ≤ m.1) (h2 : n.2.1 ≤ m.2.1) (h3 : n.2.2 ≤ m.2.2) :
    Fintype.card {p : Presentation t.rows n // Survives (n:=n) m (image p)} =
      ∑ σ : Equiv.Perm Axis, countAt t (orders n σ) (orders m σ) := by
  rw [Fintype.card_congr (survivingEquiv h h1 h2 h3), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.card_subtype]
  by_cases he : fit t (orders m σ).1 (orders m σ).2.1 (orders m σ).2.2 = true
  · simp [countAt, he, presented_card h]
  · simp [countAt, he]

end
end Hamming.Embedding
