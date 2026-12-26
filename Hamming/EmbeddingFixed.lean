module
public import Hamming.Embedding

@[expose] public section
/-! Count presentations on fixed supports by imposing surjectivity in
each of the three columns of the original box. -/

namespace Hamming.Embedding
open Hamming.Automorph Hamming.Orbit Hamming.Realize Hamming.Formula
open scoped Classical
noncomputable section

def FullSupport (s : Row) (S : Finset (Pt s)) : Prop :=
  (∀ i : Fin s.1, ∃ x ∈ S, x.1 = i) ∧ (∀ j : Fin s.2.1, ∃ x ∈ S, x.2.1 = j) ∧
    ∀ k : Fin s.2.2, ∃ x ∈ S, x.2.2 = k

theorem Covers.onto_iff {ι : Type} {n m : ℕ} {f : ι → ℕ} (h : Covers f m)
    (g : Assignment n f) : Function.Surjective g.val ↔ n = m := by
  obtain ⟨a, rfl⟩ := (h.bijective n).surjective g
  constructor
  · intro hg
    have ha : Function.Surjective a := by
      intro j
      obtain ⟨i, hi⟩ := hg j
      exact ⟨h.letter i, hi⟩
    simpa using ((Fintype.bijective_iff_injective_and_card a).mp ⟨a.injective, ha⟩).2.symm
  · rintro rfl
    apply (Finite.surjective_of_injective a.injective).comp (f:=h.letter)
    intro i
    obtain ⟨j, hj⟩ := h.full i
    exact ⟨j, Fin.ext hj⟩

variable {t : Entry} {s v : Row}

theorem full_iff (h : Valid t) (p : Presentation t.rows s) :
    FullSupport s (image p) ↔ orders s p.1 = t.support := by
  let a := split t.rows s p.1 p.2
  have byCol : FullSupport s (image p) ↔
      Function.Surjective a.1.val ∧ Function.Surjective a.2.1.val ∧
        Function.Surjective a.2.2.val := by
    simp only [FullSupport, image, Finset.exists_mem_image, Finset.mem_univ, true_and]
    rfl
  rw [byCol, (covers h _).onto_iff, (covers h _).onto_iff, (covers h _).onto_iff]
  have flip : orders s p.1 = t.support ↔ s = orders t.support p.1.symm := by
    constructor
    · intro he
      rw [← he, orders_inv]
    · intro he
      exact (congrArg (fun r => orders r p.1) he).trans (orders_inv t.support p.1.symm)
  rw [flip, Prod.ext_iff, Prod.ext_iff (x:=s.2)]
  rfl

private def fixedEquiv (h : Valid t)
    (h1 : s.1 ≤ v.1) (h2 : s.2.1 ≤ v.2.1) (h3 : s.2.2 ≤ v.2.2) :
    {p : Presentation t.rows s // Survives (n:=s) v (image p) ∧ FullSupport s (image p)} ≃
      Σ σ : Equiv.Perm Axis, {_p : Presented t.rows s σ //
        fit t (orders v σ).1 (orders v σ).2.1 (orders v σ).2.2 = true ∧
          orders s σ = t.support} where
  toFun p := ⟨p.val.1, p.val.2, (survives_iff h h1 h2 h3 p.val).mp p.property.1,
    (full_iff h p.val).mp p.property.2⟩
  invFun q := ⟨⟨q.1, q.2.val⟩, (survives_iff h h1 h2 h3 ⟨q.1, q.2.val⟩).mpr q.2.property.1,
    (full_iff h ⟨q.1, q.2.val⟩).mpr q.2.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fixed_card (h : Valid t)
    (h1 : s.1 ≤ v.1) (h2 : s.2.1 ≤ v.2.1) (h3 : s.2.2 ≤ v.2.2) :
    Fintype.card {p : Presentation t.rows s //
      Survives (n:=s) v (image p) ∧ FullSupport s (image p)} =
    ∑ σ : Equiv.Perm Axis, if orders s σ = t.support then
      countAt t (orders s σ) (orders v σ) else 0 := by
  rw [Fintype.card_congr (fixedEquiv h h1 h2 h3), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.card_subtype]
  by_cases he : orders s σ = t.support
  · by_cases hf : fit t (orders v σ).1 (orders v σ).2.1 (orders v σ).2.2 = true
    · simp [he, hf, countAt, presented_card h]
    · simp [he, hf, countAt]
  · simp [he]

end
end Hamming.Embedding
