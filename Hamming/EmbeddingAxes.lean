module
public import Hamming.EmbeddingLetters
public import Hamming.OrbitDef
public import Hamming.Realize.Lemmas
public import Hamming.FormulaDef

@[expose] public section
/-! Separation of a presentation into its three column assignments. -/

namespace Hamming.Embedding
open Hamming.Automorph Hamming.Orbit Hamming.Realize Hamming.Formula
open scoped Classical
noncomputable section

variable {t : Entry}

theorem axis_cases (k : Axis) : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide

theorem axis_perm (σ : Equiv.Perm Axis) :
    List.Perm [σ 0, σ 1, σ 2] [(0 : Axis), 1, 2] := by
  have h : [(0 : Axis), 1, 2].Nodup := by decide
  apply (List.perm_ext_iff_of_nodup (h.map σ.injective) h).mpr
  intro k
  obtain ⟨i, rfl⟩ := σ.surjective k
  have hk := axis_cases (σ i)
  have hi := axis_cases i
  simpa only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, σ.injective.eq_iff]
    using iff_of_true hi hk

theorem get_orders (n : Row) (σ : Equiv.Perm Axis) (k : Axis) :
    get (orders n σ) k = get n (σ.symm k) := by
  rcases axis_cases k with rfl | rfl | rfl <;> rfl

theorem orders_inv (n : Row) (σ : Equiv.Perm Axis) : orders (orders n σ) σ.symm = n := by
  change (get (orders n σ) (σ 0), get (orders n σ) (σ 1), get (orders n σ) (σ 2)) = n
  simp only [get_orders, Equiv.symm_apply_apply]
  rfl

theorem D_orders (x y : Row) (σ : Equiv.Perm Axis) :
    D (orders x σ) (orders y σ) = D x y := by
  have h := ((axis_perm σ.symm).map (fun k => if get x k = get y k then 0 else 1)).sum_eq
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    ← Nat.add_assoc] at h
  exact h

theorem inside_axes (x n : Row) :
    Inside n.1 n.2.1 n.2.2 x ↔ ∀ k, get x k < get n k := by
  constructor
  · rintro ⟨h1, h2, h3⟩ k
    rcases axis_cases k with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  · exact fun h => ⟨h 0, h 1, h 2⟩

theorem inside_orders (x n : Row) (σ : Equiv.Perm Axis) :
    Inside (orders n σ).1 (orders n σ).2.1 (orders n σ).2.2 x ↔
      Inside n.1 n.2.1 n.2.2 (orders x σ.symm) := by
  rw [inside_axes, inside_axes]
  simp only [get_orders, Equiv.symm_symm]
  constructor
  · intro h k
    simpa using h (σ k)
  · intro h k
    simpa using h (σ.symm k)

def column (L : List Row) (k : Axis) (i : Fin L.length) := get (L.get i) k

theorem covers (h : Valid t) (k : Axis) :
    Covers (column t.rows k) (get t.support k) := by
  constructor
  · intro i
    exact (inside_axes _ _).mp (h.rows.2 _ (List.get_mem t.rows i)) k
  · intro a
    have full : ∀ j ∈ List.range (get t.support k), ∃ r ∈ t.rows, get r k = j := by
      rcases axis_cases k with rfl | rfl | rfl
      · exact h.full.1
      · exact h.full.2.1
      · exact h.full.2.2
    obtain ⟨r, hr, he⟩ := full a.val (List.mem_range.mpr a.isLt)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨i, he⟩

def split (L : List Row) (n : Row) (σ : Equiv.Perm Axis) :
    Presented L n σ ≃
      Assignment n.1 (column L (σ 0)) × Assignment n.2.1 (column L (σ 1)) ×
        Assignment n.2.2 (column L (σ 2)) where
  toFun p :=
    (⟨fun i => (p.val i).1, fun i j => Fin.val_inj.symm.trans (p.property i j 0)⟩,
     ⟨fun i => (p.val i).2.1, fun i j => Fin.val_inj.symm.trans (p.property i j 1)⟩,
     ⟨fun i => (p.val i).2.2, fun i j => Fin.val_inj.symm.trans (p.property i j 2)⟩)
  invFun a := ⟨fun i => (a.1.val i, a.2.1.val i, a.2.2.val i), by
    intro i j k
    rcases axis_cases k with rfl | rfl | rfl
    · exact Fin.val_inj.trans (a.1.property i j)
    · exact Fin.val_inj.trans (a.2.1.property i j)
    · exact Fin.val_inj.trans (a.2.2.property i j)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each coordinate has as many assignments as injections of its occupied
letters. A factor is zero automatically if the corresponding side is too small. -/
theorem presented_card (h : Valid t) (n : Row) (σ : Equiv.Perm Axis) :
    Fintype.card (Presented t.rows n σ) =
      (orders n σ).1.descFactorial t.support.1 * (orders n σ).2.1.descFactorial t.support.2.1 *
        (orders n σ).2.2.descFactorial t.support.2.2 := by
  rw [Fintype.card_congr (split t.rows n σ), Fintype.card_prod, Fintype.card_prod,
    (covers h _).card, (covers h _).card, (covers h _).card, ← Nat.mul_assoc]
  have e := ((axis_perm σ.symm).map
    (fun k => (get n k).descFactorial (get t.support (σ k)))).prod_eq
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one,
    ← Nat.mul_assoc, Equiv.apply_symm_apply] at e
  exact e.symm

end
end Hamming.Embedding
