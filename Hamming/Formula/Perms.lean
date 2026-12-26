module
public import Hamming.FormulaDef
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Hamming.Formula

open Automorph

/-- The order on the three factors is read from target to source. -/
theorem sum_perm (f : Order → ℕ) :
    (indices.map f).sum =
      ∑ σ : Equiv.Perm (Fin 3), f (σ.symm 0, σ.symm 1, σ.symm 2) := by
  rw [← List.sum_toFinset f (show indices.Nodup by decide)]
  symm
  apply Finset.sum_bij (fun σ _ => (σ.symm 0, σ.symm 1, σ.symm 2))
  · intro σ _
    have h : ∀ i j k : Axis, i ≠ j → i ≠ k → j ≠ k → (i,j,k) ∈ indices := by decide
    rw [List.mem_toFinset]
    apply h <;> exact σ.symm.injective.ne (by decide)
  · intro σ _ τ _ e
    simp only [Prod.mk.injEq] at e
    apply Equiv.symm_bijective.1
    apply Equiv.ext
    intro i
    obtain rfl|rfl|rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact e.1
    · exact e.2.1
    · exact e.2.2
  · intro b hb
    let atPos (a : Order) (i : Axis) : Axis :=
      if i = 0 then a.1 else if i = 1 then a.2.1 else a.2.2
    have h : ∀ a ∈ indices, ∀ i j : Axis, atPos a i = atPos a j → i = j := by
      unfold atPos
      decide
    have hi : Function.Injective (atPos b) := fun _ _ => h b (List.mem_toFinset.mp hb) _ _
    exact ⟨(Equiv.ofBijective _ hi.bijective_of_finite).symm, Finset.mem_univ _, rfl⟩
  · intros; rfl

theorem presentations_perm (t : Realize.Entry) (u v : Row) :
    presentations t u v = ∑ σ : Equiv.Perm (Fin 3),
      countAt t (orders u σ) (orders v σ) := by
  exact sum_perm (fun o => countAt t (turn o u) (turn o v))

end Hamming.Formula
