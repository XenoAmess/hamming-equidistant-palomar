module
public import Hamming.EqualityLinks

@[expose] public section
/-!
Every restricted growth word sorted within the blocks of the first column
occurs in the list of second columns. Taking a constant preliminary column
also gives the required list of first columns.
-/

namespace Hamming.Equality
open Mask

variable {A B : Word}

private theorem options_complete {p : Word} {m x y : ℕ}
    (len : A.length = B.length) (rg : RG (p ++ B))
    (bound : ∀ i ∈ p, i < m)
    (adj : ordered (x::A) (y::B) = true) :
    B ∈ options A m x y := by
  induction A generalizing B p m x y with
  | nil => cases B <;> simp_all [options]
  | cons a A ih =>
    cases B with
    | nil => simp at len
    | cons b B =>
      have limit : b < m + 1 := by
        by_contra h
        exact Nat.lt_irrefl m (bound _ (rg p b B rfl m (by omega)))
      rw [ordered, Bool.and_eq_true] at adj
      have nodrop : ¬(a = x ∧ b < y) := by
        rintro ⟨rfl,h⟩
        have := adj.1
        simp [Nat.not_le.mpr h] at this
      rw [options]
      refine List.mem_flatMap.mpr ⟨b,List.mem_range.mpr limit,?_⟩
      rw [ite_eq_right nodrop]
      refine List.mem_map_of_mem (ih (p := p ++ [b]) (Nat.succ.inj len)
        (by simpa using rg) ?_ adj.2)
      intro i hi
      rcases List.mem_append.mp hi with hp | hb
      · exact (bound i hp).trans_le (le_max_left _ _)
      · have := List.mem_singleton.mp hb
        omega

theorem choices_mem (len : A.length = B.length) (rg : RG B)
    (ord : ordered A B = true) : B ∈ choices A := by
  apply options_complete (p := []) len rg (by simp)
  cases A <;> cases B <;> simp [ordered, ord]

theorem first_mem {k cap : ℕ} (sh : Shape A) (len : A.length = k)
    (ba : ∀ i ∈ A, i < cap) : A ∈ firstCol k cap := by
  obtain ⟨rg,sorted,count⟩ := sh
  refine List.mem_filter.mpr ⟨choices_mem (by simp [len]) rg (ord ?_), ?_⟩
  · rw [← len]
    have z : (List.replicate A.length 0).zip A = A.map (fun a => (0,a)) := by
      rw [← List.map_const' (l := A) (b := (0 : ℕ))]
      simpa only [List.map_id, id_eq] using List.zip_map' (f := fun _ : ℕ => 0) (g := id) (l := A)
    rw [z, List.pairwise_map]
    simpa using sorted
  · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff]
    exact ⟨ba, fun i _ => count i _ (by omega)⟩

end Hamming.Equality
