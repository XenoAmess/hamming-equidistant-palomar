module
public import Hamming.Exhaust

@[expose] public section
namespace Hamming.Mask

def RowsOK (k : ℕ) (l : List (List ℕ)) := ∀ A ∈ l, Closed k A

theorem add {k : ℕ} {l : List (List ℕ)} {A : List ℕ}
    (h : Closed k A) (rest : RowsOK k l) : RowsOK k (A :: l) :=
  List.forall_mem_cons.mpr ⟨h,rest⟩

theorem empty (k : ℕ) : RowsOK k [] := by simp [RowsOK]

theorem discharge {k : ℕ} {l : List (List ℕ)} (h : RowsOK k l)
    (e : (first k == l) = true) : All k := by
  unfold All
  rw [beq_iff_eq.mp e]
  exact h

end Hamming.Mask
