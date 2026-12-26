module
public import Hamming.Injective
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace Hamming.Density

def Fits {a k : ℕ} (f : Fin k → Fin a) : Prop :=
  ∀ α β : Fin a, α ≠ β →
    (Finset.univ.filter fun t => α = f t).card + (Finset.univ.filter fun t => β = f t).card ≤
      k - 6 + 1

open scoped Classical in
noncomputable def words (a k : ℕ) := Fintype.card {f : Fin k → Fin a // Fits f}

end Hamming.Density
