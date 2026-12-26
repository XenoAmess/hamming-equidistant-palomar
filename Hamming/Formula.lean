module
public import Hamming.Formula.Perms
public import Hamming.Formula.Regroup
public import Hamming.Formula.Source
public import Hamming.Formula.Target
public import Hamming.Formula.K7
public import Hamming.Formula.K8
public import Hamming.Formula.K9

@[expose] public section
namespace Hamming.Formula

theorem denominators : ∀ t ∈ Realize.table, t.group ∣ scale := by decide +kernel

theorem dimension {m : ℕ} (h : 3 ≤ m) (b : m ≤ 6) :
    agrees (value m m m) = true ∧ value m m m - 4 ≤ m ∧
    Changes.table (value m m m - 4) = Changes.table m := by
  obtain rfl|rfl|rfl|rfl : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
  · exact ⟨agrees7, by decide, rfl⟩
  · exact ⟨agrees8, by decide, rfl⟩
  · exact ⟨agrees9, by decide, rfl⟩
  · exact ⟨agrees9, by decide, rfl⟩

/-- Equation (3), with denominators cleared, counts old injections
whose assignments still work in the new box. -/
theorem scaled_eq {u v : Row} (h : 3 ≤ minSide u) (b : minSide u ≤ 6)
    (inc : u.1 ≤ v.1 ∧ u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2) :
    (Realize.table.map fun t =>
      if t.rows.length = value (minSide u) (minSide u) (minSide u)
      then (scale / t.group) * presentations t u v else 0).sum =
        scale * surviving u v := by
  obtain ⟨agree,low,same⟩ := dimension h b
  have up : minSide u ≤ minSide v := by unfold minSide; omega
  rw [← sum_assignments, ← source, same_coeff u v _ agree (low.trans up),
    target, same, sum_table inc]
  rfl

/-- When the presentation count per template is divisible by the stabilizer
order, the integral quotient sum is exactly the survival formula. -/
theorem weighted_eq {u v : Row} (h : 3 ≤ minSide u) (b : minSide u ≤ 6)
    (inc : u.1 ≤ v.1 ∧ u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2)
    (dv : ∀ t ∈ Realize.table, t.rows.length = value (minSide u) (minSide u) (minSide u) →
      t.group ∣ presentations t u v) : weighted u v = surviving u v := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < scale by decide)
  rw [weighted, ← clear_denominators _ _ u v denominators dv, scaled_eq h b inc]

end Hamming.Formula
