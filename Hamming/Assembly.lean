module
public import Hamming.AssemblyStep
public import Hamming.Bridge

@[expose] public section
namespace Hamming.Assembly
open Formula Orbit
open scoped Classical
noncomputable section

variable {u v : Row} {a b c x y n : ℕ}

theorem complete : Complete := @Bridge.complete

/-- Equation (3), with injections into the old box and validity in the new one. -/
theorem orbit_formula (ha : 3 ≤ minSide u) (hb : minSide u ≤ 6)
    (h : Extends u v) : R h = weighted u v := weighted_of_complete complete ha hb h

/-- The survival rule allows simultaneous increases and changes of dimension. -/
theorem survival_count (ha : 3 ≤ minSide u) (hb : minSide u ≤ 6)
    (h : Extends u v) : R h = surviving u v := survival_of_complete complete ha hb h

/-- Summing the integral orbit weights yields the binomial table directly. -/
theorem table_identity (ha : 3 ≤ minSide u) (hb : minSide u ≤ 6)
    (h : Extends u v) : weighted u v = surviving u v :=
  (orbit_formula ha hb h).symm.trans (survival_count ha hb h)

/-- Theorem 6 for actual minimum sets, in arbitrary coordinate order. -/
theorem middle_count (ha : 3 ≤ min (min a b) c) (hb : min (min a b) c ≤ 6) :
    N a b c = Changes.count a b c := middle_of_complete complete ha hb

theorem nonbinary_count (ha : 3 ≤ min (min a b) c) :
    N a b c = Changes.count a b c := nonbinary_of_complete complete ha

theorem nonbinary_survival (ha : 3 ≤ minSide u) (h : Extends u v) :
    R h = surviving u v := survival_all_of_complete complete ha h

theorem total_eq (hx : 2 ≤ x) (hxy : x ≤ y) (hn : 2 ≤ n) :
    N x y n = Changes.total x y n := total_of_complete complete hx hxy hn

/-- Theorem 1 in terms of the cardinalities of the two families of minimum sets. -/
theorem all_signs (hx : 2 ≤ x) (hxy : x ≤ y) (hn : 2 ≤ n) :
    if x = 2 ∧ y = 2 ∧ n = 2 then N x y n = N x y (n+1)
    else if Changes.decline x y n then N x y (n+1) < N x y n
    else N x y n < N x y (n+1) := by
  rw [total_eq hx hxy hn,total_eq hx hxy (Nat.le_succ_of_le hn)]
  exact Changes.all_signs hx hxy hn

theorem sign_iff (hx : 2 ≤ x) (hxy : x ≤ y) (hn : 2 ≤ n) :
    (N x y (n+1) < N x y n ↔ Changes.decline x y n) ∧
    (N x y (n+1) = N x y n ↔ x = 2 ∧ y = 2 ∧ n = 2) ∧
    (N x y n < N x y (n+1) ↔ ¬ Changes.decline x y n ∧ ¬ (x = 2 ∧ y = 2 ∧ n = 2)) := by
  have hs := all_signs hx hxy hn
  unfold Changes.decline at *
  split_ifs at hs <;> omega

end
end Hamming.Assembly
