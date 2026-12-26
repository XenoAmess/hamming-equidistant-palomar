module
public import Hamming.Formula.Check

@[expose] public section
namespace Hamming.Formula

theorem axis_eq {x y : ℕ} (h : x ≤ y) (l : Changes.Letter) :
    axis x y l =
      if Changes.fits (!(decide (Changes.side l < y))) l then
        x.choose (Changes.side l)
      else 0 := by
  cases l with
  | inl r => simp [axis, Changes.fits, Changes.side]
  | inr r =>
    by_cases bigger : r.val < y
    · simp [axis, Changes.fits, Changes.side, bigger, Nat.ne_of_gt bigger]
    by_cases eq : x = r.val
    · simp [axis, Changes.fits, Changes.side, eq, show y = r.val by omega]
    · simp [axis, Changes.fits, Changes.side, eq,
        Nat.choose_eq_zero_of_lt (show x < r.val by omega)]

def product (u v : Row) (t : Changes.Term) : ℕ :=
  t.1 * axis u.1 v.1 t.2.1 * axis u.2.1 v.2.1 t.2.2.1 * axis u.2.2 v.2.2 t.2.2.2

theorem product_eq {u v : Row} (inc : u.1 ≤ v.1 ∧ u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2)
    (t : Changes.Term) : evalPart u v (fromTable t) = scale * product u v t := by
  simp only [product, axis_eq inc.1, axis_eq inc.2.1, axis_eq inc.2.2,
    evalPart, fromTable, weight, Changes.size, spare, Bool.and_eq_true]
  split_ifs <;> simp_all [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem sum_table {u v : Row} (inc : u.1 ≤ v.1 ∧ u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2)
    (T : List Changes.Term) :
    ((T.map fromTable).map (evalPart u v)).sum = scale * (T.map (product u v)).sum := by
  induction T with
  | nil => simp
  | cons t T ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      ih, product_eq inc, Nat.mul_add]

theorem surviving_same (u : Row) :
    surviving u u = Changes.count u.1 u.2.1 u.2.2 := by
  have ha (x : ℕ) (l : Changes.Letter) : axis x x l = Changes.basis x 0 l := by
    cases l <;> simp [axis, Changes.basis]
  simp only [surviving, ha, Changes.count, Changes.F, Changes.sumTerms, minSide]

end Hamming.Formula
