module
public import Hamming.DensityBounds

@[expose] public section
namespace Hamming.Density
open Hamming.Changes

/-- Size of the minimum set once b,c ≥ a ≥ 3. -/
def rows (a : ℕ) := value a a a

/-- Limiting numerator with denominator a^k. For a = 5,6 the factors
are the multinomial counts for four pairs, and for three pairs. -/
def leading (a : ℕ) :=
  if a ≤ 4 then 0
  else if a = 5 then 5 * (Nat.factorial 9 / 2^4)
  else if a = 6 then 30 * (Nat.factorial 9 / 2^4) + 20 * (Nat.factorial 9 / 2^3)
  else a.descFactorial 7

private def degree : Letter → ℕ
  | .inl r => r.val
  | .inr _ => 0

private def valid (k : ℕ) (t : Term) : Bool :=
  degree t.2.2.1 ≤ k && degree t.2.2.2 ≤ k

private def top (k : ℕ) (t : Term) : Bool :=
  degree t.2.2.1 == k && degree t.2.2.2 == k

private def weight (a : ℕ) (t : Term) := t.1 * basis a 0 t.2.1

private def coefficient (a k : ℕ) (T : List Term) : ℕ :=
  (T.map fun t => if top k t then weight a t else 0).sum

private def mass (a : ℕ) (T : List Term) : ℕ := (T.map (weight a)).sum

private theorem factor_bound (x : ℕ) (r : Letter) : basis x 0 r ≤ x ^ degree r := by
  cases r with
  | inl i =>
    simp only [degree, basis, Nat.zero_le, ite_true, Nat.sub_zero]
    have h := Nat.descFactorial_le_pow x i.val
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans h
  | inr i => simp only [degree, basis, Nat.pow_zero]; split <;> omega

private theorem factor_top {k : ℕ} (hk : 0 < k) {r : Letter} (h : degree r = k)
    (x : ℕ) : k.factorial * basis x 0 r = x.descFactorial k := by
  cases r with
  | inl i => simp [basis, ← h, degree, Nat.descFactorial_eq_factorial_mul_choose]
  | inr i => simp [degree] at h; omega

private theorem low {x m k : ℕ} (mx : m ≤ x) (hx : 0 < x)
    {r : Letter} (hr : degree r < k) : m * basis x 0 r ≤ x^k := by
  calc
    _ ≤ x * x ^ degree r := Nat.mul_le_mul mx (factor_bound x r)
    _ = x ^ (degree r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right hx hr

private def cost (k : ℕ) := k.factorial^2 + 2*k*k

private theorem pair {b c m k : ℕ} (hb : 0 < b) (hc : 0 < c) (hk : 0 < k)
    (mb : m ≤ b) (mc : m ≤ c) (t : Term) (h : valid k t) :
    Near (m * (k.factorial^2 * (basis b 0 t.2.2.1 * basis c 0 t.2.2.2)))
      (if top k t then m*(b*c)^k else 0) (cost k * (b*c)^k) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  by_cases ht : top k t = true
  · rw [ite_eq_left ht, Nat.pow_two, Nat.mul_mul_mul_comm]
    simp only [top, Bool.and_eq_true, beq_iff_eq] at ht
    rw [factor_top hk ht.1, factor_top hk ht.2]
    exact (falling_pair mb mc k).enlarge (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  rw [ite_eq_right ht]
  simp only [top, Bool.and_eq_true, beq_iff_eq] at ht
  refine ⟨?_, Nat.zero_le _⟩
  rw [Nat.zero_add, Nat.mul_left_comm, Nat.mul_pow]
  apply Nat.mul_le_mul (Nat.le_add_right _ _)
  by_cases e : degree t.2.2.1 = k
  · rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul ((factor_bound _ _).trans (Nat.pow_le_pow_right hb h.1))
      (low mc hc (by omega))
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (low mb hb (by omega))
      ((factor_bound _ _).trans (Nat.pow_le_pow_right hc h.2))

private theorem sum_bound {a b c m k : ℕ} (hb : 0 < b) (hc : 0 < c) (hk : 0 < k)
    (mb : m ≤ b) (mc : m ≤ c) (T : List Term) (h : T.all (valid k)) :
    Near (m * (k.factorial^2 * sumTerms T a b c 0 0 0))
      (m * (coefficient a k T * (b*c)^k)) (mass a T * cost k * (b*c)^k) := by
  induction T with
  | nil => simp [Near,sumTerms,coefficient,mass]
  | cons t T ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have q := ((pair hb hc hk mb mc t h.1).mul (weight a t)).add (ih h.2)
    simp only [sumTerms, coefficient, mass, List.map_cons, List.sum_cons, weight] at q ⊢
    split <;> rename_i eq <;> simp [eq] at q <;>
      convert q using 1 <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem table_lead (a : ℕ) (ha : 3 ≤ a) :
    (table a).all (valid (rows a)) = true ∧
    coefficient a (rows a) (table a) = (rows a).factorial * leading a := by
  by_cases big : 7 ≤ a
  · rw [show rows a = 7 by unfold rows value; split_ifs <;> omega,
        show table a = diagonal by unfold table; split_ifs <;> first | rfl | omega,
        show leading a = a.descFactorial 7 by unfold leading; split_ifs <;> first | rfl | omega]
    refine ⟨by decide +kernel, ?_⟩
    change 25401600 * a.choose 7 + 0 = _
    rw [Nat.descFactorial_eq_factorial_mul_choose, ← Nat.mul_assoc, Nat.add_zero]
    rfl
  rcases (show a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 by omega) with rfl|rfl|rfl|rfl <;>
    decide +kernel

/-- Joint limit for the explicit formula; b and c grow independently. -/
theorem formula_limit (a : ℕ) (ha : 3 ≤ a) :
    Limit (Changes.count a) a (rows a) (leading a) (a^rows a) := by
  have hk : 0 < rows a := by unfold rows value; split_ifs <;> omega
  apply from_numerator (C := mass a (table a) * cost (rows a)) (by omega : 0 < a) (by omega : 0 < a)
  intro b c m hb hc mb mc
  obtain ⟨hv,he⟩ := table_lead a ha
  have h := sum_bound (a := a) (by omega : 0 < b) (by omega : 0 < c) hk mb mc _ hv
  unfold Changes.count F
  rw [min_eq_left hb, min_eq_left hc]
  rw [he, Nat.pow_two, Nat.mul_assoc (rows a).factorial, Nat.mul_assoc (rows a).factorial,
      Nat.mul_left_comm m (rows a).factorial, Nat.mul_left_comm m (rows a).factorial (leading a * (b*c)^rows a)] at h
  have hf := Nat.factorial_pos (rows a)
  have he' := h.enlarge (Nat.le_mul_of_pos_left _ hf)
  unfold Near at he' ⊢
  rw [← Nat.mul_add, ← Nat.mul_add] at he'
  exact ⟨Nat.le_of_mul_le_mul_left he'.1 hf, Nat.le_of_mul_le_mul_left he'.2 hf⟩

end Hamming.Density
