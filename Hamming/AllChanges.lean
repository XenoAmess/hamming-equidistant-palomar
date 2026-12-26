module
public import Hamming.Transitions
public import Hamming.BoardBound

@[expose] public section
namespace Hamming.Changes

/- At a binary boundary use the actual counts of transversals.
   Away from it use the explicit formula in the paper. -/
noncomputable def total (x y n : ℕ) : ℕ :=
  if x = 2 then Binary.number y n
  else if n = 2 then Binary.number x y
  else count x y n

private theorem choose_bound {n r : ℕ} (h : r ≤ n) (hr : r ≤ 5) :
    (n+1).choose r ≤ n.choose r * 6 := by
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < n+1-r)
  rw [← Nat.choose_mul_succ_eq, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem grow {a b c r y : ℕ} (hb : 3 ≤ b) (hr : r ≤ 5) (hc : r ≤ c)
    (hy : c ≤ y) (base : a * c.choose r < 2^(b*c)) :
    a * y.choose r < 2^(b*y) := by
  induction y, hy using Nat.le_induction with
  | base => exact base
  | succ y hy ih =>
    rw [Nat.mul_succ,pow_add]
    have h : 6 ≤ 2^b := Nat.le_trans (by decide : 6 ≤ 2^3) (Nat.pow_le_pow_right (by decide) hb)
    calc
      _ ≤ a*(y.choose r*6) := Nat.mul_le_mul_left _ (choose_bound (by omega) hr)
      _ = a*y.choose r*6 := by rw [Nat.mul_assoc]
      _ < 2^(b*y)*6 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ _ := Nat.mul_le_mul_left _ h

private theorem grid {a c r x y : ℕ} (hc : 3 ≤ c) (hr : r ≤ 5) (hs : r ≤ c)
    (hx : c ≤ x) (hy : c ≤ y) (base : a*c.choose r*c.choose r < 2^(c*c)) :
    a*x.choose r*y.choose r < 2^(x*y) := by
  apply grow (by omega) hr hs hy
  rw [Nat.mul_right_comm, Nat.mul_comm x c]
  exact grow hc hr hs hx base

set_option maxRecDepth 10000 in
private theorem three_large {y : ℕ} (hy : 7 ≤ y) :
    count 3 y 3 = 27702 * y.choose 3 := by
  simp [count,F,table,table7,sumTerms,basis,show 3 ≤ y by omega,
    show y ≠ 3 by omega, show y ≠ 4 by omega, Nat.choose_eq_zero_of_lt (by decide : 3 < 5)]
  omega

set_option maxRecDepth 10000 in
private theorem both_large {x y : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y) :
    count x y 3 = 729*x.choose 3*y.choose 3 + 48600*x.choose 5*y.choose 5 := by
  simp [count,F,table,table7,sumTerms,basis,show x ≠ 3 by omega,show y ≠ 3 by omega,
    Nat.choose_eq_zero_of_lt (by decide : 3 < 5)]

private theorem crosses {x y : ℕ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    if 4 ≤ x ∨ (x = 3 ∧ 7 ≤ y) then count x y 3 < Binary.number x y
    else Binary.number x y < count x y 3 := by
  split
  · next h =>
    have hlow := (Binary.number_bounds hx (show 3 ≤ y by omega)).2 (by omega)
    suffices hd : 2*count x y 3 < 2^(x*y) by omega
    by_cases h3 : x = 3
    · subst x
      have hy : 7 ≤ y := by omega
      rw [three_large hy, ←Nat.mul_assoc]
      exact grow (by decide) (by decide) (by decide) hy (by decide)
    · have hx4 : 4 ≤ x := by omega
      have hy4 : 4 ≤ y := by omega
      have hv : 4*729*x.choose 3*y.choose 3 < 2^(x*y) :=
        grid (by decide) (by decide) (by decide) hx4 hy4 (by decide)
      have hw : 4*48600*x.choose 5*y.choose 5 < 2^(x*y) := by
        by_cases hx5 : x < 5
        · rw [Nat.choose_eq_zero_of_lt hx5,Nat.mul_zero,Nat.zero_mul]
          exact Nat.pow_pos (by decide)
        exact grid (c:=5) (by decide) (by decide) (by decide) (by omega) (by omega) (by decide)
      rw [both_large hx4 hy4]
      rw [Nat.mul_assoc 4 729, Nat.mul_assoc 4] at hv
      rw [Nat.mul_assoc 4 48600, Nat.mul_assoc 4] at hw
      omega
  · next h =>
    apply lt_of_le_of_lt (Binary.upper_number x y)
    have h3 : x = 3 := by omega
    subst x
    rcases (show y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 by omega) with rfl|rfl|rfl|rfl <;>
      decide +kernel

def decline (x y n : ℕ) : Prop :=
  (n = 2 ∧ (4 ≤ x ∨ (x = 3 ∧ 7 ≤ y))) ∨ (n = 3 ∧ x = 3) ∨ (n = 6 ∧ 7 ≤ x)

open scoped Classical in
/-- All one-letter comparisons, with no bound on the orders.
    The nonbinary input is the explicit count formula. -/
theorem all_signs {x y n : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) (hn : 2 ≤ n) :
    if x = 2 ∧ y = 2 ∧ n = 2 then total x y n = total x y (n+1)
    else if decline x y n then total x y (n+1) < total x y n
    else total x y n < total x y (n+1) := by
  by_cases h2 : x = 2
  · subst x
    by_cases hy : y = 2
    · subst y
      have h := Binary.two_growth hn
      simp [total,decline]
      split_ifs at * <;> assumption
    · have h := Binary.board_growth (show 3 ≤ y by omega) hn
      simpa [total,decline,hy] using h
  · have h3 : 3 ≤ x := by omega
    by_cases he : n = 2
    · subst n
      have h := crosses h3 hxy
      simpa [total,decline,h2] using h
    · have h := sign h3 (show 3 ≤ y by omega) (show 3 ≤ n by omega)
      simpa [total,decline,h2,he,min_eq_left hxy,show n+1 ≠ 2 by omega] using h

end Hamming.Changes
