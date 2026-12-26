module
public import Hamming.Differences
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Hamming.Density

/-- Two-sided additive error in the natural numbers. -/
def Near (u v e : ℕ) : Prop := u ≤ v + e ∧ v ≤ u + e

namespace Near

variable {u v w z e f : ℕ}

theorem symm (h : Near u v e) : Near v u e := ⟨h.2, h.1⟩

theorem enlarge (h : Near u v e) (l : e ≤ f) : Near u v f := by
  unfold Near at *
  omega

theorem trans (h : Near u v e) (g : Near v w f) : Near u w (e+f) := by
  unfold Near at *
  omega

theorem add (h : Near u v e) (g : Near w z f) : Near (u+w) (v+z) (e+f) := by
  unfold Near at *
  omega

theorem mul (h : Near u v e) (n : ℕ) : Near (n*u) (n*v) (n*e) := by
  unfold Near
  rw [← Nat.mul_add, ← Nat.mul_add]
  exact ⟨Nat.mul_le_mul_left n h.1, Nat.mul_le_mul_left n h.2⟩

end Near

/-- The factor m can be any common lower bound for the growing orders. -/
theorem falling {m n : ℕ} (hm : m ≤ n) (k : ℕ) :
    Near (m * n.descFactorial k) (m * n^k) (k*k * n^k) := by
  induction k with
  | zero => simp [Near]
  | succ k ih =>
    have e : Near (m * ((n-k)*n.descFactorial k)) (n * (m*n.descFactorial k))
        (k*n^(k+1)) := by
      constructor
      · calc
          _ ≤ m * (n*n.descFactorial k) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le n k))
          _ = n * (m*n.descFactorial k) := by ac_rfl
          _ ≤ _ := Nat.le_add_right _ _
      · calc
          _ = m * (n*n.descFactorial k) := by ac_rfl
          _ ≤ m * ((n-k+k)*n.descFactorial k) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
          _ = m * ((n-k)*n.descFactorial k) + k*(m*n.descFactorial k) := by ring
          _ ≤ _ := by
            rw [Nat.pow_succ, Nat.mul_comm (n^k)]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm
              (Nat.descFactorial_le_pow n k))) _
    rw [Nat.descFactorial_succ]
    have h := e.trans (ih.mul n)
    rw [show n*(m*n^k) = m*n^(k+1) by ring, show n*(k*k*n^k) = k*k*n^(k+1) by ring] at h
    apply h.enlarge
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by rw [Nat.succ_mul, Nat.mul_succ]; omega)

/-- Absolute error < 1/r about p/q, with both denominators nonzero.
The quantification over b,c is joint and places no upper bound on either. -/
def Limit (N : ℕ → ℕ → ℕ) (a k p q : ℕ) : Prop :=
  0 < q ∧ ∀ r : ℕ, 0 < r → ∃ M, ∀ b c : ℕ, M ≤ b → M ≤ c →
    let D := (a*b*c).choose k
    0 < D ∧ r * (N b c * q) < r * (p * D) + q * D ∧
      r * (p * D) < r * (N b c * q) + q * D

/-- A common power approximation with an error one degree lower suffices
for a ratio limit. The multiplier s cancels (it will be a factorial). -/
theorem quotient {N : ℕ → ℕ → ℕ} {a k p q s C E L : ℕ}
    (hq : 0 < q)
    (approxN : ∀ b c m, L ≤ b → L ≤ c → m ≤ b → m ≤ c →
      Near (m*(s*N b c)) (m*(p*(b*c)^k)) (C*(b*c)^k))
    (approxD : ∀ b c m, L ≤ b → L ≤ c → m ≤ b → m ≤ c →
      Near (m*(s*(a*b*c).choose k)) (m*(q*(b*c)^k)) (E*(b*c)^k)) :
    Limit N a k p q := by
  refine ⟨hq, ?_⟩
  intro r _
  let m := E + r*(q*C+p*E) + 1
  refine ⟨L+m, ?_⟩
  intro b c hb hc
  let Z := (b*c)^k
  let D := (a*b*c).choose k
  have hm : 0 < m := Nat.succ_pos _
  have hz : 0 < Z := Nat.pow_pos (Nat.mul_pos (by omega) (by omega))
  have u := approxN b c m (by omega) (by omega) (by omega) (by omega)
  have v := approxD b c m (by omega) (by omega) (by omega) (by omega)
  change Near (m*(s*N b c)) (m*(p*Z)) (C*Z) at u
  change Near (m*(s*D)) (m*(q*Z)) (E*Z) at v
  have small : r*((q*C+p*E)*Z) < m*(s*D) := by
    have e := v.2
    have t : m*Z ≤ m*(q*Z) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hq)
    rw [show m*Z = E*Z + r*((q*C+p*E)*Z) + Z from by unfold m; ring] at t
    omega
  have hd : 0 < D := by
    by_contra hn
    simp [show D = 0 by omega] at small
  refine ⟨hd, ?_⟩
  have v' := v.symm.mul p
  rw [show p*(m*(q*Z)) = q*(m*(p*Z)) by ac_rfl] at v'
  have w := ((u.mul q).trans v').mul r
  rw [show r*(q*(m*(s*N b c))) = m*s*(r*(N b c*q)) by ac_rfl,
      show r*(p*(m*(s*D))) = m*s*(r*(p*D)) by ac_rfl,
      show q*(C*Z)+p*(E*Z) = (q*C+p*E)*Z by ring] at w
  have small' : r*((q*C+p*E)*Z) < m*s*(q*D) := by
    rw [show m*s*(q*D) = q*(m*(s*D)) by ac_rfl]
    exact lt_of_lt_of_le small (Nat.le_mul_of_pos_left _ hq)
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := m*s)
    rw [Nat.mul_add]
    exact lt_of_le_of_lt w.1 (Nat.add_lt_add_left small' _)
  · apply Nat.lt_of_mul_lt_mul_left (a := m*s)
    rw [Nat.mul_add]
    exact lt_of_le_of_lt w.2 (Nat.add_lt_add_left small' _)

theorem from_numerator {N : ℕ → ℕ → ℕ} {a k p C L : ℕ}
    (ha : 0 < a) (hL : 0 < L)
    (approxN : ∀ b c m, L ≤ b → L ≤ c → m ≤ b → m ≤ c →
      Near (m*(k.factorial*N b c)) (m*(p*(b*c)^k)) (C*(b*c)^k)) :
    Limit N a k p (a^k) := by
  apply quotient (E := k*k*a^k) (Nat.pow_pos ha) approxN
  intro b c m hb hc mb _
  have both : m ≤ a*b*c :=
    (mb.trans (Nat.le_mul_of_pos_left _ ha)).trans (Nat.le_mul_of_pos_right _ (hL.trans_le hc))
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_assoc (k*k), ← Nat.mul_pow,
    ← Nat.mul_assoc a]
  exact falling both k

/-- Two independent columns with distinct letters. -/
theorem falling_pair {b c m : ℕ} (mb : m ≤ b) (mc : m ≤ c) (k : ℕ) :
    Near (m*(b.descFactorial k*c.descFactorial k)) (m*(b*c)^k) ((2*k*k)*(b*c)^k) := by
  have l := (falling mb k).mul (c.descFactorial k)
  have r := (falling mc k).mul (b^k)
  rw [show c.descFactorial k * (m*b^k) = b^k * (m*c.descFactorial k) by ac_rfl] at l
  have h := l.trans r
  rw [show c.descFactorial k * (m*b.descFactorial k) = m*(b.descFactorial k*c.descFactorial k)
        by ac_rfl,
      show b^k * (m*c^k) = m*(b*c)^k by rw [Nat.mul_pow]; ac_rfl] at h
  apply h.enlarge
  calc
    _ ≤ c^k * (k*k*b^k) + b^k * (k*k*c^k) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow c k)) _
    _ = _ := by ring

end Hamming.Density
