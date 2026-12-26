module
public import Hamming.Slice3
public import Hamming.Slice4
public import Hamming.Slice5
public import Hamming.Slice6
public import Hamming.Slice7

@[expose] public section
namespace Hamming.Changes

private theorem combine {d : Bool} {z a b c e : ℕ}
    (p : verify d z a b = true) (q : verify d (z+1) c e = true) :
    verify d z (a+c) (b+e) = true := by
  cases d <;> cases z <;> simp [verify] at * <;> omega

def Valid (x i : ℕ) := 7 ≤ x ∨ i = 0
def Positive (x y n : ℕ) := ∀ i j h, Valid x i → Valid y j → Valid n h → good x y n i j h = true

private theorem init {x y n : ℕ} (hx : x ∈ sides) (hy : y ∈ sides) (hn : n ∈ sides) :
    Positive x y n := by
  have ready : slice x = true := by
    simp [sides] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact slice3
    · exact slice4
    · exact slice5
    · exact slice6
    · exact slice7
  have passed : check x y n = true :=
    List.all_eq_true.mp (List.all_eq_true.mp ready y hy) n hn
  have hit {t i : ℕ} (ht : Valid t i) (hi : i ≤ 9) : i ∈ orders t := by
    unfold Valid at ht
    rw [orders,List.mem_range]
    split <;> omega
  intro i j h hi hj hh
  by_cases big : 9 < i ∨ 9 < j ∨ 9 < h
  · unfold good
    rw [zero _ _ _ _ _ _ big, zero _ _ _ _ _ _ big]
    cases falls x y n <;> simp [verify] <;> omega
  simp only [check, List.all_eq_true] at passed
  exact passed i (hit hi (by omega)) j (hit hj (by omega)) h (hit hh (by omega))

private theorem next_x {x y n : ℕ} (hx : 7 ≤ x) (p : Positive x y n) :
    Positive (x+1) y n := by
  intro i j h hi hj hh
  have e : falls (x+1) y n = falls x y n := by
    rw [Bool.eq_iff_iff]
    simp only [falls, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  unfold good
  rw [e, sx hx, sx hx]
  apply combine (p i j h (.inl hx) hj hh)
  rw [show i+j+h+1 = (i+1)+j+h by omega]
  exact p (i+1) j h (.inl hx) hj hh

private theorem next_y {x y n : ℕ} (hy : 7 ≤ y) (p : Positive x y n) :
    Positive x (y+1) n := by
  intro i j h hi hj hh
  have e : falls x (y+1) n = falls x y n := by
    rw [Bool.eq_iff_iff]
    simp only [falls, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  unfold good
  rw [e, sy hy, sy hy]
  apply combine (p i j h hi (.inl hy) hh)
  rw [show i+j+h+1 = i+(j+1)+h by omega]
  exact p i (j+1) h hi (.inl hy) hh

private theorem next_n {x y n : ℕ} (hn : 7 ≤ n) (p : Positive x y n) :
    Positive x y (n+1) := by
  intro i j h hi hj hh
  have e : falls x y (n+1) = falls x y n := by
    rw [Bool.eq_iff_iff]
    simp only [falls, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  unfold good
  rw [e, sn hn, sn (show 7 ≤ n+1 by omega)]
  apply combine (p i j h hi hj (.inl hn))
  rw [show i+j+h+1 = i+j+(h+1) by omega]
  exact p i j (h+1) hi hj (.inl hn)

private theorem lift_axis (P : ℕ → Prop) (start : ∀ t ∈ sides, P t)
    (step : ∀ t, 7 ≤ t → P t → P (t+1)) (z : ℕ) (hz : 3 ≤ z) : P z := by
  by_cases h : 7 ≤ z
  · exact Nat.le_induction (motive := fun n _ => P n) (start 7 (by decide)) step z h
  · exact start z (by simp [sides]; omega)

theorem all_orders {x y n : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hn : 3 ≤ n) : Positive x y n := by
  refine lift_axis (fun i => Positive i y n) ?_ (fun _ => next_x) x hx
  intro u hu
  refine lift_axis (fun j => Positive u j n) ?_ (fun _ => next_y) y hy
  intro v hv
  exact lift_axis (Positive u v) (fun _ hw => init hu hv hw) (fun _ => next_n) n hn

/-- Sign theorem for the explicit counting formula, without an upper bound on any side. -/
theorem sign {x y n : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hn : 3 ≤ n) :
    if (n = 3 ∧ min x y = 3) ∨ (n = 6 ∧ 7 ≤ min x y)
    then count x y (n+1) < count x y n
    else count x y n < count x y (n+1) := by
  have p := all_orders hx hy hn 0 0 0 (.inr rfl) (.inr rfl) (.inr rfl)
  unfold good at p
  unfold count
  cases e : falls x y n <;> rw [e] at p <;> simp [verify] at p
  · rw [← Bool.not_eq_true] at e
    simp [falls] at e
    split <;> first | assumption | omega
  · simp [falls] at e
    split <;> first | assumption | omega

end Hamming.Changes
