module
public import Hamming.FormulaDef
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Hamming.Loss

open Formula Changes

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- The correction for an exhausted alphabet. -/
def E (x r : ℕ) : ℕ := if x = r then 1 else 0

theorem axis_same (x : ℕ) (l : Letter) : axis x x l = basis x 0 l := by
  cases l <;> simp [axis, basis]

theorem unchanged (x y n : ℕ) : surviving (x,y,n) (x,y,n) = count x y n := by
  simp only [surviving, minSide, count, F, sumTerms, axis_same]

/-- Even if several axes increase simultaneously, each seven-row term has
an exhausted three-letter axis, and each eight-row term an exhausted four. -/
theorem three_to_four {u v : Row} (hu : minSide u = 3) (hv : 4 ≤ minSide v) :
    surviving u v = 0 := by
  unfold minSide at hv
  have hx : v.1 ≠ 3 := by omega
  have hy : v.2.1 ≠ 3 := by omega
  have hz : v.2.2 ≠ 3 := by omega
  rw [surviving, hu]
  simp [table, table7, axis, hx, hy, hz]

theorem four_to_five {u v : Row} (hu : minSide u = 4) (hv : 5 ≤ minSide v) :
    surviving u v = 0 := by
  unfold minSide at hv
  have hx : v.1 ≠ 4 := by omega
  have hy : v.2.1 ≠ 4 := by omega
  have hz : v.2.2 ≠ 4 := by omega
  rw [surviving, hu]
  simp [table, table8, axis, hx, hy, hz]

theorem axis_large {x : ℕ} (h : 6 ≤ x) (y : ℕ) (l : Letter) :
    axis x y l = axis x x l := by
  cases l with
  | inl r => rfl
  | inr r => simp [axis, show x ≠ r.val by omega]

/-- There is no star of order six or larger, so all old bases survive. -/
theorem six_to_seven {u : Row} (hu : 6 ≤ minSide u) (v : Row) :
    surviving u v = count u.1 u.2.1 u.2.2 := by
  unfold minSide at hu
  rw [← unchanged]
  simp only [surviving, axis_large (show 6 ≤ u.1 by omega) v.1,
    axis_large (show 6 ≤ u.2.1 by omega) v.2.1,
    axis_large (show 6 ≤ u.2.2 by omega) v.2.2]

def lost (x y n : ℕ) : ℕ :=
  count x y n - surviving (x,y,n) (x,y,n+1)

def fresh (x y n : ℕ) : ℕ :=
  count x y (n+1) - surviving (x,y,n) (x,y,n+1)

def endsAt (n : ℕ) (t : Term) : Bool :=
  Sum.casesOn t.2.2.2 (fun _ => false) (fun r => n == r.val)

def coeff (x y : ℕ) (t : Term) : ℕ :=
  t.1 * axis x x t.2.1 * axis y y t.2.2.1

theorem split_terms (x y n : ℕ) (T : List Term) :
    (T.map fun t => coeff x y t * axis n n t.2.2.2).sum =
    (T.map fun t => coeff x y t * axis n (n+1) t.2.2.2).sum +
    ((T.filter (endsAt n)).map (coeff x y)).sum := by
  induction T with
  | nil => simp
  | cons t T ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.filter_cons]
    rcases t with ⟨w,l,m,r | r⟩
    · simp [endsAt, axis, Nat.add_assoc]
    · by_cases h : n = r.val
      · simp [endsAt, axis, h]
        omega
      · simp [endsAt, axis, h]

/-- Loss comes exactly from ordered terms whose final letter is n-star. -/
theorem lost_eq (x y n : ℕ) :
    lost x y n =
    (((table (min (min x y) n)).filter (endsAt n)).map (coeff x y)).sum := by
  rw [lost, ← unchanged]
  simp only [surviving, minSide]
  exact Nat.sub_eq_of_eq_add' (split_terms x y n _)

theorem three_loss {x y : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) :
    lost x y 3 =
      729*x.choose 3*y.choose 3 +
      26244*(x.choose 3*E y 3 + E x 3*y.choose 3) +
      39123*E x 3*E y 3 +
      36*(E x 3*E y 4 + E x 4*E y 3) +
      48600*x.choose 5*y.choose 5 := by
  rw [lost_eq, min_eq_right (show 3 ≤ min x y by omega)]
  have ht : (table 3).filter (endsAt 3) =
      [(729,.inl 3,.inl 3,.inr 3), (26244,.inl 3,.inr 3,.inr 3),
       (26244,.inr 3,.inl 3,.inr 3), (39123,.inr 3,.inr 3,.inr 3),
       (36,.inr 3,.inr 4,.inr 3), (36,.inr 4,.inr 3,.inr 3),
       (48600,.inl 5,.inl 5,.inr 3)] := by decide +kernel
  rw [ht]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, coeff, axis, E, and_self]
  ring!

theorem four_loss {x y : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y) :
    lost x y 4 = 2304*x.choose 3*y.choose 3 + 153600*x.choose 5*y.choose 5 := by
  rw [lost_eq, min_eq_right (show 4 ≤ min x y by omega)]
  have ht : (table 4).filter (endsAt 4) =
      [(2304,.inl 3,.inl 3,.inr 4), (153600,.inl 5,.inl 5,.inr 4)] := by decide +kernel
  rw [ht]
  simp [coeff, axis]

theorem five_loss {x y : ℕ} (hx : 5 ≤ x) (hy : 5 ≤ y) :
    lost x y 5 =
      6165*x.choose 3*y.choose 3 + 411000*x.choose 5*y.choose 5 +
      10800*(E x 5*y.choose 3 + x.choose 3*E y 5) + 54000*E x 5*E y 5 := by
  rw [lost_eq, min_eq_right (show 5 ≤ min x y by omega)]
  have ht : (table 5).filter (endsAt 5) =
      [(6165,.inl 3,.inl 3,.inr 5), (10800,.inl 3,.inr 5,.inr 5),
       (10800,.inr 5,.inl 3,.inr 5), (411000,.inl 5,.inl 5,.inr 5),
       (54000,.inr 5,.inr 5,.inr 5)] := by decide +kernel
  rw [ht]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, coeff, axis, E, and_self]
  ring!

theorem four_tied {y : ℕ} (hy : 4 ≤ y) : lost 4 y 4 = 9216*y.choose 3 := by
  rw [four_loss (by decide) hy, show Nat.choose 4 3 = 4 by decide,
    show Nat.choose 4 5 = 0 by decide]
  ring!

theorem large_side {n : ℕ} (hn : 6 ≤ n) (x y : ℕ) : lost x y n = 0 := by
  rw [lost, ← unchanged]
  simp only [surviving, axis_large hn (n+1), Nat.sub_self]

/-- The only loss on increasing a nonminimum side comes from the 334 support. -/
theorem nonminimum {x y n : ℕ} (h : 3 ≤ min x y) (hn : min x y < n) :
    lost x y n = if x = 3 ∧ y = 3 ∧ n = 4 then 36 else 0 := by
  by_cases hl : 6 ≤ n
  · rw [large_side hl, ite_eq_right (by omega : ¬ (x = 3 ∧ y = 3 ∧ n = 4))]
  rw [lost_eq, min_eq_left hn.le]
  rcases (show (min x y = 3 ∧ n = 4) ∨ (min x y = 3 ∧ n = 5) ∨
      (min x y = 4 ∧ n = 5) by omega) with ⟨hm,rfl⟩ | ⟨hm,rfl⟩ | ⟨hm,rfl⟩
  · have ht : (table 3).filter (endsAt 4) = [(36,.inr 3,.inr 3,.inr 4)] := by decide +kernel
    rw [hm, ht]
    simp [coeff, axis]; split_ifs <;> first | rfl | omega
  · rw [hm, show (table 3).filter (endsAt 5) = [] by decide +kernel]
    simp
  · rw [hm, show (table 4).filter (endsAt 5) = [] by decide +kernel]
    simp

theorem counts_33 {y : ℕ} (hy : 3 ≤ y) :
    count 3 y 3 = 27702*y.choose 3 + 92340*E y 3 + 36*E y 4 ∧
    count 3 y 4 = 2916*y.choose 3 + 107928*E y 3 ∧
    surviving (3,y,3) (3,y,4) = 729*y.choose 3 + 26973*E y 3 := by
  rcases (show y = 3 ∨ y = 4 ∨ 5 ≤ y by omega) with rfl|rfl|h
  · decide +kernel
  · decide +kernel
  · rw [← unchanged, ← unchanged]
    simp [surviving, minSide, table, table7, axis, E, hy, show y ≠ 3 by omega,
      show y ≠ 4 by omega, show Nat.choose 3 5 = 0 by decide]
    omega

theorem three_tied {y : ℕ} (hy : 3 ≤ y) :
    lost 3 y 3 = 26973*y.choose 3 + 65367*E y 3 + 36*E y 4 ∧
    fresh 3 y 3 = 2187*y.choose 3 + 80955*E y 3 := by
  obtain ⟨ho,hn,hs⟩ := counts_33 hy
  rw [lost, fresh, ho, hn, hs]
  omega

/-- The signed difference is expressed in the naturals with all negative
terms moved to the other side of the equality. -/
theorem three_net {y : ℕ} (hy : 3 ≤ y) :
    count 3 y 4 + 24786*y.choose 3 + 36*E y 4 =
      count 3 y 3 + 15588*E y 3 ∧ count 3 y 4 < count 3 y 3 := by
  obtain ⟨ho,hn,_⟩ := counts_33 hy
  have h : E y 3 ≤ 1 := by unfold E; split <;> omega
  have := Nat.choose_pos hy
  omega

theorem examples :
    count 3 3 3 = 120042 ∧ count 3 3 4 = 110844 ∧ count 3 4 4 = 11664 ∧
    count 3 3 5 = 277020 ∧ count 3 3 6 = 554040 ∧ count 3 3 7 = 969570 ∧
    surviving (3,3,4) (3,4,4) = 2916 ∧
    count 3 4 4 - surviving (3,3,4) (3,4,4) = 8748 ∧
    lost 3 3 4 = 36 ∧ fresh 3 3 4 = 166212 ∧
    surviving (3,3,4) (3,3,5) = 110808 := by decide +kernel

def gain (n : ℕ) (l : Letter) : ℕ :=
  Sum.casesOn l (fun r => if r.val = 0 then 0 else n.choose (r.val-1)) (fun r => E (n+1) r.val)

theorem step_axis (n : ℕ) (l : Letter) :
    axis (n+1) (n+1) l = axis n (n+1) l + gain n l := by
  cases l with
  | inl r =>
    cases h : r.val with
    | zero => simp [axis,gain,h]
    | succ k => simp [axis,gain,h,Nat.choose_succ_succ,Nat.add_comm]
  | inr r =>
    have h : ¬ (n = r.val ∧ n+1 = r.val) := by omega
    simp [axis,gain,E,h]

theorem fresh_eq {x y n : ℕ}
    (ht : table (min (min x y) (n+1)) = table (min (min x y) n)) :
    fresh x y n =
      ((table (min (min x y) n)).map fun t => coeff x y t * gain n t.2.2.2).sum := by
  rw [fresh, ← unchanged]
  simp only [surviving, minSide, ht, step_axis n, Nat.mul_add, List.sum_map_add, coeff]
  omega

private theorem one_le (f : Term → ℕ) (T : List Term) (u : Term) (hu : u ∈ T) :
    f u ≤ (T.map f).sum := by
  induction T with
  | nil => simp at hu
  | cons t T ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hu with rfl | h
    · omega
    · have := ih h
      omega

private theorem two_le (f : Term → ℕ) (T : List Term) (u v : Term)
    (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v) :
    f u + f v ≤ (T.map f).sum := by
  induction T with
  | nil => simp at hu
  | cons t T ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hu with rfl | h
    · have := one_le f T v ((List.mem_cons.mp hv).resolve_left hne.symm)
      omega
    rcases List.mem_cons.mp hv with rfl | h'
    · have := one_le f T u h
      omega
    · have := ih h h'
      omega

theorem four_gain {y : ℕ} (hy : 4 ≤ y) :
    2304 * 6 * y.choose 3 ≤ fresh 4 y 4 := by
  rw [fresh_eq (by rw [min_eq_left hy]; rfl), min_eq_left hy, Nat.min_self]
  have ht : (2304,.inr 4,.inl 3,.inl 3) ∈ table 4 := by decide +kernel
  refine le_trans ?_ (one_le _ _ _ ht)
  change 2304 * 6 * y.choose 3 ≤ 2304 * 1 * y.choose 3 * 6
  exact le_of_eq (by ring)

theorem table5_eq {x y : ℕ} (hx : 5 ≤ x) (hy : 5 ≤ y) :
    table (min (min x y) 6) = table (min (min x y) 5) := by
  unfold table
  split_ifs <;> first | omega | rfl

theorem five_gain {x y : ℕ} (hx : 5 ≤ x) (hy : 5 ≤ y) :
    208440*x.choose 3*y.choose 3 ≤ fresh x y 5 := by
  rw [fresh_eq (table5_eq hx hy), min_eq_right (show 5 ≤ min x y by omega)]
  have ht : (20844,.inl 3,.inl 3,.inl 3) ∈ table 5 := by decide +kernel
  refine le_trans ?_ (one_le _ _ _ ht)
  change _ ≤ 20844*x.choose 3*y.choose 3*10
  exact le_of_eq (by ring)

theorem five_gain_tied {y : ℕ} (hy : 5 ≤ y) :
    208440*10*y.choose 3 + 5*411000*y.choose 5 ≤ fresh 5 y 5 := by
  rw [fresh_eq (table5_eq (by decide) hy), min_eq_right (show 5 ≤ min 5 y by omega)]
  have ht : (20844,.inl 3,.inl 3,.inl 3) ∈ table 5 := by decide +kernel
  have hu : (411000,.inr 5,.inl 5,.inl 5) ∈ table 5 := by decide +kernel
  refine le_trans ?_ (two_le _ _ _ _ ht hu (by decide))
  change _ ≤ 20844*10*y.choose 3*10 + 411000*1*y.choose 5*5
  exact le_of_eq (by ring)

theorem five_gain_large {x y : ℕ} (hx : 6 ≤ x) (hy : 7 ≤ y) :
    208440*x.choose 3*y.choose 3 + 362880000*x.choose 6*y.choose 7 ≤ fresh x y 5 := by
  rw [fresh_eq (table5_eq (by omega) (by omega)), min_eq_right (show 5 ≤ min x y by omega)]
  have ht : (20844,.inl 3,.inl 3,.inl 3) ∈ table 5 := by decide +kernel
  have hu : (362880000,.inl 6,.inl 7,.inl 6) ∈ table 5 := by decide +kernel
  refine le_trans ?_ (two_le _ _ _ _ ht hu (by decide))
  change _ ≤ 20844*x.choose 3*y.choose 3*10 + 362880000*x.choose 6*y.choose 7*1
  exact le_of_eq (by ring)

theorem four_more {y : ℕ} (hy : 4 ≤ y) : lost 4 y 4 < fresh 4 y 4 := by
  rw [four_tied hy]
  have := four_gain hy
  have := Nat.choose_pos (show 3 ≤ y by omega)
  omega

private theorem choose_ratio {k x : ℕ} (hk : 5 ≤ k) (hx : k ≤ x) :
    x.choose 5 ≤ k.choose 5 * x.choose k := by
  rw [Nat.mul_comm, Nat.choose_mul hk]
  exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))

theorem five_dominates {x y : ℕ} (hx : 6 ≤ x) (hy : 7 ≤ y) :
    411000*x.choose 5*y.choose 5 ≤ 362880000*x.choose 6*y.choose 7 := by
  have h := Nat.mul_le_mul (choose_ratio (by decide : 5 ≤ 6) hx)
    (choose_ratio (by decide : 5 ≤ 7) hy)
  rw [show Nat.choose 6 5 = 6 by decide, show Nat.choose 7 5 = 21 by decide] at h
  calc
    _ ≤ 411000*((6*x.choose 6)*(21*y.choose 7)) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ h
    _ = 51786000*(x.choose 6*y.choose 7) := by ring
    _ ≤ _ := by
      rw [Nat.mul_assoc 362880000]
      exact Nat.mul_le_mul_right _ (by decide)

theorem five_first {x y : ℕ} (hx : 5 ≤ x) (hy : 5 ≤ y) :
    lost x y 5 < 208440*x.choose 3*y.choose 3 + 411000*x.choose 5*y.choose 5 := by
  rw [five_loss hx hy]
  have a := Nat.choose_pos (show 3 ≤ x by omega)
  have b := Nat.choose_pos (show 3 ≤ y by omega)
  have p : E x 5 ≤ x.choose 3 := by unfold E; split <;> omega
  have q : E y 5 ≤ y.choose 3 := by unfold E; split <;> omega
  have := Nat.mul_le_mul p q
  have := Nat.mul_le_mul_left (x.choose 3) q
  have := Nat.mul_le_mul_right (y.choose 3) p
  have := Nat.mul_pos a b
  simp only [Nat.mul_assoc]
  omega

theorem five_more {x y : ℕ} (hx : 5 ≤ x) (hxy : x ≤ y) : lost x y 5 < fresh x y 5 := by
  have hy : 5 ≤ y := hx.trans hxy
  by_cases eq : x = 5
  · subst x
    have h := five_first (by decide : 5 ≤ 5) hy
    rw [show Nat.choose 5 3 = 10 by decide, Nat.choose_self] at h
    have := five_gain_tied hy
    omega
  by_cases big : 7 ≤ y
  · exact lt_of_lt_of_le (five_first hx hy)
      (le_trans (Nat.add_le_add_left (five_dominates (by omega) big) _)
        (five_gain_large (by omega) big))
  have ex : x = 6 := by omega
  have ey : y = 6 := by omega
  subst x y
  exact lt_of_lt_of_le (by decide +kernel) (five_gain (by decide) (by decide))

/-- All positive single-step losses at nonbinary orders, with the two
unchanged sides written in nondecreasing order. -/
theorem positive_iff {x y n : ℕ} (hx : 3 ≤ x) (hxy : x ≤ y) (hn : 3 ≤ n) :
    0 < lost x y n ↔ n = 3 ∨ (n = 4 ∧ (4 ≤ x ∨ x = 3 ∧ y = 3)) ∨
      (n = 5 ∧ 5 ≤ x) := by
  by_cases h : x < n
  · rw [nonminimum (by omega) (by omega)]
    split <;> omega
  rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with rfl|rfl|rfl|hl
  · rw [three_loss hx (by omega)]
    have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 729) (Nat.choose_pos hx))
      (Nat.choose_pos (show 3 ≤ y by omega))
    omega
  · rw [four_loss (by omega) (by omega)]
    have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2304) (Nat.choose_pos hx))
      (Nat.choose_pos (show 3 ≤ y by omega))
    omega
  · rw [five_loss (by omega) (by omega)]
    have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 6165) (Nat.choose_pos hx))
      (Nat.choose_pos (show 3 ≤ y by omega))
    omega
  · rw [large_side hl]
    omega

/-- The coefficients used when the unique smallest side grows. -/
theorem change_three {x y : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y) :
    count x y 3 = 729*x.choose 3*y.choose 3 + 48600*x.choose 5*y.choose 5 ∧
    2304*x.choose 3*y.choose 3 + 153600*x.choose 5*y.choose 5 ≤ count x y 4 := by
  have hx3 : x ≠ 3 := by omega
  have hy3 : y ≠ 3 := by omega
  have low : min (min x y) 3 = 3 := by omega
  have high : min (min x y) 4 = 4 := by omega
  constructor
  · simp [count, F, sumTerms, basis, low, table, table7, hx3, hy3,
      Nat.choose_eq_zero_of_lt (by decide : 3 < 5)]
  · rw [← unchanged]
    simp only [surviving, minSide, high]
    have ht : (2304,.inl 3,.inl 3,.inr 4) ∈ table 4 := by decide +kernel
    have hu : (153600,.inl 5,.inl 5,.inr 4) ∈ table 4 := by decide +kernel
    refine le_trans ?_ (two_le _ _ _ _ ht hu (by decide))
    change _ ≤ 2304*x.choose 3*y.choose 3*1 + 153600*x.choose 5*y.choose 5*1
    simp

theorem change_four {x y : ℕ} (hx : 5 ≤ x) (hy : 5 ≤ y) :
    count x y 4 = 2304*x.choose 3*y.choose 3 + 153600*x.choose 5*y.choose 5 ∧
    208440*x.choose 3*y.choose 3 + 411000*x.choose 5*y.choose 5 ≤ count x y 5 := by
  have hx4 : x ≠ 4 := by omega
  have hy4 : y ≠ 4 := by omega
  have low : min (min x y) 4 = 4 := by omega
  have high : min (min x y) 5 = 5 := by omega
  constructor
  · simp [count, F, sumTerms, basis, low, table, table8, hx4, hy4]
  · rw [← unchanged]
    simp only [surviving, minSide, high]
    have ht : (20844,.inl 3,.inl 3,.inl 3) ∈ table 5 := by decide +kernel
    have hu : (411000,.inl 5,.inl 5,.inr 5) ∈ table 5 := by decide +kernel
    refine le_trans ?_ (two_le _ _ _ _ ht hu (by decide))
    change _ ≤ 20844*x.choose 3*y.choose 3*10 + 411000*x.choose 5*y.choose 5*1
    exact le_of_eq (by ring)

theorem change_six {x y : ℕ} (hx : 7 ≤ x) (hy : 7 ≤ y) :
    30989952000*x.choose 7*y.choose 7 ≤ count x y 6 ∧
    count x y 7 = 25401600*x.choose 7*y.choose 7 := by
  have low : min (min x y) 6 = 6 := by omega
  have high : min (min x y) 7 = 7 := by omega
  constructor
  · rw [← unchanged]
    simp only [surviving, minSide, low]
    have ht : (30989952000,.inl 7,.inl 7,.inl 6) ∈ table 6 := by decide +kernel
    refine le_trans ?_ (one_le _ _ _ ht)
    change _ ≤ 30989952000*x.choose 7*y.choose 7*1
    simp
  · simp [count, F, sumTerms, basis, high, table, diagonal]

end Hamming.Loss
