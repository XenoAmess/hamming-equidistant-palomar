module
public import Hamming.AssemblyLoss

@[expose] public section
namespace Hamming.Assembly
open Formula
open scoped Classical
noncomputable section

variable {x y n : ℕ}

theorem uses_new_letter (lo : 3 ≤ min (min x y) (n+1)) :
    ∃ S : Finset (Point x y (n+1)), Basis S ∧ ∃ z ∈ S, z.2.2 = Fin.last n := by
  have d := exact_min (u:=(x,y,n+1)) lo
  obtain ⟨S,he,hk⟩ := d.1
  have positive (u : Row) (hu : 3 ≤ minSide u) : 0 < size u := by
    unfold size value
    split_ifs <;> omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (hk.symm ▸ positive (x,y,n+1) lo)
  let σ := Equiv.swap z.2.2 (Fin.last n)
  refine ⟨_, (basis_iff d _).mpr ⟨Survival.permute σ he,?_⟩,
    _, Finset.mem_image_of_mem _ hz,Equiv.swap_apply_left _ _⟩
  exact (Finset.card_image_of_injective _ (Survival.relabel_injective σ.injective)).trans hk

theorem fresh_positive (lo : 3 ≤ min (min x y) (n+1)) : 0 < fresh (step x y n) := by
  obtain ⟨S,hs,z,hz,eq⟩ := uses_new_letter lo
  refine Finset.card_pos.mpr ⟨S,Finset.mem_sdiff.mpr ⟨mem_bases.mpr hs,?_⟩⟩
  intro old
  obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp old
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
  have ht := congrArg Fin.val eq
  change w.2.2.val = n at ht
  exact (Nat.ne_of_lt w.2.2.isLt) ht

theorem strict_without_loss (lo : 3 ≤ min (min x y) n)
    (same : size (x,y,n) = size (x,y,n+1)) (none : lost (step x y n) = 0) :
    N x y n < N x y (n+1) := by
  have lo' : 3 ≤ min (min x y) (n+1) := by omega
  have pos := fresh_positive lo'
  have old := exact_min (u:=(x,y,n)) lo
  rw [same] at old
  rw [fresh_eq _ old (exact_min (u:=(x,y,n+1)) lo')] at pos
  rw [lost_eq] at none
  simp only at pos none
  omega

theorem binary_initial :
    N 2 2 2 = 2 ∧ N 2 2 3 = 2 ∧ N 2 2 4 = 10 ∧ N 2 2 5 = 12 := by
  rw [binary_count (by decide) (by decide),binary_count (by decide) (by decide),
    binary_count (by decide) (by decide),binary_count (by decide) (by decide)]
  simp only [Binary.number, Binary.two_count]
  decide

theorem binary_difference (hn : 5 ≤ n) :
    N 2 2 (n+1) - N 2 2 n = 2^n - 2*n ∧ 0 < 2^n - 2*n := by
  have h : 2*n < 2^n ∧ 2*n.choose 2 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [Nat.choose_succ_succ,Nat.choose_one_right,pow_succ,show Nat.succ 1 = 2 from rfl]
      omega
  rw [binary_count (by decide) (by omega),binary_count (by decide) (by omega)]
  simp only [Binary.number,Binary.two_count]
  rw [Nat.choose_succ_succ,Nat.choose_one_right,pow_succ,show Nat.succ 1 = 2 from rfl]
  split_ifs <;> omega

theorem crossing_small (hy : 3 ≤ y) (hb : y ≤ 6) : 2^(3*y) < N 3 y 3 := by
  rw [nonbinary_count (by omega)]
  obtain rfl|rfl|rfl|rfl : y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 := by omega
  all_goals decide +kernel

theorem crossing_three (hy : 7 ≤ y) :
    N 3 y 3 = 27702*y.choose 3 ∧ N 3 (y+1) 3 < 2*N 3 y 3 ∧
      2*N 3 y 3 < 2^(3*y) := by
  have eq (t : ℕ) (ht : 7 ≤ t) : N 3 t 3 = 27702*t.choose 3 := by
    simpa [Loss.E,show t ≠ 3 by omega,show t ≠ 4 by omega] using (counts_33 (y:=t) (by omega)).1
  have twice (t : ℕ) (ht : 7 ≤ t) : (t+1).choose 3 < 2*t.choose 3 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=t+1-3)
    rw [← Nat.choose_mul_succ_eq,Nat.mul_comm 2,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
  rw [eq y hy,eq (y+1) (by omega)]
  refine ⟨rfl, ?_, ?_⟩
  · rw [Nat.mul_left_comm 2]
    exact Nat.mul_lt_mul_of_pos_left (twice y hy) (by decide)
  induction y, hy using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [Nat.mul_succ,pow_add]
    have := twice t ht
    omega

theorem choose_growth {r : ℕ} (hr : r ≤ 5) (hy : r ≤ y) :
    (y+1).choose r ≤ 6*y.choose r := by
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < y+1-r)
  rw [← Nat.choose_mul_succ_eq, Nat.mul_comm 6, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem quarter {a b c r : ℕ} (hb : 4 ≤ b) (hr : r ≤ 5)
    (hc : r ≤ c) (hy : c ≤ y) (start : a * c.choose r < 2^(b*c)) :
    a * y.choose r < 2^(b*y) := by
  induction y, hy using Nat.le_induction with
  | base => exact start
  | succ y hy ih =>
    rw [Nat.mul_succ,pow_add]
    have h : 16 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    calc
      _ ≤ a*(6*y.choose r) := Nat.mul_le_mul_left _ (choose_growth hr (by omega))
      _ = a*y.choose r*6 := by rw [Nat.mul_comm 6,Nat.mul_assoc]
      _ < 2^(b*y)*6 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem quarter_grid {a c r : ℕ} (hc : 4 ≤ c) (hr : r ≤ 5) (hs : r ≤ c)
    (hx : c ≤ x) (hy : c ≤ y) (base : a*c.choose r*c.choose r < 2^(c*c)) :
    a*x.choose r*y.choose r < 2^(x*y) := by
  apply quarter (by omega) hr hs hy
  rw [Nat.mul_right_comm,Nat.mul_comm x c]
  exact quarter hc hr hs hx base

theorem crossing_large (hx : 4 ≤ x) (hy : 4 ≤ y) :
    4*729*x.choose 3*y.choose 3 < 2^(x*y) ∧
    4*48600*x.choose 5*y.choose 5 < 2^(x*y) ∧ 2*N x y 3 < 2^(x*y) := by
  have first : 4*729*x.choose 3*y.choose 3 < 2^(x*y) :=
    quarter_grid (by decide) (by decide) (by decide) hx hy (by decide)
  have second : 4*48600*x.choose 5*y.choose 5 < 2^(x*y) := by
    by_cases h : x < 5
    · rw [Nat.choose_eq_zero_of_lt h,Nat.mul_zero,Nat.zero_mul]
      exact Nat.pow_pos (by decide)
    by_cases h' : y < 5
    · rw [Nat.choose_eq_zero_of_lt h',Nat.mul_zero]
      exact Nat.pow_pos (by decide)
    exact quarter_grid (c:=5) (by decide) (by decide) (by decide) (by omega) (by omega) (by decide)
  refine ⟨first,second,?_⟩
  rw [(change_three hx hy).1]
  rw [Nat.mul_assoc 4 729, Nat.mul_assoc 4] at first
  rw [Nat.mul_assoc 4 48600, Nat.mul_assoc 4] at second
  omega

end
end Hamming.Assembly
