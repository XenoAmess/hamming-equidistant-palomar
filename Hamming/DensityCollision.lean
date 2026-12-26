module
public import Hamming.DensityArrays

@[expose] public section
namespace Hamming.Density
open scoped Classical

def distinctColumns {a b c k : ℕ} (R : Fin k → Point a b c) :=
  Function.Injective (fun i => (R i).2.1) ∧ Function.Injective (fun i => (R i).2.2)

/-- Ordered samples with a repeated letter in the second or third column. -/
noncomputable def collisions (a b c k : ℕ) :=
  Fintype.card {R : Fin k → Point a b c // ¬ distinctColumns R}

theorem collisions_count (a b c k : ℕ) :
    collisions a b c k = a^k * ((b*c)^k - b.descFactorial k * c.descFactorial k) := by
  let e : {R : Fin k → Point a b c // distinctColumns R} ≃
      (Fin k → Fin a) × {f : Fin k → Fin b // Function.Injective f} ×
        {g : Fin k → Fin c // Function.Injective g} :=
    { toFun := fun R => (fun i => (R.val i).1, ⟨fun i => (R.val i).2.1,R.property.1⟩,
                         ⟨fun i => (R.val i).2.2,R.property.2⟩)
      invFun := fun x => ⟨fun i => (x.1 i, x.2.1.val i, x.2.2.val i),
                           x.2.1.property, x.2.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [collisions, Fintype.card_subtype_compl, Fintype.card_congr e,
    Fintype.card_prod, Fintype.card_prod, injections, injections,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    show Fintype.card (Point a b c) = a*(b*c) by simp [Point],
    Nat.mul_pow a, Nat.mul_sub]

private theorem one_column (n k : ℕ) :
    n * n^k ≤ n * n.descFactorial k + k.choose 2 * n^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = n * (n*n^k) := by ring
      _ ≤ n * (n*n.descFactorial k + k.choose 2 * n^k) := Nat.mul_le_mul_left n ih
      _ ≤ n * ((n-k+k)*n.descFactorial k + k.choose 2 * n^k) := by
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
      _ = n * ((n-k)*n.descFactorial k) + k*(n*n.descFactorial k) + k.choose 2*n^(k+1) := by ring
      _ ≤ n * ((n-k)*n.descFactorial k) + k*(n*n^k) + k.choose 2*n^(k+1) := by
        exact Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n k))) _) _
      _ = _ := by
        rw [Nat.descFactorial_succ, Nat.choose_succ_succ k 1, Nat.choose_one_right]
        ring

/-- The union bound choose(k,2) (1/b + 1/c) after clearing denominators. -/
theorem collision_probability (a b c k : ℕ) :
    b*c * collisions a b c k ≤ k.choose 2 * (b+c) * (a*b*c)^k := by
  have h := Nat.mul_le_mul_left (c*c^k) (one_column b k)
  have g := Nat.mul_le_mul_left (b*b.descFactorial k) (one_column c k)
  have g' := Nat.mul_le_mul_left (b * (k.choose 2*c^k)) (Nat.descFactorial_le_pow b k)
  rw [collisions_count, Nat.mul_left_comm, Nat.mul_assoc a, Nat.mul_pow a, Nat.mul_left_comm _ (a^k)]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add', Nat.mul_pow]
  ring_nf at h g g' ⊢
  omega

/-- Every k-subset occurs in exactly k! injective samples. -/
theorem uniform {a b c k : ℕ} (S : Finset (Point a b c)) (hk : S.card = k) :
    Fintype.card {R : Fin k → Point a b c //
      Function.Injective R ∧ Finset.univ.image R = S} = k.factorial := by
  have h := arrays k (fun T => T = S)
  have aux (T : Finset (Point a b c)) : (T.card = k ∧ T = S) ↔ T = S :=
    ⟨And.right,fun e => ⟨e.symm ▸ hk,e⟩⟩
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1; exact Subsingleton.elim _ _
  rw [Fintype.card_subtype]
  have hs : (Finset.univ.filter fun T : Finset (Point a b c) => T.card = k ∧ T = S) = {S} := by
    ext T; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,aux]
  rw [hs,Finset.card_singleton,Nat.mul_one]

noncomputable def distinctRows (a b c k : ℕ) :=
  Fintype.card {R : Fin k → Point a b c // Function.Injective R}

theorem distinct_count (a b c k : ℕ) : distinctRows a b c k = (a*b*c).descFactorial k := by
  have h := arrays k (fun _ : Finset (Point a b c) => True)
  simp only [and_true, Fintype.card_finset_len] at h
  rw [show Fintype.card (Point a b c) = a*b*c by simp [Point,Nat.mul_assoc]] at h
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact h

/-- The event of distinct rows has probability tending to one. -/
theorem conditioning (a k : ℕ) (ha : 0 < a) :
    ∀ r : ℕ, 0 < r → ∃ M, ∀ b c : ℕ, M ≤ b → M ≤ c →
      let T := (a*b*c)^k
      0 < T ∧ distinctRows a b c k ≤ T ∧ r*T < r*distinctRows a b c k + T := by
  intro r _
  refine ⟨r*k.choose 2+1,?_⟩
  intro b c hb hc
  rw [distinct_count]
  have h : r*k.choose 2 < a*b*c := by
    apply lt_of_lt_of_le hb
    exact (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_mul_of_pos_right _ (by omega))
  have ht : 0 < (a*b*c)^k := Nat.pow_pos (by omega)
  refine ⟨ht, Nat.descFactorial_le_pow _ _, ?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := a*b*c)
  have e := Nat.mul_le_mul_left r (one_column (a*b*c) k)
  have f := Nat.mul_lt_mul_of_pos_right h ht
  rw [Nat.mul_add, Nat.mul_left_comm r, Nat.mul_left_comm r, ← Nat.mul_assoc r] at e
  rw [Nat.mul_add]
  exact lt_of_le_of_lt e (Nat.add_lt_add_left f _)

end Hamming.Density
