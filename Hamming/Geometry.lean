module
public import Hamming.Basic

@[expose] public section
namespace Hamming

variable {a b c : ℕ}

/-- One edge of the Cartesian product of the three simple complete graphs. -/
def Adjacent (x y : Point a b c) : Prop :=
  (x.1 ≠ y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 = y.2.2) ∨
  (x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 = y.2.2) ∨
  (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 ≠ y.2.2)

inductive Walk : Point a b c → Point a b c → ℕ → Prop
  | nil (x) : Walk x x 0
  | cons {x y z n} : Adjacent x y → Walk y z n → Walk x z (n+1)

theorem triangle_bit {α : Type} [DecidableEq α] (x y z : α) :
    (if x = z then 0 else 1 : ℕ) ≤
      (if x = y then 0 else 1) + (if y = z then 0 else 1) := by
  by_cases h : x = y
  · simp [h]
  · simp only [ite_eq_right h]; split <;> omega

theorem triangle (x y z : Point a b c) : dist x z ≤ dist x y + dist y z := by
  have := triangle_bit x.1 y.1 z.1
  have := triangle_bit x.2.1 y.2.1 z.2.1
  have := triangle_bit x.2.2 y.2.2 z.2.2
  unfold dist
  omega

theorem Walk.lower {x y : Point a b c} {n} (w : Walk x y n) : dist x y ≤ n := by
  induction w with
  | nil => simp [dist]
  | @cons x u y n h _ ih =>
    have d : dist x u = 1 := by
      rcases h with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩ <;> simp [dist,p,q,r]
    have := triangle x u y
    omega

theorem shortest (x y : Point a b c) :
    Walk x y (dist x y) ∧ ∀ n, Walk x y n → dist x y ≤ n := by
  refine ⟨?_, fun _ w => w.lower⟩
  rcases x with ⟨u,v,w⟩
  rcases y with ⟨i,j,k⟩
  have step₃ : Walk (i,j,w) (i,j,k) (if w = k then 0 else 1) := by
    split
    · next e => subst w; exact .nil _
    · next e => exact Walk.cons (y := (i,j,k)) (.inr (.inr ⟨rfl,rfl,e⟩)) (.nil _)
  have step₂ : Walk (i,v,w) (i,j,k) ((if w = k then 0 else 1)+(if v = j then 0 else 1)) := by
    by_cases h : v = j
    · subst v; simpa using step₃
    · rw [ite_eq_right h]
      exact Walk.cons (y := (i,j,w)) (.inr (.inl ⟨rfl,h,rfl⟩)) step₃
  simp only [dist]
  rw [Nat.add_comm _ (if w = k then 0 else 1), Nat.add_comm (if u = i then 0 else 1),
    ← Nat.add_assoc]
  by_cases h : u = i
  · subst u; simpa using step₂
  · rw [ite_eq_right h]
    exact Walk.cons (y := (i,v,w)) (.inl ⟨h,rfl,rfl⟩) step₂

abbrev Base (a b : ℕ) := Fin a × Fin b

def lift (u : Base a b) (i : Fin c) : Point a b c := (u.1,u.2,i)

def projected (u : Base a b) (z : Point a b c) : ℕ :=
  (if u.1 = z.1 then 0 else 1) + (if u.2 = z.2.1 then 0 else 1)

def fibers (S : Finset (Point a b c)) (u v : Base a b) :=
  S.filter fun z => (z.1,z.2.1) = u ∨ (z.1,z.2.1) = v

theorem fiber_bound (S : Finset (Point a b c)) (ok : Equalizes S)
    (u v : Base a b) (ne : u ≠ v) (h : ∀ z ∈ S, projected u z ≠ projected v z) :
    c ≤ (fibers S u v).card := by
  let p : Point a b c → Fin c := fun z => z.2.2
  have covers : (Finset.univ : Finset (Fin c)) ⊆ (fibers S u v).image p := by
    intro i _
    by_cases hu : lift u i ∈ S
    · exact Finset.mem_image.mpr ⟨lift u i, Finset.mem_filter.mpr ⟨hu,.inl rfl⟩,rfl⟩
    by_cases hv : lift v i ∈ S
    · exact Finset.mem_image.mpr ⟨lift v i, Finset.mem_filter.mpr ⟨hv,.inr rfl⟩,rfl⟩
    have neq : lift u i ≠ lift v i := fun e => ne (congrArg (fun x : Point a b c => (x.1,x.2.1)) e)
    obtain ⟨z,hz,eq⟩ := ok _ hu _ hv neq
    exact (h z hz (Nat.add_right_cancel eq)).elim
  simpa using (Finset.card_le_card covers).trans Finset.card_image_le

end Hamming
