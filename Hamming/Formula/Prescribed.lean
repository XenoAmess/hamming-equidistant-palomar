module
public import Hamming.Formula

@[expose] public section
namespace Hamming.Formula

/-- Only assignments realizing the prescribed support on all axes are counted. -/
def prescribed (t : Realize.Entry) (s v : Row) : ℕ :=
  (((Changes.orientations s).zip (Changes.orientations v)).map fun p =>
    if p.1 = t.support then countAt t p.1 p.2 else 0).sum

theorem prescribed_perm (t : Realize.Entry) (s v : Row) :
    prescribed t s v = ∑ σ : Equiv.Perm (Fin 3),
      if orders s σ = t.support then countAt t (orders s σ) (orders v σ) else 0 := by
  exact sum_perm (fun o => if Automorph.turn o s = t.support then
    countAt t (Automorph.turn o s) (Automorph.turn o v) else 0)

private theorem single_fixed (t : Realize.Entry) (s v : Row) :
    scale / t.group * (if s = t.support then countAt t s v else 0) =
      if s = t.support then factor t (spare v s) else 0 := by
  by_cases h : s = t.support
  · subst s
    simp [single, weight]
  · simp [h]

private theorem coeff_cons (p : Part) (ps : List Part) (s : Row) (f : Flags) :
    totalCoeff (p :: ps) s f =
      (if s = p.support then p.coeff f else 0) + totalCoeff ps s f := by
  by_cases h : s = p.support
  · simp [totalCoeff, h]
  · simp [totalCoeff, h, Ne.symm h]

theorem six_fixed (t : Realize.Entry) (s v : Row) :
    totalCoeff (assignments t) s (spare v s) =
      scale / t.group * prescribed t s v := by
  obtain ⟨_,_,_⟩ := s
  obtain ⟨_,_,_⟩ := v
  simp only [prescribed, Changes.orientations, List.zip_cons_cons, List.zip_nil_left,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.mul_add, Nat.mul_zero,
    single_fixed]
  obtain ⟨_,⟨_,_,_⟩,_,_,_⟩ := t
  simp only [assignments, coeff_cons, spare, Prod.mk.injEq, and_comm, and_left_comm, and_assoc]
  rfl

private theorem coeff_append (ps qs : List Part) (s : Row) (f : Flags) :
    totalCoeff (ps ++ qs) s f = totalCoeff ps s f + totalCoeff qs s f := by
  simp [totalCoeff]

theorem sum_prescribed (T : List Realize.Entry) (k : ℕ) (s v : Row) :
    totalCoeff ((T.filter fun t => t.rows.length == k).flatMap assignments) s (spare v s) =
      (T.map fun t =>
        if t.rows.length = k then scale / t.group * prescribed t s v else 0).sum := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    by_cases h : t.rows.length = k <;> simp [h, coeff_append, six_fixed, ih]

end Hamming.Formula
