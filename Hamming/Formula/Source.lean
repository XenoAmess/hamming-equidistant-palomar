module
public import Hamming.Formula.Check

@[expose] public section
namespace Hamming.Formula

theorem single (t : Realize.Entry) (u v : Row) :
    (scale / t.group) * countAt t u v =
      weight u t.support * factor t (spare v t.support) := by
  unfold countAt factor
  change _ = weight u t.support *
    (if Realize.fit t v.1 v.2.1 v.2.2 then scale / t.group * factorials t.support else 0)
  cases h : Realize.fit t v.1 v.2.1 v.2.2
  · simp
  · simp only [ite_true, weight, factorials, Nat.descFactorial_eq_factorial_mul_choose]
    ac_rfl


theorem six (t : Realize.Entry) (u v : Row) :
    ((assignments t).map (evalPart u v)).sum =
      (scale / t.group) * presentations t u v := by
  obtain ⟨_,_,_⟩ := u
  obtain ⟨_,_,_⟩ := v
  simp only [presentations, Changes.orientations, List.zip_cons_cons, List.zip_nil_left,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.mul_add, Nat.mul_zero, single]
  obtain ⟨_,⟨a,b,c⟩,_,_,_⟩ := t
  simp only [assignments, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    evalPart, weight, spare, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem sum_assignments (T : List Realize.Entry) (k : ℕ) (u v : Row) :
    (((T.filter fun t => t.rows.length == k).flatMap assignments).map (evalPart u v)).sum =
      (T.map fun t =>
        if t.rows.length = k then (scale / t.group) * presentations t u v else 0).sum := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    by_cases h : t.rows.length = k <;> simp [h, six, ih]

theorem clear_denominators (T : List Realize.Entry) (k : ℕ) (u v : Row)
    (hs : ∀ t ∈ T, t.group ∣ scale)
    (hd : ∀ t ∈ T, t.rows.length = k → t.group ∣ presentations t u v) :
    (T.map fun t =>
        if t.rows.length = k then (scale / t.group) * presentations t u v else 0).sum =
      scale * (T.map fun t =>
        if t.rows.length = k then presentations t u v / t.group else 0).sum := by
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    rw [ih (fun s sh => hs s (List.mem_cons_of_mem _ sh))
           (fun s sh => hd s (List.mem_cons_of_mem _ sh))]
    split
    · next ht =>
      have h := hd t (List.mem_cons_self ..) ht
      calc
        _ = scale / t.group * (t.group * (presentations t u v / t.group)) + _ := by
          rw [Nat.mul_div_cancel' h]
        _ = _ := by rw [← Nat.mul_assoc, Nat.div_mul_cancel (hs t (List.mem_cons_self ..))]
    · simp

end Hamming.Formula
