module
public import Hamming.EmbeddingAxes
public import Hamming.Placement

@[expose] public section
/-! The spare-letter lemma for arbitrary arrays. A letter with a nonempty
block is represented by any row of the block. An empty block needs one
unused letter. Neither the block names nor the number of unused letters
enters the equalization test. -/

namespace Hamming.Transport
open Hamming.Automorph

/-- Restriction along arbitrary injections of the three alphabets. -/
theorem restrict {a b c d e f : ℕ} (u : Fin a ↪ Fin d) (v : Fin b ↪ Fin e)
    (w : Fin c ↪ Fin f) (S : Finset (Point a b c))
    (h : Equalizes (S.image fun x => (u x.1, v x.2.1, w x.2.2))) :
    Equalizes S := by
  let g : Point a b c → Point d e f := fun x => (u x.1, v x.2.1, w x.2.2)
  have inj : Function.Injective g := by
    intro x y he
    simpa only [g, Prod.mk.injEq, u.injective.eq_iff, v.injective.eq_iff,
      w.injective.eq_iff, ← Prod.ext_iff] using he
  have iso (x y) : dist (g x) (g y) = dist x y := by
    simp only [g, dist, u.injective.eq_iff, v.injective.eq_iff, w.injective.eq_iff]
  intro x hx y hy hxy
  have outside (z) (hz : z ∉ S) : g z ∉ S.image g := by
    intro hm
    obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hm
    exact hz (inj he ▸ hr)
  obtain ⟨z, hz, eq⟩ := h _ (outside x hx) _ (outside y hy) (inj.ne hxy)
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨r, hr, (iso x r).symm.trans (eq.trans (iso y r))⟩

/-- Equality of the three partitions after matching rows and columns. -/
def Same (L M : List Row) (π : Fin L.length ≃ Fin M.length) (σ : Equiv.Perm Axis) : Prop :=
  ∀ i j k, get (L.get i) k = get (L.get j) k ↔
    get (M.get (π i)) (σ k) = get (M.get (π j)) (σ k)

/-- Existence of a letter in this alphabet that occurs in no row. -/
def Spare (n : Row) (L : List Row) (k : Axis) : Prop :=
  ∃ x < get n k, ∀ r ∈ L, x ≠ get r k

variable {n m : Row} {L M : List Row}
variable {π : Fin L.length ≃ Fin M.length} {σ : Equiv.Perm Axis}

private theorem chooseLetter (hm : ∀ r ∈ M, Inside m.1 m.2.1 m.2.2 r)
    (same : Same L M π σ) (flags : ∀ k, Spare n L k → Spare m M (σ k))
    (k : Axis) (x : ℕ) (hx : x < get n k) :
    ∃ y < get m (σ k), ∀ i, x = get (L.get i) k ↔ y = get (M.get (π i)) (σ k) := by
  by_cases found : ∃ i, x = get (L.get i) k
  · obtain ⟨i, rfl⟩ := found
    exact ⟨_, (Embedding.inside_axes _ _).mp (hm _ (M.get_mem (π i))) (σ k), fun j => same i j k⟩
  · have spare : Spare n L k := by
      refine ⟨x, hx, ?_⟩
      intro r hr he
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
      exact found ⟨i, he⟩
    obtain ⟨y, hy, miss⟩ := flags k spare
    exact ⟨y, hy, fun i => iff_of_false (fun he => found ⟨i, he⟩) (miss _ (M.get_mem (π i)))⟩

private theorem sameRow {x y r s : Row}
    (h : ∀ k, get x k = get r k ↔ get y (σ k) = get s (σ k)) :
    (x = r ↔ y = s) ∧ D x r = D y s := by
  have ext (v w : Row) : v = w ↔ ∀ k, get v k = get w k :=
    ⟨by rintro rfl _; rfl, fun e => Prod.ext (e 0) (Prod.ext (e 1) (e 2))⟩
  constructor
  · rw [ext x r, ext y s]
    constructor
    · intro he k
      obtain ⟨j, rfl⟩ := σ.surjective k
      exact (h j).mp (he j)
    · exact fun he k => (h k).mpr (he (σ k))
  · have e := ((Embedding.axis_perm σ).map
      fun k => if get y k = get s k then 0 else 1).sum_eq
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      ← Nat.add_assoc, ← h] at e
    exact e

/-- Each vertex has an image with exactly the same distances to all rows.
It belongs to the array precisely when its image does. -/
theorem vertex (hm : ∀ r ∈ M, Inside m.1 m.2.1 m.2.2 r)
    (same : Same L M π σ) (flags : ∀ k, Spare n L k → Spare m M (σ k))
    (x : Row) (hx : Inside n.1 n.2.1 n.2.2 x) :
    ∃ y, Inside m.1 m.2.1 m.2.2 y ∧ ∀ i,
      (x = L.get i ↔ y = M.get (π i)) ∧ D x (L.get i) = D y (M.get (π i)) := by
  have existsLetter (k : Axis) :=
    chooseLetter hm same flags k (get x k) ((Embedding.inside_axes x n).mp hx k)
  let f := fun k => (existsLetter k).choose
  let y := (f (σ.symm 0), f (σ.symm 1), f (σ.symm 2))
  have hy (k : Axis) : get y k = f (σ.symm k) := by
    rcases Embedding.axis_cases k with rfl | rfl | rfl <;> rfl
  refine ⟨y, (Embedding.inside_axes _ _).mpr ?_, fun i => sameRow (σ:=σ) ?_⟩
  · intro k
    rw [hy]
    have bound : f (σ.symm k) < get m (σ (σ.symm k)) := (existsLetter (σ.symm k)).choose_spec.1
    simpa only [Equiv.apply_symm_apply] using bound
  · intro k
    rw [hy, Equiv.symm_apply_apply]
    exact (existsLetter k).choose_spec.2 i

/-- The one-way statement also permits deleting all unused letters in
any subset of the columns, with arbitrary relabelling. -/
theorem transport (hm : ∀ r ∈ M, Inside m.1 m.2.1 m.2.2 r)
    (same : Same L M π σ) (flags : ∀ k, Spare n L k → Spare m M (σ k))
    (ok : EqualList m.1 m.2.1 m.2.2 M) : EqualList n.1 n.2.1 n.2.2 L := by
  intro x y hx hy
  obtain ⟨u, hu, fu⟩ := vertex hm same flags x hx
  obtain ⟨v, hv, fv⟩ := vertex hm same flags y hy
  obtain ⟨z, hz, witness⟩ := ok u v hu hv
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hz
  obtain ⟨i, rfl⟩ := π.surjective j
  exact ⟨_, L.get_mem i, by rwa [(fu i).1, (fv i).1, (fu i).2, (fv i).2]⟩

/-- The test for two arbitrary arrays agrees whenever their equality
partitions and unused-letter flags agree up to row and column permutation. -/
theorem invariant (hn : ∀ r ∈ L, Inside n.1 n.2.1 n.2.2 r)
    (hm : ∀ r ∈ M, Inside m.1 m.2.1 m.2.2 r)
    (same : Same L M π σ) (flags : ∀ k, Spare n L k ↔ Spare m M (σ k)) :
    EqualList n.1 n.2.1 n.2.2 L ↔ EqualList m.1 m.2.1 m.2.2 M := by
  refine ⟨transport (π:=π.symm) (σ:=σ.symm) hn ?_ ?_,
    transport hm same fun k => (flags k).mp⟩
  · intro i j k
    simpa only [Equiv.apply_symm_apply] using (same (π.symm i) (π.symm j) (σ.symm k)).symm
  · intro k
    simpa only [Equiv.apply_symm_apply] using (flags (σ.symm k)).mpr

private theorem fits {a b c : ℕ} {S : Finset (Point a b c)}
    (seen : S.image Boxes.encode = L.toFinset) : ∀ r ∈ L, Inside a b c r := by
  intro r hr
  have hm : r ∈ S.image Boxes.encode := seen.symm ▸ List.mem_toFinset.mpr hr
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hm
  exact ⟨x.1.isLt, x.2.1.isLt, x.2.2.isLt⟩

/-- The corresponding equivalence for the original outside-pair definition
of distance-equalization of nonempty sets. -/
theorem equalizes_iff {a b c d e f : ℕ}
    (S : Finset (Point a b c)) (T : Finset (Point d e f))
    (left : S.image Boxes.encode = L.toFinset) (right : T.image Boxes.encode = M.toFinset)
    (nonempty : L ≠ []) (same : Same L M π σ)
    (flags : ∀ k, Spare (a,b,c) L k ↔ Spare (d,e,f) M (σ k)) :
    Equalizes S ↔ Equalizes T := by
  have hm : M ≠ [] := by
    intro he
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil L nonempty
    obtain ⟨i, _⟩ := List.mem_iff_get.mp hr
    have h := (π i).isLt
    simp [he] at h
  rw [Boxes.placed S (Equiv.refl _) (fun _ _ => rfl) left nonempty,
    Boxes.placed T (Equiv.refl _) (fun _ _ => rfl) right hm]
  exact invariant (fits left) (fits right) same flags

end Hamming.Transport
