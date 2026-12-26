module
public import Hamming.CrossCells

@[expose] public section
/-! Before any equalization test, every set is counted precisely once
by choosing its three supports and then a full set on these supports. -/

namespace Hamming.Cross
open Finset
open scoped Classical
noncomputable section

variable {a b c : ℕ}

def Full (S : Finset (Point a b c)) : Prop :=
  (∀ i, ∃ j x, (i,j,x) ∈ S) ∧ (∀ j, ∃ i x, (i,j,x) ∈ S) ∧ FullThird S

abbrev Fixed (k : ℕ) (P : Family a b c) :=
  {S : Finset (Point a b c) // S.card = k ∧ Full S ∧ P S}

private abbrev Supports (a b c : ℕ) := Finset (Fin a) × Finset (Fin b) × Finset (Fin c)

private def supportOf (S : Finset (Point a b c)) : Supports a b c :=
  (S.image Prod.fst, S.image (fun x => x.2.1), S.image (fun x => x.2.2))

private def label (A : Finset (Fin a)) : Fin A.card ≃ A :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm

private theorem hasLabel (A : Finset (Fin a)) (x : Fin a) (hx : x ∈ A) :
    ∃ i, (label A i).val = x := by
  obtain ⟨i, hi⟩ := (label A).surjective ⟨x, hx⟩
  exact ⟨i, congrArg Subtype.val hi⟩

private theorem fullLabel {ι : Type} (A : Finset (Fin a)) (f : ι → Fin A.card)
    (T : Finset ι) :
    (T.image fun x => (label A (f x)).val) = A ↔ ∀ i, ∃ x ∈ T, f x = i := by
  constructor
  · intro h i
    have hi := (label A i).property
    have hm : (label A i).val ∈ T.image (fun x => (label A (f x)).val) := h.symm ▸ hi
    obtain ⟨x, hx, he⟩ := mem_image.mp hm
    exact ⟨x, hx, (label A).injective (Subtype.ext he)⟩
  · intro h
    ext x
    constructor
    · intro hx
      obtain ⟨y, _, rfl⟩ := mem_image.mp hx
      exact (label A (f y)).property
    · intro hx
      obtain ⟨i, rfl⟩ := hasLabel A x hx
      obtain ⟨y, hy, rfl⟩ := h i
      exact mem_image.mpr ⟨y, hy, rfl⟩

variable (A : Finset (Fin a)) (B : Finset (Fin b)) (C : Finset (Fin c))

private def putLabels (x : Point A.card B.card C.card) : Point a b c :=
  ((label A x.1).val, (label B x.2.1).val, (label C x.2.2).val)

private theorem putLabels_inj : Function.Injective (putLabels A B C) := by
  intro x y he
  have h := Prod.mk.inj he
  exact Prod.ext ((label A).injective (Subtype.ext h.1))
    (Prod.ext ((label B).injective (Subtype.ext (Prod.mk.inj h.2).1))
      ((label C).injective (Subtype.ext (Prod.mk.inj h.2).2)))

private theorem fullPlace (T : Finset (Point A.card B.card C.card)) :
    supportOf (T.image (putLabels A B C)) = (A,B,C) ↔ Full T := by
  simp only [supportOf, image_image, Function.comp_def, putLabels, Prod.mk.injEq, fullLabel]
  simp [Full, FullThird, Point]

private theorem reconstruct (S : Finset (Point a b c)) (hs : supportOf S = (A,B,C)) :
    ∃ T : Finset (Point A.card B.card C.card), T.image (putLabels A B C) = S := by
  simp only [supportOf, Prod.mk.injEq] at hs
  refine ⟨univ.filter (fun x => putLabels A B C x ∈ S), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2
  · intro hx
    have ha : x.1 ∈ A := hs.1 ▸ mem_image_of_mem Prod.fst hx
    have hb : x.2.1 ∈ B := hs.2.1 ▸ mem_image_of_mem (fun y => y.2.1) hx
    have hc : x.2.2 ∈ C := hs.2.2 ▸ mem_image_of_mem (fun y => y.2.2) hx
    obtain ⟨i, hi⟩ := hasLabel A _ ha
    obtain ⟨j, hj⟩ := hasLabel B _ hb
    obtain ⟨t, ht⟩ := hasLabel C _ hc
    have he : putLabels A B C (i,j,t) = x := Prod.ext hi (Prod.ext hj ht)
    exact mem_image.mpr ⟨(i,j,t), mem_filter.mpr ⟨mem_univ _, he.symm ▸ hx⟩, he⟩

private abbrev SizeSets (a b c k : ℕ) := {S : Finset (Point a b c) // S.card = k}
private abbrev OnSupport (a b c k : ℕ) :=
  Fixed k (fun _ : Finset (Point a b c) => True)

private def compress (k : ℕ) :
    OnSupport A.card B.card C.card k ≃
      {S : SizeSets a b c k // supportOf S.val = (A,B,C)} := by
  let f := fun T : OnSupport A.card B.card C.card k =>
    (⟨⟨T.val.image (putLabels A B C),
      (card_image_of_injective _ (putLabels_inj A B C)).trans T.property.1⟩,
      (fullPlace _ _ _ _).mpr T.property.2.1⟩ :
        {S : SizeSets a b c k // supportOf S.val = (A,B,C)})
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro T U h
    exact Subtype.ext (image_injective (putLabels_inj A B C)
      (congrArg (fun z => z.val.val) h))
  · intro S
    obtain ⟨T, hT⟩ := reconstruct A B C S.val.val S.property
    have hk : T.card = k := by
      rw [← card_image_of_injective T (putLabels_inj A B C), hT, S.val.property]
    have hf : Full T := (fullPlace A B C T).mp (by rw [hT, S.property])
    exact ⟨⟨T, hk, hf, trivial⟩, Subtype.ext (Subtype.ext hT)⟩

private abbrev Sizes (a b c : ℕ) := Fin (a+1) × Fin (b+1) × Fin (c+1)

private def sizeOfSide (A : Finset (Fin a)) : Fin (a+1) :=
  ⟨A.card, Nat.lt_succ_of_le (by simpa using A.card_le_univ)⟩

private def sizes (X : Supports a b c) : Sizes a b c :=
  (sizeOfSide X.1, sizeOfSide X.2.1, sizeOfSide X.2.2)

private theorem size_choices (i : Fin (a+1)) (j : Fin (b+1)) (t : Fin (c+1)) :
    (univ.filter fun X : Supports a b c => sizes X = (i,j,t)).card =
      a.choose i * b.choose j * c.choose t := by
  have hh : (univ.filter fun X : Supports a b c => sizes X = (i,j,t)) =
      (univ.powersetCard i) ×ˢ (univ.powersetCard j) ×ˢ (univ.powersetCard t) := by
    ext ⟨A,B,C⟩
    simp [sizes, sizeOfSide, Fin.ext_iff, mem_powersetCard]
  rw [hh]
  simp [card_powersetCard, Nat.mul_assoc]

private theorem group_sizes (f : ℕ → ℕ → ℕ → ℕ) :
    (∑ X : Supports a b c, f X.1.card X.2.1.card X.2.2.card) =
      ∑ i : Fin (a+1), ∑ j : Fin (b+1), ∑ t : Fin (c+1),
        a.choose i * b.choose j * c.choose t * f i j t := by
  rw [← Finset.sum_fiberwise Finset.univ sizes, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
  rw [← size_choices]
  apply sum_const_nat
  intro X hX
  have he := (mem_filter.mp hX).2
  exact congrArg (fun z : Sizes a b c => f z.1 z.2.1 z.2.2) he

/-- Summing the unfiltered counts over all three supports recovers the
number of unrestricted sets of the given size, even for empty supports. -/
theorem all_supports (a b c k : ℕ) :
    (a*b*c).choose k =
      ∑ i : Fin (a+1), ∑ j : Fin (b+1), ∑ t : Fin (c+1),
        a.choose i * b.choose j * c.choose t *
          Fintype.card (Fixed k (fun _ : Finset (Point i j t) => True)) := by
  have hc : Fintype.card (SizeSets a b c k) = (a*b*c).choose k := by
    rw [Fintype.card_finset_len]
    simp [Point, Fintype.card_prod, Nat.mul_assoc]
  rw [← hc, ← Fintype.card_congr
    (Equiv.sigmaFiberEquiv (fun S : SizeSets a b c k => supportOf S.val)),
    Fintype.card_sigma, ← group_sizes (fun x y z => Fintype.card (OnSupport x y z k))]
  refine sum_congr rfl fun X _ => ?_
  exact (Fintype.card_congr (compress X.1 X.2.1 X.2.2 k)).symm

end
end Hamming.Cross
