module
public import Hamming.CrossCells
public import Hamming.EmbeddingLetters

@[expose] public section
/-! Unlabelled partitions of the third column are represented by their
equality relations on the fixed slots. Summation precedes division. -/

namespace Hamming.Cross
open Finset
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 384

variable {a b c : ℕ} {m : Matrix a b} {P : Family a b c}

def partition (f : Slot m → Fin c) (x y : Slot m) : Bool := decide (f x = f y)

abbrev Partitions (m : Matrix a b) (P : Family a b c) :=
  {R : Slot m → Slot m → Bool // ∃ w : Word m P, partition w.val = R}

def forgetNames (w : Word m P) : Partitions m P := ⟨partition w.val,w,rfl⟩

theorem partition_eq {f g : Slot m → Fin c} :
    partition f = partition g ↔ ∀ i j, f i = f j ↔ g i = g j := by
  simp [funext_iff, partition]

theorem rows_relabel (f : Slot m → Fin c) (e : Equiv.Perm (Fin c)) :
    rows (e ∘ f) = rename (Equiv.refl _) (Equiv.refl _) e (rows f) := by
  rw [rename,rows,rows,image_image]
  rfl

theorem relabel_word (hP : Stable P) (w : Word m P) (g : Slot m → Fin c)
    (hg : ∀ i j, g i = g j ↔ w.val i = w.val j) :
    Distinct g ∧ Function.Surjective g ∧ P (rows g) := by
  let t := fun x => (w.property.2.1 x).choose
  have ht (x) : w.val (t x) = x := (w.property.2.1 x).choose_spec
  have hi : Function.Injective (g ∘ t) := by
    intro x y h
    exact (ht x).symm.trans (((hg _ _).mp h).trans (ht y))
  let e : Equiv.Perm (Fin c) := Equiv.ofBijective _
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩)
  have he : g = e ∘ w.val := funext fun i => (hg i (t (w.val i))).mpr (ht _).symm
  rw [he,rows_relabel]
  exact ⟨fun i j => e.injective.comp (w.property.1 i j),
    e.surjective.comp w.property.2.1,hP _ _ _ _ w.property.2.2⟩

theorem count_names (m : Matrix a b) (hP : Stable P) :
    Fintype.card (Word m P) = Fintype.card (Partitions m P) * c.factorial := by
  apply constant_fibres forgetNames
  rintro ⟨_, w, rfl⟩
  let f := fun i => (w.val i).val
  have hf : Embedding.Covers f c := by
    refine ⟨fun i => (w.val i).isLt,fun x => ?_⟩
    obtain ⟨i,hi⟩ := w.property.2.1 x
    exact ⟨i,congrArg Fin.val hi⟩
  have mem (g : Slot m → Fin c) :
      (∀ i j, g i = g j ↔ f i = f j) ↔ partition g = partition w.val := by
    simp only [f,partition_eq,Fin.val_inj]
  let e : {v : Word m P // forgetNames v = forgetNames w} ≃ Embedding.Assignment c f :=
    { toFun := fun v => ⟨v.val.val, (mem _).mpr (congrArg Subtype.val v.property)⟩
      invFun := fun g => ⟨⟨g.val,relabel_word hP w _ (partition_eq.mp ((mem _).mp g.property))⟩,
        Subtype.ext ((mem _).mp g.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans ((hf.card c).trans (Nat.descFactorial_self c))

/-- The number of passing third partitions times the label factorial
is divisible by the product of the intersection factorials. This holds
also for empty cells and for tests that discard every partition. -/
theorem third_count (m : Matrix a b) (hP : Stable P) :
    Fintype.card (Partitions m P) * c.factorial =
      Fintype.card (Labelled m P) * cellFactor m :=
  (count_names m hP).symm.trans (count_orders m P)

theorem cell_dvd (m : Matrix a b) (hP : Stable P) :
    cellFactor m ∣ Fintype.card (Partitions m P) * c.factorial := by
  rw [third_count m hP]
  exact Nat.dvd_mul_left _ _

theorem prod_factorial_pos {ι : Type} (s : Finset ι) (f : ι → ℕ) :
    0 < ∏ i ∈ s, (f i).factorial := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact Nat.mul_pos (Nat.factorial_pos _) ih

theorem cell_pos (m : Matrix a b) : 0 < cellFactor m := by
  have h (s : Finset (Fin a)) : 0 < ∏ i ∈ s, ∏ j, (m i j).factorial := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi]
      exact Nat.mul_pos (prod_factorial_pos _ (m i)) ih
  exact h univ

end
end Hamming.Cross
