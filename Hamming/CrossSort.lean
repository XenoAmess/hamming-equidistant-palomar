module
public import Hamming.CrossCells
public import Hamming.CrossTies
public import Mathlib.Data.List.Lex

@[expose] public section
/-! Order the first coordinate by decreasing frequency and then the
second by decreasing lexicographic order of its intersection vector. -/

namespace Hamming.Cross
open Finset
open scoped Classical
noncomputable section

variable {a b c : ℕ}

def sizeKey (m : Matrix a b) (i : Fin a) := ∑ j, m i j
def vectorKey (m : Matrix a b) (j : Fin b) := List.ofFn fun i => m i j

def Ordered (m : Matrix a b) : Prop :=
  Antitone (sizeKey m) ∧ Antitone (vectorKey m)

def reindex (m : Matrix a b) (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) :
    Matrix a b := fun i j => m (p i) (q j)

def Canonical (m : Matrix a b) (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) : Prop :=
  Ordered (reindex m p q) ∧
  (∀ i j, i < j → sizeKey (reindex m p q) i = sizeKey (reindex m p q) j → p i < p j) ∧
  (∀ i j, i < j → vectorKey (reindex m p q) i = vectorKey (reindex m p q) j → q i < q j)

theorem sizeKey_reindex (m : Matrix a b) (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) :
    sizeKey (reindex m p q) = sizeKey m ∘ p :=
  funext fun i => Equiv.sum_comp q (m (p i))

theorem vectorKey_reindex (m : Matrix a b) (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) :
    vectorKey (reindex m p q) = vectorKey (reindex m p (Equiv.refl _)) ∘ q := rfl

theorem canonical_iff (m : Matrix a b) (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) :
    Canonical m p q ↔
    (Antitone (sizeKey m ∘ p) ∧
      ∀ i j, i < j → sizeKey m (p i) = sizeKey m (p j) → p i < p j) ∧
    (Antitone (vectorKey (reindex m p (Equiv.refl _)) ∘ q) ∧
      ∀ i j, i < j → vectorKey (reindex m p (Equiv.refl _)) (q i) =
        vectorKey (reindex m p (Equiv.refl _)) (q j) → q i < q j) := by
  rw [Canonical, Ordered, sizeKey_reindex, vectorKey_reindex m p q]
  exact and_and_and_comm

theorem canonical_exists (m : Matrix a b) : ∃ p q, Canonical m p q := by
  obtain ⟨p,hp⟩ := sorted_exists (sizeKey m)
  obtain ⟨q,hq⟩ := sorted_exists (vectorKey (reindex m p (Equiv.refl _)))
  exact ⟨p,q,(canonical_iff _ _ _).mpr ⟨hp,hq⟩⟩

theorem canonical_unique {m : Matrix a b} {p p' : Equiv.Perm (Fin a)}
    {q q' : Equiv.Perm (Fin b)} (h : Canonical m p q) (h' : Canonical m p' q') :
    p = p' ∧ q = q' := by
  rw [canonical_iff] at h h'
  have he := sorted_unique h.1.1 h.1.2 h'.1.1 h'.1.2
  subst p'
  exact ⟨rfl,sorted_unique h.2.1 h.2.2 h'.2.1 h'.2.2⟩

theorem counts_rename (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b))
    (S : Finset (Point a b c)) :
    reindex (counts (rename p q (Equiv.refl _) S)) p q = counts S := by
  funext i j
  have e : cell (rename p q (Equiv.refl _) S) (p i) (q j) = cell S i j := by
    ext x
    rw [cell,cell,mem_filter,mem_filter]
    exact and_congr_right fun _ => mem_rename p q (Equiv.refl _) S i j x
  exact congrArg Finset.card e

theorem counts_inverse (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b))
    (S : Finset (Point a b c)) :
    counts (rename p.symm q.symm (Equiv.refl _) S) = reindex (counts S) p q := by
  funext i j
  have e := congrFun (congrFun (counts_rename p.symm q.symm S) (p i)) (q j)
  simpa [reindex] using e

theorem full_third_rename {S : Finset (Point a b c)} (h : FullThird S)
    (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) :
    FullThird (rename p q (Equiv.refl _) S) := by
  intro x
  obtain ⟨i,j,hij⟩ := h x
  exact ⟨p i,q j,(mem_rename _ _ (Equiv.refl _) _ _ _ _).mpr hij⟩

theorem rename_cancel (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b))
    (S : Finset (Point a b c)) :
    rename p q (Equiv.refl _) (rename p.symm q.symm (Equiv.refl _) S) = S := by
  rw [rename,rename,image_image]
  simp [Function.comp_def]

theorem counts_size (S : Finset (Point a b c)) : ∑ i, sizeKey (counts S) i = S.card := by
  have h : S.card = ∑ u : Fin a × Fin b,
      (S.filter fun x => (x.1,x.2.1) = u).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  rw [h, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  apply card_bij (fun x _ => (i,j,x))
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,rfl⟩
  · exact fun _ _ _ _ he => (Prod.mk.inj (Prod.mk.inj he).2).2
  · rintro ⟨i',j',x⟩ hx
    obtain ⟨hs,he⟩ := mem_filter.mp hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩

theorem positive_cell (S : Finset (Point a b c)) (i j) :
    0 < counts S i j ↔ ∃ x, (i,j,x) ∈ S := by
  simp [counts, Finset.card_pos, Finset.Nonempty, cell]

end
end Hamming.Cross
