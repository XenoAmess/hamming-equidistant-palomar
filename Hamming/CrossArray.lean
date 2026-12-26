module
public import Hamming.CrossSort
public import Hamming.CrossSupports

@[expose] public section
/-! Every labelled set gives exactly one sorted table with its two
tie-respecting assignments and the sets of third letters in its cells. -/

namespace Hamming.Cross
open Finset
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 512

variable {a b c k : ℕ} {P : Family a b c}

def natMatrix (m : Fin a → Fin b → Fin (c+1)) : Matrix a b :=
  fun i j => (m i j).val

def Admissible (k : ℕ) (m : Matrix a b) : Prop :=
  Ordered m ∧ (∑ i, sizeKey m i) = k ∧
    (∀ i, ∃ j, 0 < m i j) ∧ (∀ j, ∃ i, 0 < m i j)

abbrev Table (a b c k : ℕ) :=
  {m : Fin a → Fin b → Fin (c+1) // Admissible k (natMatrix m)}

abbrev Assignments (m : Matrix a b) (P : Family a b c) :=
  Tied (sizeKey m) × Tied (vectorKey m) × Labelled m P

abbrev Record (k : ℕ) (P : Family a b c) :=
  Σ d : Table a b c k, Assignments (natMatrix d.val) P

def actual (r : Record k P) : Finset (Point a b c) :=
  rename r.2.1.val r.2.2.1.val (Equiv.refl _) r.2.2.2.val

theorem original_table (r : Record k P) :
    reindex (counts (actual r)) r.2.1.val r.2.2.1.val = natMatrix r.1.val :=
  (counts_rename _ _ _).trans r.2.2.2.property.1

theorem canonical_record (r : Record k P) :
    Canonical (counts (actual r)) r.2.1.val r.2.2.1.val := by
  rw [Canonical, original_table r]
  exact ⟨r.1.property.1,r.2.1.property,r.2.2.1.property⟩

theorem record_injective : Function.Injective (@actual a b c k P) := by
  intro r s e
  have h := canonical_record r
  rw [e] at h
  obtain ⟨hp,hq⟩ := canonical_unique h (canonical_record s)
  have hm : r.1.val = s.1.val := by
    have he := original_table r
    rw [e,hp,hq,original_table s] at he
    exact funext fun i => funext fun j => Fin.ext (congrFun (congrFun he.symm i) j)
  have hS : r.2.2.2.val = s.2.2.2.val := by
    rw [actual,actual,hp,hq] at e
    apply image_injective _ e
    intro x y he
    exact Prod.ext (s.2.1.val.injective (Prod.mk.inj he).1)
      (Prod.ext (s.2.2.1.val.injective (Prod.mk.inj (Prod.mk.inj he).2).1)
      (Prod.mk.inj (Prod.mk.inj he).2).2)
  obtain ⟨⟨m,hm₀⟩,⟨p,hp₀⟩,⟨q,hq₀⟩,S,hS₀⟩ := r
  obtain ⟨⟨n,hn₀⟩,⟨u,hu₀⟩,⟨v,hv₀⟩,T,hT₀⟩ := s
  change m = n at hm
  change p = u at hp
  change q = v at hq
  change S = T at hS
  subst n u v T
  rfl

theorem reindex_sum (m : Matrix a b) (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) :
    (∑ i, sizeKey (reindex m p q) i) = ∑ i, sizeKey m i := by
  rw [sizeKey_reindex]
  exact Equiv.sum_comp p _

theorem actual_fixed (hP : Stable P) (r : Record k P) :
    (actual r).card = k ∧ Full (actual r) ∧ P (actual r) := by
  obtain ⟨_,hs,hi,hj⟩ := r.1.property
  rw [← original_table r] at hs hi hj
  rw [reindex_sum, counts_size] at hs
  refine ⟨hs,⟨?_,?_,full_third_rename r.2.2.2.property.2.1 _ _⟩,hP _ _ _ _ r.2.2.2.property.2.2⟩
  · intro i
    obtain ⟨t,rfl⟩ := r.2.1.val.surjective i
    obtain ⟨j,hj⟩ := hi t
    exact ⟨r.2.2.1.val j,(positive_cell _ _ _).mp hj⟩
  · intro j
    obtain ⟨t,rfl⟩ := r.2.2.1.val.surjective j
    obtain ⟨i,hi⟩ := hj t
    exact ⟨r.2.1.val i,(positive_cell _ _ _).mp hi⟩

theorem record_exists (hP : Stable P) (S : Fixed k P) : ∃ r : Record k P, actual r = S.val := by
  obtain ⟨p,q,hpq⟩ := canonical_exists (counts S.val)
  let m := fun i j => (⟨counts S.val (p i) (q j), Nat.lt_succ_of_le (by
    simpa [counts] using card_le_univ (cell S.val (p i) (q j)))⟩ : Fin (c+1))
  have hm : Admissible k (natMatrix m) := by
    change Admissible k (reindex (counts S.val) p q)
    refine ⟨hpq.1,?_,?_,?_⟩
    · rw [reindex_sum,counts_size]
      exact S.property.1
    · intro i
      obtain ⟨j,hj⟩ := S.property.2.1.1 (p i)
      obtain ⟨t,rfl⟩ := q.surjective j
      exact ⟨t,(positive_cell _ _ _).mpr hj⟩
    · intro j
      obtain ⟨i,hi⟩ := S.property.2.1.2.1 (q j)
      obtain ⟨t,rfl⟩ := p.surjective i
      exact ⟨t,(positive_cell _ _ _).mpr hi⟩
  let T : Labelled (natMatrix m) P := ⟨rename p.symm q.symm (Equiv.refl _) S.val,
    counts_inverse p q _,full_third_rename S.property.2.1.2.2 _ _,hP _ _ _ _ S.property.2.2⟩
  let r : Record k P := ⟨⟨m,hm⟩,⟨p,hpq.2.1⟩,⟨q,hpq.2.2⟩,T⟩
  exact ⟨r,rename_cancel _ _ _⟩

theorem fixed_card (k : ℕ) (hP : Stable P) :
    Fintype.card (Fixed k P) = ∑ d : Table a b c k,
      Fintype.card (Assignments (natMatrix d.val) P) := by
  let f : Record k P → Fixed k P := fun r => ⟨actual r,actual_fixed hP r⟩
  have hi : Function.Injective f := fun _ _ he => record_injective (congrArg Subtype.val he)
  have hs : Function.Surjective f := by
    intro S
    obtain ⟨r,hr⟩ := record_exists hP S
    exact ⟨r,Subtype.ext hr⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f ⟨hi, hs⟩), Fintype.card_sigma]

end
end Hamming.Cross
