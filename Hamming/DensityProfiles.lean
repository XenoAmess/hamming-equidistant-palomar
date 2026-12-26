module
public import Hamming.DensityWords
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
/-! The positive letter multiplicities in the density computation for five and six letters. -/
namespace Hamming.Density

open Finset

variable {a : ℕ}

def occurrences (f : Fin 9 → Fin a) (i : Fin a) :=
  (univ.filter fun t => i = f t).card

def letters (f : Fin 9 → Fin a) (m : ℕ) :=
  univ.filter fun i => occurrences f i = m

def profile (f : Fin 9 → Fin a) (p q : ℕ) :=
  (∀ i, occurrences f i ≤ 2) ∧ (letters f 2).card = p ∧ (letters f 1).card = q

theorem occurrences_total (f : Fin 9 → Fin a) : ∑ i, occurrences f i = 9 := by
  have he := card_eq_sum_card_fiberwise (f:=f) (s:=univ) (t:=univ) (fun _ _ => mem_univ _)
  simpa [occurrences,eq_comm] using he.symm

theorem at_most_two (ha : 5 ≤ a) (hb : a ≤ 6) (f : Fin 9 → Fin a)
    (hf : Fits f) (i : Fin a) : occurrences f i ≤ 2 := by
  change ∀ i j, i ≠ j → occurrences f i + occurrences f j ≤ 4 at hf
  have n : (univ.erase i).card = a - 1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (univ.erase i).card by omega)
  have hi := hf _ _ (mem_erase.mp hj).1.symm
  have bound := sum_le_card_nsmul (univ.erase i) (occurrences f) (4 - occurrences f i)
    (fun j hj => by
      have := hf _ _ (mem_erase.mp hj).1.symm
      omega)
  rw [Nat.nsmul_eq_mul,n] at bound
  have m := Nat.mul_le_mul_right (4 - occurrences f i) (show a - 1 ≤ 5 by omega)
  have tot : occurrences f i + (univ.erase i).sum (occurrences f) = 9 :=
    (add_sum_erase univ (occurrences f) (mem_univ i)).trans (occurrences_total f)
  omega

private theorem profiles_of_fits (ha : 5 ≤ a) (hb : a ≤ 6) (f : Fin 9 → Fin a)
    (hf : Fits f) : profile f 4 1 ∨ (a = 6 ∧ profile f 3 3) := by
  have small := at_most_two ha hb f hf
  have bound : (letters f 2).card + (letters f 1).card ≤ a := by
    have dis : Disjoint (letters f 2) (letters f 1) := by
      refine disjoint_left.mpr fun i hi hj => ?_
      have h₂ : occurrences f i = 2 := (mem_filter.mp hi).2
      have h₁ : occurrences f i = 1 := (mem_filter.mp hj).2
      omega
    rw [← card_union_of_disjoint dis]
    simpa using card_le_univ (letters f 2 ∪ letters f 1)
  have tot : 2 * (letters f 2).card + (letters f 1).card = 9 := by
    rw [← occurrences_total f,Nat.two_mul]
    simp only [letters,card_eq_sum_ones,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have := small i
    split <;> split <;> omega
  by_cases h : (letters f 2).card = 4
  · exact .inl ⟨small,h,by omega⟩
  · exact .inr ⟨by omega,small,by omega,by omega⟩

theorem profiles (ha : 5 ≤ a) (hb : a ≤ 6) (f : Fin 9 → Fin a) :
    Fits f ↔ profile f 4 1 ∨ (a = 6 ∧ profile f 3 3) := by
  refine ⟨profiles_of_fits ha hb f,?_⟩
  intro hp i j _
  have small : ∀ i, occurrences f i ≤ 2 := hp.elim (fun h => h.1) (fun h => h.2.1)
  change occurrences f i + occurrences f j ≤ 2+2
  exact Nat.add_le_add (small i) (small j)

/-- Choose the letters used twice and then the disjoint set of letters used once. -/
def assignments (a p q : ℕ) : Finset ((_s : Finset (Fin a)) × Finset (Fin a)) :=
  (powersetCard p univ).sigma fun s => powersetCard q sᶜ

theorem assignment_count (a p q : ℕ) :
    (assignments a p q).card = a.choose p * (a-p).choose q := by
  rw [assignments,card_sigma]
  have eq : ∀ s ∈ powersetCard p (univ : Finset (Fin a)),
      (powersetCard q sᶜ).card = (a-p).choose q := by
    intro s hs
    rw [card_powersetCard,card_compl,Fintype.card_fin,(mem_powersetCard.mp hs).2]
  rw [sum_congr rfl eq,sum_const,card_powersetCard,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]

variable {p q : ℕ}

theorem profile_iff (f : Fin 9 → Fin a) :
    profile f p q ↔ (∀ i, occurrences f i ≤ 2) ∧
      ⟨letters f 2,letters f 1⟩ ∈ assignments a p q := by
  have dis : letters f 1 ⊆ (letters f 2)ᶜ := by
    intro i hi
    apply mem_compl.mpr
    intro hj
    have h₂ : occurrences f i = 2 := (mem_filter.mp hj).2
    have h₁ : occurrences f i = 1 := (mem_filter.mp hi).2
    omega
  simp [profile,assignments,mem_sigma,mem_powersetCard,dis]

theorem assignment_counts :
    (assignments 5 4 1).card = 5 ∧ (assignments 6 4 1).card = 30 ∧
    (assignments 6 3 3).card = 20 := by
  simp only [assignment_count]
  decide

theorem profile_totals :
    words 5 9 = (assignments 5 4 1).card * (Nat.factorial 9 / 2^4) ∧
    words 6 9 = (assignments 6 4 1).card * (Nat.factorial 9 / 2^4) +
      (assignments 6 3 3).card * (Nat.factorial 9 / 2^3) := by
  rw [words5,words6,assignment_count,assignment_count,assignment_count]
  decide

theorem assignments_realized {s t : Finset (Fin a)} (htot : 2*p+q=9)
    (h : ⟨s,t⟩ ∈ assignments a p q) :
    ∃ f : Fin 9 → Fin a, profile f p q ∧ letters f 2 = s ∧ letters f 1 = t := by
  simp only [assignments,mem_sigma,mem_powersetCard] at h
  obtain ⟨⟨_,hs⟩,⟨dis,ht⟩⟩ := h
  let n (i : Fin a) := (if i ∈ s then 2 else 0) + (if i ∈ t then 1 else 0)
  have tot : Fintype.card ((i : Fin a) × Fin (n i)) = Fintype.card (Fin 9) := by
    simp only [Fintype.card_sigma,Fintype.card_fin,n,sum_add_distrib,← sum_filter]
    simp [sum_const,hs,ht]
    omega
  let e := Fintype.equivOfCardEq tot
  let f (r : Fin 9) := (e.symm r).1
  have counts (i : Fin a) : occurrences f i = n i := by
    have eq : (univ : Finset (Fin (n i))).card = occurrences f i := by
      refine card_bij (fun j _ => e ⟨i,j⟩) ?_ ?_ ?_
      · intro j _
        simp [f]
      · intro j _ k _ he
        exact eq_of_heq (Sigma.mk.inj (e.injective he)).2
      · intro r hr
        have hi : i = (e.symm r).1 := (mem_filter.mp hr).2
        subst i
        exact ⟨(e.symm r).2,mem_univ _,e.apply_symm_apply r⟩
    simpa using eq.symm
  have each (i : Fin a) : occurrences f i ≤ 2 ∧
      (occurrences f i = 2 ↔ i ∈ s) ∧ (occurrences f i = 1 ↔ i ∈ t) := by
    by_cases hi : i ∈ t
    · simp [counts,n,hi,mem_compl.mp (dis hi)]
    · by_cases hj : i ∈ s <;> simp [counts,n,hi,hj]
  have twice : letters f 2 = s := by ext i; simpa [letters] using (each i).2.1
  have once : letters f 1 = t := by ext i; simpa [letters] using (each i).2.2
  exact ⟨f,⟨fun i => (each i).1,twice ▸ hs,once ▸ ht⟩,twice,once⟩

end Hamming.Density
