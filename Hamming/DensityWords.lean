module
public import Hamming.DensityDef
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
namespace Hamming.Density

open Finset
open scoped Classical

/- For a pair-sum cap p and an individual cap u, choose the rows occupied
   by letter zero. Their number j forces a cap p−j on every other letter.
   The recursion counts words on arbitrary remaining sets of row indices. -/
def tabulate (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => 0 ^ n
  | a+1, n, u =>
    ((List.range (n+1)).map fun j =>
      n.choose j * if j ≤ u then tabulate p a (n-j) (min u (p-j)) else 0).sum

namespace Words

variable {R : Type} [Fintype R] [DecidableEq R] {a p u : ℕ}

private def freq (f : R → Fin a) (i : Fin a) :=
  (univ.filter fun t => i = f t).card

private def good (p u : ℕ) (f : R → Fin a) : Prop :=
  (∀ i, freq f i ≤ u) ∧ (∀ i j, i ≠ j → freq f i + freq f j ≤ p)

private def zeroes (f : R → Fin (a+1)) : Finset R :=
  univ.filter fun t => 0 = f t

private def insertZero (s : Finset R) (g : ↥(sᶜ) → Fin a) (t : R) : Fin (a+1) :=
  if h : t ∈ s then 0 else (g ⟨t,mem_compl.mpr h⟩).succ

private theorem zeroes_insertZero (s : Finset R) (g : ↥(sᶜ) → Fin a) :
    zeroes (insertZero s g) = s := by
  ext t
  rw [zeroes,mem_filter]
  simp only [mem_univ,true_and,insertZero]
  split <;> simp_all
  exact (Fin.succ_ne_zero _).symm

private theorem freq_insertZero (s : Finset R) (g : ↥(sᶜ) → Fin a) (i : Fin a) :
    freq (insertZero s g) i.succ = freq g i := by
  symm
  apply card_bij (fun t _ => t.val)
  · intro t ht
    have e := (mem_filter.mp ht).2
    simp [insertZero,mem_compl.mp t.property,e]
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro t ht
    have h := (mem_filter.mp ht).2
    by_cases e : t ∈ s
    · simp [insertZero,e] at h
    · simp [insertZero,e] at h
      exact ⟨⟨t,mem_compl.mpr e⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

private theorem good_insertZero (s : Finset R) (g : ↥(sᶜ) → Fin a)
    (hu : u ≤ p) (hs : s.card ≤ u) :
    good p u (insertZero s g) ↔ good p (min u (p-s.card)) g := by
  have e0 : freq (insertZero s g) 0 = s.card := congrArg card (zeroes_insertZero s g)
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro i
      have h := h₁ i.succ
      have h' := h₂ i.succ 0 (Fin.succ_ne_zero _)
      rw [freq_insertZero] at h
      rw [freq_insertZero,e0] at h'
      omega
    · intro i j h
      simpa only [freq_insertZero] using h₂ i.succ j.succ (by simpa using h)
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => rwa [e0]
      | succ i =>
        rw [freq_insertZero]
        exact (h₁ i).trans (min_le_left _ _)
    · intro i j h
      cases i using Fin.cases <;> cases j using Fin.cases
      · contradiction
      · rename_i j
        rw [freq_insertZero,e0]
        have := h₁ j
        omega
      · rename_i i
        rw [freq_insertZero,e0]
        have := h₁ i
        omega
      · rw [freq_insertZero,freq_insertZero]
        exact h₂ _ _ (fun e => h (congrArg Fin.succ e))

private theorem fiber (s : Finset R) (a : ℕ) (hu : u ≤ p) :
    ((univ.filter (good (R := R) (a := a+1) p u)).filter (fun f => zeroes f = s)).card =
      if s.card ≤ u then (univ.filter (good (R := ↥(sᶜ)) (a := a) p (min u (p-s.card)))).card
      else 0 := by
  split
  · next hs =>
    symm
    refine card_bij (fun g _ => insertZero s g) ?_ ?_ ?_
    · intro g hg
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(good_insertZero s g hu hs).mpr
        (mem_filter.mp hg).2⟩, zeroes_insertZero s g⟩
    · intro f _ g _ h
      funext t
      simpa only [insertZero,dite_eq_right (mem_compl.mp t.property),Fin.succ_inj] using congrFun h t.val
    · intro f hf
      obtain ⟨hf,he⟩ := mem_filter.mp hf
      have hzero (t : R) : 0 = f t ↔ t ∈ s := by
        rw [← he]
        simp [zeroes]
      have hne (t : ↥(sᶜ)) : f t ≠ 0 :=
        fun e => mem_compl.mp t.property ((hzero _).mp e.symm)
      let g (t : ↥(sᶜ)) := (f t).pred (hne t)
      have e : insertZero s g = f := by
        funext t
        unfold insertZero
        split
        · next ht => exact (hzero t).mpr ht
        · exact Fin.succ_pred _ _
      refine ⟨g,mem_filter.mpr ⟨mem_univ _,(good_insertZero s g hu hs).mp ?_⟩,e⟩
      rw [e]
      exact (mem_filter.mp hf).2
  · next hs =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro f hf
    obtain ⟨hf,e⟩ := mem_filter.mp hf
    exact hs (e ▸ (show (zeroes f).card ≤ u from (mem_filter.mp hf).2.1 0))

private theorem by_size (R : Type) [Fintype R] [DecidableEq R] (h : ℕ → ℕ) :
    (∑ s : Finset R, h s.card) =
    ((List.range (Fintype.card R + 1)).map (fun j => (Fintype.card R).choose j * h j)).sum := by
  have ok : ∀ s ∈ (univ : Finset (Finset R)), s.card ∈ (List.range (Fintype.card R + 1)).toFinset := by
    intro s _
    simpa using Nat.lt_succ_of_le (card_le_univ s)
  rw [← List.sum_toFinset _ List.nodup_range,
      ← sum_fiberwise_of_maps_to (g := Finset.card) ok]
  refine sum_congr rfl fun j _ => ?_
  have t : (univ.filter fun s : Finset R => s.card = j) = powersetCard j univ := by
    ext
    simp
  calc
    _ = ∑ _s ∈ univ.filter (fun s : Finset R => s.card = j), h j :=
      sum_congr rfl fun s hs => congrArg h (mem_filter.mp hs).2
    _ = _ := by rw [sum_const, t, card_powersetCard,card_univ,Nat.nsmul_eq_mul]

private theorem count (R : Type) [Fintype R] [DecidableEq R] (a u : ℕ) (hu : u ≤ p) :
    (univ.filter (good (R := R) (a := a) p u)).card = tabulate p a (Fintype.card R) u := by
  induction a generalizing R u with
  | zero =>
    have t (f : R → Fin 0) : good p u f :=
      ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    rw [filter_true_of_mem (fun f _ => t f),card_univ,Fintype.card_fun,Fintype.card_fin,tabulate]
  | succ a ih =>
    rw [card_eq_sum_card_fiberwise (t := univ) (f := zeroes) (fun _ _ => mem_univ _), tabulate]
    let h := fun j : ℕ => if j ≤ u then tabulate p a (Fintype.card R-j) (min u (p-j)) else 0
    refine Eq.trans ?_ (by_size R h)
    apply sum_congr rfl
    intro s _
    rw [fiber s a hu,ih _ _ ((min_le_left _ _).trans hu),Fintype.card_coe,card_compl]

end Words

theorem words_eq {a : ℕ} (ha : 2 ≤ a) (k : ℕ) :
    words a k = tabulate (k-6+1) a k (k-6+1) := by
  have eq (f : Fin k → Fin a) : Fits f ↔ Words.good (k-6+1) (k-6+1) f := by
    refine ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
    intro i
    let x : Fin a := ⟨0,by omega⟩
    let y : Fin a := ⟨1,by omega⟩
    have ne : x ≠ y := by simp [x,y]
    have : ∃ j, i ≠ j := by
      by_cases hi : i = x
      · exact ⟨y,hi ▸ ne⟩
      · exact ⟨x,hi⟩
    obtain ⟨j, hij⟩ := this
    exact Nat.le_trans (Nat.le_add_right _ _) (h i j hij)
  have e : (univ.filter (Fits (k := k) (a := a))) =
      univ.filter (Words.good (a := a) (R := Fin k) (k-6+1) (k-6+1)) :=
    filter_congr fun f _ => eq f
  rw [words,Fintype.card_subtype, e,Words.count _ _ _ le_rfl,Fintype.card_fin]

theorem words3 : words 3 7 = 0 := by
  rw [words_eq (by decide)]
  decide +kernel

theorem words4 : words 4 8 = 0 := by
  rw [words_eq (by decide)]
  decide +kernel

theorem words5 : words 5 9 = 113400 := by
  rw [words_eq (by decide)]
  decide +kernel

theorem words6 : words 6 9 = 1587600 := by
  rw [words_eq (by decide)]
  decide +kernel

theorem fits_iff {a : ℕ} (ha : 7 ≤ a) (f : Fin 7 → Fin a) :
    Fits f ↔ Function.Injective f := by
  let A (x : Fin a) := univ.filter (fun t => x = f t)
  change (∀ x y : Fin a, x ≠ y → (A x).card + (A y).card ≤ 2) ↔ _
  constructor
  · intro hf t u htu
    by_contra h
    have h₂ : 1 < (A (f t)).card :=
      one_lt_card.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩,
        u,mem_filter.mpr ⟨mem_univ _,htu⟩,h⟩
    have eq (v : Fin 7) : f t = f v := by
      by_contra hne
      have hv : 0 < (A (f v)).card := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
      have := hf _ _ hne
      omega
    have h₇ : (A (f t)).card = 7 := by
      unfold A
      rw [filter_true_of_mem (fun v _ => eq v),card_univ,Fintype.card_fin]
    let x : Fin a := ⟨0,by omega⟩
    let y : Fin a := ⟨1,by omega⟩
    have ne : x ≠ y := by simp [x,y]
    by_cases he : f t = x
    · have := hf (f t) y (by rwa [he])
      omega
    · have := hf _ _ he
      omega
  · intro hi x y _
    have one (i : Fin a) : (A i).card ≤ 1 := by
      refine card_le_one.mpr fun t ht u hu => hi ?_
      exact (mem_filter.mp ht).2.symm.trans (mem_filter.mp hu).2
    exact Nat.add_le_add (one x) (one y)

end Hamming.Density
