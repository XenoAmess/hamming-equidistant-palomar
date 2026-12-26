module
public import Hamming.Binary
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion

@[expose] public section
namespace Hamming.Binary
open Finset
open scoped Classical
noncomputable section
variable {b c : ℕ}

abbrev Pair (b c : ℕ) := Cell b c × Cell b c

def pairs (b c : ℕ) : Finset (Pair b c) :=
  univ.filter fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2

def event (p : Pair b c) : Finset (Board b c) :=
  univ.filter fun f => Forbidden f p.1 p.2

def asks (J : Finset (Pair b c)) (w : Cell b c) (z : Fin 2) : Prop :=
  ∃ p ∈ J, (z = 0 ∧ (w = p.1 ∨ frame p.2 p.1 w)) ∨
           (z = 1 ∧ (w = p.2 ∨ frame p.1 p.2 w))

def fixed (J : Finset (Pair b c)) := univ.filter fun w => ∃ z, asks J w z

def Consistent (J : Finset (Pair b c)) :=
  ∀ w z t, asks J w z → asks J w t → z = t

theorem prescribed {J : Finset (Pair b c)} (hJ : J ⊆ pairs b c) (f : Board b c) :
    f ∈ J.inf event ↔ ∀ w z, asks J w z → f w = z := by
  constructor
  · rintro h w z ⟨p,hp,hz⟩
    have hf : f ∈ event p := (inf_le hp : J.inf event ≤ event p) h
    obtain ⟨_,_,h0,h1,a,d⟩ := (mem_filter.mp hf).2
    rcases hz with ⟨rfl,rfl|hf⟩ | ⟨rfl,rfl|hf⟩
    · exact h0
    · exact d w hf
    · exact h1
    · exact a w hf
  · intro h
    apply singleton_subset_iff.mp
    apply Finset.le_inf
    intro p hp
    apply singleton_subset_iff.mpr
    apply mem_filter.mpr
    obtain ⟨hi,hj⟩ := (mem_filter.mp (hJ hp)).2
    exact ⟨mem_univ _,hi,hj,
      h _ _ ⟨p,hp,.inl ⟨rfl,.inl rfl⟩⟩, h _ _ ⟨p,hp,.inr ⟨rfl,.inl rfl⟩⟩,
      fun w hw => h _ _ ⟨p,hp,.inr ⟨rfl,.inr hw⟩⟩,
      fun w hw => h _ _ ⟨p,hp,.inl ⟨rfl,.inr hw⟩⟩⟩

theorem event_card {J : Finset (Pair b c)} (hJ : J ⊆ pairs b c) :
    (J.inf event).card = if Consistent J then 2^(b*c - (fixed J).card) else 0 := by
  split
  · next hc =>
    have n : ((fixed J)ᶜ).powerset.card = 2^(b*c - (fixed J).card) := by
      rw [card_powerset, card_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [← n]
    let code (f : Board b c) := (fixed J)ᶜ.filter fun w => f w = 1
    apply card_bij (fun f _ => code f)
    · exact fun _ _ => mem_powerset.mpr (filter_subset _ _)
    · intro f hf g hg e
      funext w
      by_cases hw : w ∈ fixed J
      · obtain ⟨z,hz⟩ := (mem_filter.mp hw).2
        exact ((prescribed hJ _).mp hf w z hz).trans ((prescribed hJ _).mp hg w z hz).symm
      · have h : w ∈ code f ↔ w ∈ code g := by rw [e]
        simp only [code, mem_filter, mem_compl, hw, not_false_eq_true, true_and] at h
        omega
    · intro s hs
      have sub := mem_powerset.mp hs
      let f : Board b c := fun w => if asks J w 1 ∨ w ∈ s then 1 else 0
      have hf : f ∈ J.inf event := by
        apply (prescribed hJ _).mpr
        intro w z hz
        have nw : w ∉ s := fun h => (mem_compl.mp (sub h)) (mem_filter.mpr ⟨mem_univ _,z,hz⟩)
        unfold f
        split
        · next e => exact hc w _ _ (e.resolve_right nw) hz
        · next e =>
          rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl
          · rfl
          · exact False.elim (e (.inl hz))
      refine ⟨f, hf, ?_⟩
      ext w
      by_cases hw : w ∈ s
      · simp [code,f,hw,sub hw]
      · simp only [code,mem_filter,mem_compl,hw,iff_false]
        rintro ⟨nf,h⟩
        have no : ¬asks J w 1 := fun p => nf (mem_filter.mpr ⟨mem_univ _,1,p⟩)
        simp [f,no,hw] at h
  · next bad =>
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro f hf
    have h := (prescribed hJ f).mp hf
    exact bad fun w z t hz ht => (h w z hz).symm.trans (h w t ht)

theorem board_count (hb : 3 ≤ b) (hc : 3 ≤ c) :
    (Fintype.card {S : Finset (Point 2 b c) // Equalizes S ∧ S.card = b*c} : ℤ) =
      ∑ J ∈ (pairs b c).powerset, (-1 : ℤ)^J.card *
        (if Consistent J then (2 : ℤ)^(b*c - (fixed J).card) else 0) := by
  let good := (pairs b c).inf fun p => (event p)ᶜ
  have eg (f : Board b c) : f ∈ good ↔ ¬ ∃ u v, Forbidden f u v := by
    unfold good
    rw [← Finset.compl_sup, sup_eq_biUnion, mem_compl, mem_biUnion]
    apply not_congr
    constructor
    · rintro ⟨p,_,hf⟩
      exact ⟨_,_,(mem_filter.mp hf).2⟩
    · rintro ⟨u,v,h⟩
      exact ⟨(u,v),mem_filter.mpr ⟨mem_univ _,h.1,h.2.1⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have eg' : univ.filter (fun S : Finset (Point 2 b c) => Equalizes S ∧ S.card = b*c) =
      good.image transversal := by
    ext S
    simp only [mem_filter, mem_univ, true_and, large_bases hb hc, mem_image, eg]
    exact exists_congr fun f => and_comm.trans (and_congr_right fun _ => eq_comm)
  rw [Fintype.card_subtype, eg', card_image_of_injective _ transversal_injective]
  refine (inclusion_exclusion_card_inf_compl (pairs b c) event).trans ?_
  apply sum_congr rfl
  intro J hj
  rw [event_card (mem_powerset.mp hj)]
  split <;> simp

end
end Hamming.Binary
