module
public import Hamming.BoardCount
public import Hamming.TwoCount
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Action.Defs

@[expose] public section
namespace Hamming.Binary
open Finset
open scoped Classical
noncomputable section
variable {b c : ℕ}

def number (b c : ℕ) :=
  Fintype.card {S : Finset (Point 2 b c) // Equalizes S ∧ S.card = b*c}

private def off (n : ℕ) : Finset (Fin n × Fin n) :=
  (univ.image fun i : Fin n => (i,i))ᶜ

private theorem off_card (n : ℕ) : (off n).card = n*(n-1) := by
  rw [off, card_compl, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  simp [Nat.mul_sub]

private theorem pairs_card (b c : ℕ) :
    (pairs b c).card = b*(b-1)*(c*(c-1)) := by
  let perm : Pair b c → (Fin b × Fin b) × (Fin c × Fin c) :=
    fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2))
  have inj : Function.Injective perm := by
    rintro ⟨⟨_,_⟩,⟨_,_⟩⟩ ⟨⟨_,_⟩,⟨_,_⟩⟩ h
    simpa [perm,and_assoc,and_left_comm,and_comm] using h
  have h : (pairs b c).image perm = off b ×ˢ off c := by
    ext ⟨⟨i,k⟩,⟨j,l⟩⟩
    simp [perm, pairs, off, ne_eq, eq_comm]
  rw [← card_image_of_injective _ inj,h,card_product,off_card,off_card]

theorem frame_card {p : Pair b c} (hp : p ∈ pairs b c) :
    (fixed {p}).card = (2*b-3) + (2*c-3) := by
  obtain ⟨⟨i,j⟩,⟨k,l⟩⟩ := p
  have hi : i ≠ k := (mem_filter.mp hp).2.1
  have hj : j ≠ l := (mem_filter.mp hp).2.2
  let A : Finset (Fin b) := {i,k}
  let B : Finset (Fin c) := {j,l}
  let C : Finset (Cell b c) := {(i,j),(k,l)}
  have ca : A.card = 2 := by simp [A,hi]
  have cb : B.card = 2 := by simp [B,hj]
  have cc : C.card = 2 := by simp [C,hi]
  have hb := card_le_univ A
  have hc := card_le_univ B
  rw [ca,Fintype.card_fin] at hb
  rw [cb,Fintype.card_fin] at hc
  have h : fixed {((i,j),(k,l))} = C ∪ ((A ×ˢ Bᶜ) ∪ (Aᶜ ×ˢ B)) := by
    ext ⟨u,v⟩
    simp [fixed,asks,frame,A,B,C]
    grind
  have h1 : Disjoint C ((A ×ˢ Bᶜ) ∪ (Aᶜ ×ˢ B)) := by
    simp [Finset.disjoint_left,A,B,C]
  have h2 : Disjoint (A ×ˢ Bᶜ) (Aᶜ ×ˢ B) := by
    simp [Finset.disjoint_left]
    grind
  rw [h,card_union_of_disjoint h1,card_union_of_disjoint h2,card_product,card_product,
    card_compl,card_compl,Fintype.card_fin,Fintype.card_fin,ca,cb,cc]
  omega

theorem upper_number (b c : ℕ) : number b c ≤ 2^(b*c) := by
  rw [number,Fintype.card_subtype]
  have h : (univ.filter (fun S : Finset (Point 2 b c) => Equalizes S ∧ S.card = b*c)) ⊆
      univ.image (transversal (b := b) (c := c)) := by
    intro S hs
    obtain ⟨_,he,hk⟩ := mem_filter.mp hs
    obtain ⟨f,rfl⟩ := of_card_eq S he hk
    exact mem_image_of_mem _ (mem_univ f)
  simpa [Fintype.card_fun] using (card_le_card h).trans card_image_le

theorem union_bound (hb : 3 ≤ b) (hc : 3 ≤ c) :
    2^(b*c) ≤ number b c + b*(b-1)*(c*(c-1))*2^(b*c-((2*b-3)+(2*c-3))) := by
  let bad := (pairs b c).biUnion event
  have eg (f : Board b c) : f ∈ badᶜ ↔ ¬ ∃ u v, Forbidden f u v := by
    rw [mem_compl]
    apply not_congr
    unfold bad
    rw [mem_biUnion]
    constructor
    · rintro ⟨p,_,hf⟩
      exact ⟨_,_,(mem_filter.mp hf).2⟩
    · rintro ⟨u,v,h⟩
      exact ⟨(u,v),mem_filter.mpr ⟨mem_univ _,h.1,h.2.1⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have eg' : univ.filter (fun S : Finset (Point 2 b c) => Equalizes S ∧ S.card = b*c) =
      badᶜ.image transversal := by
    ext S
    simp only [mem_filter, mem_univ, true_and, large_bases hb hc, mem_image, eg]
    exact exists_congr fun f => and_comm.trans (and_congr_right fun _ => eq_comm)
  have h : bad.card ≤ ∑ _p ∈ pairs b c, 2^(b*c-((2*b-3)+(2*c-3))) := by
    refine card_biUnion_le.trans (sum_le_sum fun p hp => ?_)
    have h := event_card (singleton_subset_iff.mpr hp)
    rw [inf_singleton,frame_card hp] at h
    rw [h]
    split <;> simp
  rw [sum_const,smul_eq_mul,pairs_card] at h
  rw [number,Fintype.card_subtype,eg',card_image_of_injective _ transversal_injective,card_compl]
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  omega

private theorem rate {n : ℕ} (h : 3 ≤ n) :
    4*(n*(n-1)) ≤ 3*2^(2*n-3) ∧ (4 ≤ n → 8*(n*(n-1)) ≤ 3*2^(2*n-3)) := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have aux : (n+1)*((n+1)-1) ≤ 2*(n*(n-1)) := by
      rw [Nat.add_sub_cancel,Nat.mul_comm (n+1),Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [show 2*(n+1)-3 = (2*n-3)+2 by omega,pow_add]
    omega

theorem number_bounds (hb : 3 ≤ b) (hc : 3 ≤ c) :
    7*2^(b*c) ≤ 16*number b c ∧
    (4 ≤ b ∨ 4 ≤ c → 23*2^(b*c) ≤ 32*number b c) := by
  have d : (2*b-3)+(2*c-3) ≤ b*c := by
    have := Nat.mul_le_mul_left b (show 2 ≤ c by omega)
    have := Nat.mul_le_mul_left (c-2) (show 2 ≤ b by omega)
    rw [Nat.mul_comm (c-2) b, Nat.mul_sub, Nat.sub_mul, Nat.mul_comm c 2,Nat.mul_comm b 2] at this
    omega
  have aux (u v : ℕ) (hu : u*(b*(b-1)) ≤ 3*2^(2*b-3))
      (hv : v*(c*(c-1)) ≤ 3*2^(2*c-3)) :
      (u*v)*(b*(b-1)*(c*(c-1))*2^(b*c-((2*b-3)+(2*c-3)))) ≤ 9*2^(b*c) := by
    rw [← Nat.mul_assoc, Nat.mul_mul_mul_comm u v]
    have h := Nat.mul_le_mul hu hv
    rw [Nat.mul_mul_mul_comm 3 _ 3, ← pow_add] at h
    apply (Nat.mul_le_mul_right _ h).trans
    rw [Nat.mul_assoc,← pow_add,Nat.add_sub_of_le d]
  have low := union_bound hb hc
  constructor
  · have := aux 4 4 (rate hb).1 (rate hc).1
    omega
  · rintro (h|h)
    · have := aux 8 4 ((rate hb).2 h) (rate hc).1
      omega
    · have := aux 4 8 (rate hb).1 ((rate hc).2 h)
      omega

theorem board_growth (hb : 3 ≤ b) (hc : 2 ≤ c) : number b c < number b (c+1) := by
  have h := (number_bounds hb (show 3 ≤ c+1 by omega)).1
  rw [Nat.mul_succ,pow_add] at h
  have p : 8 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have := Nat.mul_le_mul_left (2^(b*c)) p
  have := upper_number b c
  have : 0 < 2^(b*c) := Nat.pow_pos (by decide)
  omega

theorem two_growth (hc : 2 ≤ c) :
    if c = 2 then number 2 c = number 2 (c+1)
    else number 2 c < number 2 (c+1) := by
  unfold number
  rw [two_count, two_count]
  by_cases small : c ≤ 4
  · rcases (show c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl|rfl|rfl <;> decide
  have h : 2*c < 2^c ∧ 2*c.choose 2 ≤ 2^c := by
    have base : 5 ≤ c := by omega
    clear small hc
    induction c, base using Nat.le_induction with
    | base => decide
    | succ c hc ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right,pow_succ, show Nat.succ 1 = 2 from rfl]
      omega
  rw [Nat.choose_succ_succ, Nat.choose_one_right,pow_succ, show Nat.succ 1 = 2 from rfl]
  split_ifs <;> omega

end
end Hamming.Binary
