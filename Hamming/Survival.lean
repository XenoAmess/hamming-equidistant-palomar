module
public import Hamming.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
namespace Hamming.Survival

open Finset
open scoped Classical
noncomputable section

variable {a b c n k d : ℕ}

/-- The third-coordinate support. -/
def support (S : Finset (Point a b n)) : Finset (Fin n) :=
  S.image fun x => x.2.2

def family (a b n k : ℕ) : Finset (Finset (Point a b n)) :=
  univ.filter fun S => Equalizes S ∧ S.card = k

def avoiding (a b k : ℕ) (U : Finset (Fin n)) : Finset (Finset (Point a b n)) :=
  (family a b n k).filter fun S => U ⊆ (support S)ᶜ

def relabel (f : Fin c → Fin n) (x : Point a b c) : Point a b n :=
  (x.1, x.2.1, f x.2.2)

/-- Equalizers in the old product which remain equalizers after adding d letters. -/
def surviving (a b c k d : ℕ) : Finset (Finset (Point a b c)) :=
  (family a b c k).filter fun S => Equalizes (S.image (relabel (Fin.castAdd d)))

@[simp] theorem mem_family (S : Finset (Point a b n)) :
    S ∈ family a b n k ↔ Equalizes S ∧ S.card = k := by simp [family]

theorem relabel_injective {f : Fin c → Fin n} (hf : Function.Injective f) :
    Function.Injective (relabel (a := a) (b := b) f) := by
  intro x y h
  simpa only [relabel, Prod.ext_iff, hf.eq_iff] using h

theorem dist_relabel {f : Fin c → Fin n} (hf : Function.Injective f) (x y : Point a b c) :
    dist (relabel f x) (relabel f y) = dist x y := by
  simp only [dist, relabel, hf.eq_iff]
  rfl

theorem restrict {f : Fin c → Fin n} (hf : Function.Injective f)
    {S : Finset (Point a b c)} (he : Equalizes (S.image (relabel f))) : Equalizes S := by
  have out (x) (hx : x ∉ S) : relabel f x ∉ S.image (relabel f) := by
    intro h
    obtain ⟨y, hy, e⟩ := mem_image.mp h
    exact hx (relabel_injective hf e ▸ hy)
  intro x hx y hy ne
  obtain ⟨w,hw,e⟩ := he _ (out _ hx) _ (out _ hy) (fun h => ne (relabel_injective hf h))
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  rw [dist_relabel hf, dist_relabel hf] at e
  exact ⟨z,hz,e⟩

theorem permute (σ : Equiv.Perm (Fin n)) {S : Finset (Point a b n)} (he : Equalizes S) :
    Equalizes (S.image (relabel σ)) := by
  have onto (x : Point a b n) : ∃ y, relabel σ y = x := by
    exact ⟨(x.1,x.2.1,σ.symm x.2.2), by simp [relabel]⟩
  intro x hx y hy ne
  obtain ⟨u,rfl⟩ := onto x
  obtain ⟨v,rfl⟩ := onto y
  obtain ⟨z,hz,e⟩ := he u (fun h => hx (mem_image_of_mem _ h))
    v (fun h => hy (mem_image_of_mem _ h)) (fun h => ne (by rw [h]))
  exact ⟨_, mem_image_of_mem _ hz, by rw [dist_relabel σ.injective, dist_relabel σ.injective, e]⟩

/-- Extend bijections on the two marked sets and on their complements. -/
theorem match_letters (U V : Finset (Fin n)) (h : U.card = V.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, σ i ∈ V ↔ i ∈ U := by
  let e := U.equivOfCardEq (t := V) h
  let f : {i // i ∉ U} ≃ {i // i ∉ V} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_coe, h])
  let σ := ((Equiv.sumCompl (· ∈ U)).symm.trans (Equiv.sumCongr e f)).trans
    (Equiv.sumCompl (· ∈ V))
  refine ⟨σ, ?_⟩
  intro i
  by_cases hi : i ∈ U
  · have e' : σ i = (e ⟨i,hi⟩).val := by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hi]
    rw [e']
    exact iff_of_true (e _).property hi
  · have f' : σ i = (f ⟨i,hi⟩).val := by
      simp [σ, Equiv.sumCompl_symm_apply_of_neg hi]
    rw [f']
    exact iff_of_false (f _).property hi

theorem avoids_iff (S : Finset (Point a b n)) (U : Finset (Fin n)) :
    U ⊆ (support S)ᶜ ↔ ∀ x ∈ S, x.2.2 ∉ U := by
  constructor
  · intro hs x hx hu
    exact mem_compl.mp (hs hu) (mem_image_of_mem _ hx)
  · intro hs i hi
    rw [mem_compl, support, mem_image]
    rintro ⟨x,hx,rfl⟩
    exact hs x hx hi

theorem uniform_le (a b k : ℕ) (U V : Finset (Fin n)) (h : U.card = V.card) :
    (avoiding a b k U).card ≤ (avoiding a b k V).card := by
  obtain ⟨σ,hσ⟩ := match_letters U V h
  have inj := relabel_injective (a := a) (b := b) σ.injective
  apply card_le_card_of_injOn (image (relabel σ)) _ (image_injective inj).injOn
  intro S hS
  obtain ⟨he,hu⟩ := mem_filter.mp hS
  obtain ⟨he,hk⟩ := (mem_family _).mp he
  refine mem_filter.mpr ⟨(mem_family _).mpr ⟨permute σ he,
    (card_image_of_injective S inj).trans hk⟩, (avoids_iff _ _).mpr ?_⟩
  intro y hy hV
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact (avoids_iff _ _).mp hu x hx ((hσ _).mp hV)

theorem uniform (a b k : ℕ) (U V : Finset (Fin n)) (h : U.card = V.card) :
    (avoiding a b k U).card = (avoiding a b k V).card :=
  le_antisymm (uniform_le a b k U V h) (uniform_le a b k V U h.symm)

/-- Count pairs of an equalizer S and a d-element set of unused final letters. -/
theorem double_count (a b k : ℕ) (U : Finset (Fin n)) (h : U.card = d) :
    (avoiding a b k U).card * n.choose d =
      ∑ S ∈ family a b n k, (n - (support S).card).choose d := by
  let P := powersetCard d (univ : Finset (Fin n))
  have hp : P.card = n.choose d := by simp [P]
  have marked (S : Finset (Point a b n)) :
      P.filter (fun V => V ⊆ (support S)ᶜ) = powersetCard d (support S)ᶜ := by
    ext V
    simp [P, and_comm]
  calc
    _ = ∑ _ ∈ P, (avoiding a b k U).card := by
      rw [sum_const, Nat.nsmul_eq_mul, hp, Nat.mul_comm]
    _ = ∑ V ∈ P, (avoiding a b k V).card := by
      refine sum_congr rfl fun V hV => uniform _ _ _ U V ?_
      exact h.trans (mem_powersetCard.mp hV).2.symm
    _ = ∑ S ∈ family a b n k, (P.filter (fun V => V ⊆ (support S)ᶜ)).card := by
      simp only [avoiding, card_filter]
      exact sum_comm
    _ = _ := by
      simp only [marked, card_powersetCard, card_compl, Fintype.card_fin]

/-- Newly introduced letters, with the old letters embedded as the initial interval. -/
def added (c d : ℕ) : Finset (Fin (c+d)) :=
  (univ.image (Fin.castAdd d : Fin c → Fin (c+d)))ᶜ

theorem card_added (c d : ℕ) : (added c d).card = d := by
  rw [added, card_compl, card_image_of_injective _ (Fin.castAdd_injective c d)]
  simp

theorem added_one (c : ℕ) : added c 1 = {Fin.last c} := by
  symm
  apply eq_of_subset_of_card_le
  · rw [singleton_subset_iff, added, mem_compl, mem_image]
    rintro ⟨x,_,hx⟩
    exact Fin.castSucc_ne_last x hx
  · rw [card_added, card_singleton]

/-- Restriction and the canonical embedding identify the two survivor families. -/
theorem surviving_image (a b c k d : ℕ) :
    (surviving a b c k d).image (image (relabel (Fin.castAdd d))) =
      avoiding a b k (added c d) := by
  let f : Point a b c → Point a b (c+d) := relabel (Fin.castAdd d)
  have inj : Function.Injective f := relabel_injective (Fin.castAdd_injective c d)
  ext T
  rw [mem_image, avoiding, mem_filter, mem_family, avoids_iff]
  constructor
  · rintro ⟨S,hS,rfl⟩
    obtain ⟨hs,he⟩ := mem_filter.mp hS
    refine ⟨⟨he,(card_image_of_injective _ inj).trans ((mem_family _).mp hs).2⟩, ?_⟩
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact fun h => mem_compl.mp h (mem_image_of_mem _ (mem_univ y.2.2))
  · rintro ⟨⟨he,hk⟩,ht⟩
    let S := univ.filter fun x => f x ∈ T
    have eq : S.image f = T := by
      ext y
      rw [mem_image]
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact (mem_filter.mp hx).2
      · intro hy
        have hh := ht y hy
        rw [added, mem_compl, not_not, mem_image] at hh
        obtain ⟨z,_,hz⟩ := hh
        let x : Point a b c := (y.1,y.2.1,z)
        have hxy : f x = y := by simp [f, relabel, x, hz]
        exact ⟨x, mem_filter.mpr ⟨mem_univ _, by rw [hxy]; exact hy⟩, hxy⟩
    rw [← eq] at he hk
    rw [card_image_of_injective _ inj] at hk
    exact ⟨S,mem_filter.mpr ⟨(mem_family _).mpr
      ⟨restrict (Fin.castAdd_injective c d) he, hk⟩, he⟩,eq⟩

theorem surviving_card (a b c k d : ℕ) :
    (surviving a b c k d).card = (avoiding a b k (added c d)).card := by
  rw [← surviving_image, card_image_of_injective _
    (image_injective (relabel_injective (Fin.castAdd_injective c d)))]

/-- Exact survival identity when d new letters are added to the last alphabet. -/
theorem survival_choose (a b c k d : ℕ) :
    (surviving a b c k d).card * (c+d).choose d =
      ∑ S ∈ family a b (c+d) k, (c+d - (support S).card).choose d := by
  rw [surviving_card]
  exact double_count a b k _ (card_added c d)

/-- Single-step survival, with each large-product equalizer weighted by its
number of unused final letters. -/
theorem survival_one (a b c k : ℕ) :
    (surviving a b c k 1).card * (c+1) =
      ∑ S ∈ family a b (c+1) k, (c+1 - (support S).card) := by
  simpa only [Nat.choose_one_right] using survival_choose a b c k 1

end
end Hamming.Survival
