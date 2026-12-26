module
public import Hamming.Placement
public import Hamming.Realize.Data
public import Hamming.Survival

@[expose] public section
/-! The seven-row template of support (3,3,4) and its obstruction in (3,3,5). -/
namespace Hamming.Special

open Finset Boxes

def family (i j : Fin 3) (h : Fin 4) : Finset (Point 3 3 4) :=
  univ.filter fun x =>
    (x.1 = i ∧ x.2.1 = j ∧ x.2.2 ≠ h) ∨
    (x.1 ≠ i ∧ x.2.1 ≠ j ∧ x.2.2 = h)

def examples : Finset (Finset (Point 3 3 4)) :=
  univ.image fun p : Point 3 3 4 => family p.1 p.2.1 p.2.2

variable (i j : Fin 3) (h : Fin 4)

theorem mem_family (x : Point 3 3 4) :
    x ∈ family i j h ↔
      (x.1 = i ∧ x.2.1 = j ∧ x.2.2 ≠ h) ∨
      (x.1 ≠ i ∧ x.2.1 ≠ j ∧ x.2.2 = h) := by simp [family]

theorem family_injective :
    Function.Injective (fun p : Point 3 3 4 => family p.1 p.2.1 p.2.2) := by
  rintro ⟨i,j,h⟩ ⟨u,v,g⟩ he
  change family i j h = family u v g at he
  obtain ⟨t,ht,hg⟩ := (show ∀ h g : Fin 4, ∃ t, t ≠ h ∧ t ≠ g by decide) h g
  have ht' : (i,j,t) ∈ family i j h := (mem_family ..).mpr (.inl ⟨rfl,rfl,ht⟩)
  rw [he,mem_family] at ht'
  rcases ht' with ⟨rfl,rfl,_⟩ | ⟨_,_,e⟩
  · have eq : h = g := by
      by_contra ne
      have ht'' : (i,j,h) ∈ family i j g := (mem_family ..).mpr (.inl ⟨rfl,rfl,ne⟩)
      simp [← he,mem_family] at ht''
    rw [eq]
  · exact (hg e).elim

theorem card_examples : examples.card = 36 := by
  rw [examples,card_image_of_injective _ family_injective,card_univ]
  simp [Point]

set_option maxRecDepth 12000 in
theorem unique_template :
    Realize.table.filter (fun e => e.support == (3,3,4) && e.rows.length == 7) =
      [Realize.e59] := by decide +kernel

theorem canonical : (family 0 0 3).image encode = Flags.t59.toFinset := by decide +kernel

def rename (a b : Equiv.Perm (Fin 3)) (c : Equiv.Perm (Fin 4)) :
    Equiv.Perm (Point 3 3 4) := a.prodCongr (b.prodCongr c)

theorem rename_dist (a b : Equiv.Perm (Fin 3)) (c : Equiv.Perm (Fin 4))
    (x y : Point 3 3 4) :
    dist (rename a b c x) (rename a b c y) = dist x y := by
  simp [dist,rename]

theorem rename_family (a b : Equiv.Perm (Fin 3)) (c : Equiv.Perm (Fin 4)) :
    (family i j h).image (rename a b c) = family (a i) (b j) (c h) := by
  ext x
  obtain ⟨y,rfl⟩ := (rename a b c).surjective x
  simp only [mem_image, (rename a b c).apply_eq_iff_eq, exists_eq_right]
  simp [mem_family,rename]

def normalize : Equiv.Perm (Point 3 3 4) :=
  rename (Equiv.swap i 0) (Equiv.swap j 0) (Equiv.swap h 3)

theorem encoded :
    (family i j h).image (encode ∘ normalize i j h) = Flags.t59.toFinset := by
  rw [← image_image,normalize,rename_family]
  simpa using canonical

theorem is_basis : Equalizes (family i j h) ∧ (family i j h).card = 7 ∧
    ∀ S : Finset (Point 3 3 4), Equalizes S → (family i j h).card ≤ S.card := by
  have hc : (family i j h).card = 7 := by
    rw [← card_image_of_injective (family i j h)
      (encode_inj.comp (normalize i j h).injective),encoded]
    decide +kernel
  refine ⟨(placed _ _ (rename_dist _ _ _) (encoded i j h) (by decide)).mpr
    Flags.flag59_0,hc,?_⟩
  rw [hc]
  exact (dimension (a:=3) (b:=3) (c:=4) (by decide) (by decide) (by decide)).2

def transpose : Equiv.Perm (Point 3 3 4) where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem transpose_family : (family i j h).image transpose = family j i h := by
  ext x
  obtain ⟨y,rfl⟩ := transpose.surjective x
  simp only [mem_image,transpose.apply_eq_iff_eq,exists_eq_right]
  simp [mem_family,transpose,and_left_comm]

/-- All placements of the indicated template, allowing both orders of the short axes. -/
theorem template_iff (S : Finset (Point 3 3 4)) :
    S ∈ examples ↔ ∃ (a b : Equiv.Perm (Fin 3)) (c : Equiv.Perm (Fin 4)),
      S.image (encode ∘ rename a b c) = Flags.t59.toFinset ∨
      (S.image transpose).image (encode ∘ rename a b c) = Flags.t59.toFinset := by
  constructor
  · intro hs
    obtain ⟨⟨i,j,h⟩,_,rfl⟩ := mem_image.mp hs
    exact ⟨Equiv.swap i 0,Equiv.swap j 0,Equiv.swap h 3,.inl (encoded i j h)⟩
  rintro ⟨a,b,c,hs⟩
  have back (U : Finset (Point 3 3 4))
      (hu : U.image (encode ∘ rename a b c) = Flags.t59.toFinset) :
      U = family (a.symm 0) (b.symm 0) (c.symm 3) := by
    apply image_injective (encode_inj.comp (rename a b c).injective)
    rw [hu,← image_image,rename_family]
    simp [canonical]
  rcases hs with h₁ | h₂
  · rw [back S h₁]
    exact mem_image.mpr ⟨(a.symm 0,b.symm 0,c.symm 3),mem_univ _,rfl⟩
  · have eq := back _ h₂
    rw [← transpose_family] at eq
    rw [image_injective transpose.injective eq]
    exact mem_image.mpr ⟨(b.symm 0,a.symm 0,c.symm 3),mem_univ _,rfl⟩

theorem full_support :
    (family i j h).image Prod.fst = univ ∧
    (family i j h).image (fun x => x.2.1) = univ ∧
    Survival.support (family i j h) = univ := by
  obtain ⟨u,hu⟩ := (show ∀ i : Fin 3, ∃ u, u ≠ i by decide) i
  obtain ⟨v,hv⟩ := (show ∀ j : Fin 3, ∃ v, v ≠ j by decide) j
  obtain ⟨t,ht⟩ := (show ∀ h : Fin 4, ∃ t, t ≠ h by decide) h
  have stem (t) (ht : t ≠ h) : (i,j,t) ∈ family i j h :=
    (mem_family ..).mpr (.inl ⟨rfl,rfl,ht⟩)
  have square (u v) (hu : u ≠ i) (hv : v ≠ j) : (u,v,h) ∈ family i j h :=
    (mem_family ..).mpr (.inr ⟨hu,hv,rfl⟩)
  refine ⟨eq_univ_of_forall ?_,eq_univ_of_forall ?_,eq_univ_of_forall ?_⟩
  · intro x
    by_cases hx : x = i
    · exact mem_image.mpr ⟨_,stem t ht,hx.symm⟩
    · exact mem_image.mpr ⟨_,square x v hx hv,rfl⟩
  · intro y
    by_cases hy : y = j
    · exact mem_image.mpr ⟨_,stem t ht,hy.symm⟩
    · exact mem_image.mpr ⟨_,square u y hu hy,rfl⟩
  · intro z
    by_cases hz : z = h
    · exact mem_image.mpr ⟨_,square u v hu hv,hz.symm⟩
    · exact mem_image.mpr ⟨_,stem z hz,rfl⟩

private theorem fresh (t : Fin 4) : Fin.last 4 ≠ Fin.castAdd 1 t := by
  intro e
  have : 4 = t.val := congrArg Fin.val e
  omega

/-- Every choice of a different second letter gives the claimed outside pair. -/
theorem fails (j' : Fin 3) (hj : j' ≠ j) :
    let S := (family i j h).image (Survival.relabel (Fin.castAdd 1))
    let x : Point 3 3 5 := (i,j,Fin.last 4)
    let y : Point 3 3 5 := (i,j',Fin.castAdd 1 h)
    x ∉ S ∧ y ∉ S ∧ x ≠ y ∧ ∀ z ∈ S, dist x z ≠ dist y z := by
  refine ⟨?_,?_,?_,?_⟩
  · intro hx
    obtain ⟨z,_,e⟩ := mem_image.mp hx
    exact fresh _ (congrArg (fun p => p.2.2) e.symm)
  · intro hy
    obtain ⟨z,hz,e⟩ := mem_image.mp hy
    have ez : z = (i,j',h) :=
      Survival.relabel_injective (Fin.castAdd_injective 4 1) e
    simp [ez,mem_family,hj] at hz
  · intro e
    exact hj (congrArg (fun p => p.2.1) e.symm)
  · intro z hz
    obtain ⟨⟨u,v,t⟩,hm,rfl⟩ := mem_image.mp hz
    rw [mem_family] at hm
    rcases hm with ⟨rfl,rfl,ht⟩ | ⟨hu,hv,rfl⟩
    · change t ≠ h at ht
      change j' ≠ v at hj
      simp only [dist,Survival.relabel,fresh,hj,ite_true,ite_false]
      change 0 + 0 + 1 ≠ 0 + 1 + (if Fin.castAdd 1 h = Fin.castAdd 1 t then 0 else 1)
      rw [ite_eq_right ((Fin.castAdd_injective 4 1).ne ht.symm)]
      decide
    · change u ≠ i at hu
      change v ≠ j at hv
      by_cases hv' : j' = v <;>
        simp only [dist,Survival.relabel,fresh,hu.symm,hv.symm,hv',ite_true,ite_false] <;> decide

theorem image_fails :
    ¬ Equalizes ((family i j h).image (Survival.relabel (Fin.castAdd 1))) := by
  obtain ⟨j',hj⟩ := (show ∀ j : Fin 3, ∃ j', j' ≠ j by decide) j
  obtain ⟨hx,hy,hxy,hn⟩ := fails i j h j' hj
  intro he
  obtain ⟨z,hz,e⟩ := he _ hx _ hy hxy
  exact hn z hz e

open scoped Classical in
theorem examples_subset :
    examples ⊆ Survival.family 3 3 4 7 \ Survival.surviving 3 3 4 7 1 := by
  intro S hs
  obtain ⟨⟨i,j,h⟩,_,rfl⟩ := mem_image.mp hs
  obtain ⟨he,hc,_⟩ := is_basis i j h
  refine mem_sdiff.mpr ⟨(Survival.mem_family _).mpr ⟨he,hc⟩,?_⟩
  intro hs
  exact image_fails i j h (mem_filter.mp hs).2

theorem all_failures
    (hc : (Survival.family 3 3 4 7 \ Survival.surviving 3 3 4 7 1).card = 36) :
    examples = Survival.family 3 3 4 7 \ Survival.surviving 3 3 4 7 1 :=
  eq_of_subset_of_card_le examples_subset (by rw [hc,card_examples])

end Hamming.Special
