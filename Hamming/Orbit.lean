module
public import Hamming.OrbitDef
public import Hamming.Invariant
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
namespace Hamming.Orbit
open Hamming.Automorph
open scoped Classical
noncomputable section

variable {n : Row} {L M : List Row}

/-- Transport the condition of lying in the image to the index set of the template. -/
theorem mem_image (p : Presentation L n) (x : Pt n) :
    x ∈ image p ↔ ∃ i, p.2.val i = x := by
  simp [image]

theorem row_inj (p : Presentation L n) (hL : L.Nodup) : Function.Injective p.2.val := by
  intro i j hij
  have h (k : Axis) : get (L.get i) k = get (L.get j) k := by
    obtain ⟨t,rfl⟩ := p.1.surjective k
    exact (p.2.property i j t).mp (by rw [hij])
  exact hL.get_inj_iff.mp (Prod.ext (h 0) (Prod.ext (h 1) (h 2)))

theorem image_card (p : Presentation L n) (hL : L.Nodup) :
    (image p).card = L.length := by
  rw [image, Finset.card_image_of_injective _ (row_inj p hL)]
  simp

/-- Presentations of one unordered set determine a bijection of the template rows. -/
theorem matching (p : Presentation L n) (q : Presentation M n) (hL : L.Nodup) (hM : M.Nodup)
    (eq : image p = image q) :
    ∃ τ : Fin L.length ≃ Fin M.length, ∀ i, p.2.val i = q.2.val (τ i) := by
  have ex (i : Fin L.length) : ∃ j, q.2.val j = p.2.val i := by
    rw [← mem_image, ← eq, mem_image]
    exact ⟨i,rfl⟩
  let f := fun i => (ex i).choose
  have hf (i) : q.2.val (f i) = p.2.val i := (ex i).choose_spec
  have hi : Function.Injective f := fun i j e =>
    row_inj p hL ((hf i).symm.trans ((congrArg q.2.val e).trans (hf j)))
  have h := congrArg Finset.card eq
  rw [image_card p hL, image_card q hM] at h
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, by simp [h]⟩
  exact ⟨Equiv.ofBijective f hb, fun i => (hf i).symm⟩

/-- Precompose a presentation with the column and row permutations of a stabilizer element. -/
def act (p : Presentation L n) (γ : Stabilizer L) : Presentation L n :=
  ⟨p.1.trans γ.val.1, ⟨p.2.val ∘ γ.val.2, fun i j k =>
    (p.2.property (γ.val.2 i) (γ.val.2 j) k).trans (γ.property i j (p.1 k)).symm⟩⟩

theorem image_act (p : Presentation L n) (γ : Stabilizer L) :
    image (act p γ) = image p := by
  ext x
  rw [mem_image, mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨γ.val.2 i, rfl⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i,rfl⟩ := γ.val.2.surjective j
    exact ⟨i, rfl⟩

theorem act_injective (p : Presentation L n) (hL : L.Nodup) :
    Function.Injective (act p) := by
  intro γ δ e
  refine Subtype.ext (Prod.ext (Equiv.ext fun k => ?_) (Equiv.ext fun i => ?_))
  · obtain ⟨u,rfl⟩ := p.1.surjective k
    exact congrArg (fun t : Presentation L n => t.1 u) e
  · apply row_inj p hL
    exact congrArg (fun t : Presentation L n => t.2.val i) e

theorem presentation_ext {p q : Presentation L n}
    (hσ : p.1 = q.1) (hr : ∀ i, p.2.val i = q.2.val i) : p = q := by
  obtain ⟨σ, f⟩ := p
  obtain ⟨σ', g⟩ := q
  change σ = σ' at hσ
  subst σ'
  exact congrArg (Sigma.mk σ) (Subtype.ext (funext hr))

theorem act_transitive (p q : Presentation L n) (hL : L.Nodup) (eq : image q = image p) :
    ∃ γ, act p γ = q := by
  obtain ⟨τ,hτ⟩ := matching q p hL hL eq
  let σ := p.1.symm.trans q.1
  have hσ (k) : σ (p.1 k) = q.1 k := by simp [σ]
  have h : Preserves L (σ,τ) := by
    intro i j k
    obtain ⟨t,rfl⟩ := p.1.surjective k
    change get (L.get i) (σ (p.1 t)) = get (L.get j) (σ (p.1 t)) ↔
      get (L.get (τ i)) (p.1 t) = get (L.get (τ j)) (p.1 t)
    rw [hσ, ← q.2.property, ← p.2.property, hτ i, hτ j]
  exact ⟨⟨(σ,τ),h⟩,presentation_ext (Equiv.ext hσ) (fun i => (hτ i).symm)⟩

/-- Each occupied fibre has precisely the size of the row/column stabilizer. -/
theorem fiber_count (p : Presentation L n) (hL : L.Nodup) :
    Fintype.card {q : Presentation L n // image q = image p} = Fintype.card (Stabilizer L) := by
  let f : Stabilizer L → {q : Presentation L n // image q = image p} :=
    fun γ => ⟨act p γ, image_act p γ⟩
  have hi : Function.Injective f := fun _ _ e => act_injective p hL (congrArg Subtype.val e)
  have hs : Function.Surjective f := by
    rintro ⟨q,hq⟩
    obtain ⟨γ,h⟩ := act_transitive p q hL hq
    exact ⟨γ,Subtype.ext h⟩
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm

/-- An image condition is constant on each fibre. In particular this applies to
equalizing a larger box after inserting labels from the original one. -/
theorem orbit_count (L : List Row) (n : Row) (P : Finset (Pt n) → Prop) (hL : L.Nodup) :
    Fintype.card {p : Presentation L n // P (image p)} =
      Fintype.card {S : Finset (Pt n) // P S ∧ ∃ p : Presentation L n, image p = S} *
        Fintype.card (Stabilizer L) := by
  let X := {p : Presentation L n // P (image p)}
  let Y := {S : Finset (Pt n) // P S ∧ ∃ p : Presentation L n, image p = S}
  let f : X → Y := fun p => ⟨image p.val,p.property,p.val,rfl⟩
  have hf (S : Y) : Fintype.card {x : X // f x = S} = Fintype.card (Stabilizer L) := by
    obtain ⟨S,hS,p,rfl⟩ := S
    let e : {x : X // f x = ⟨image p, hS, p, rfl⟩} ≃
        {q : Presentation L n // image q = image p} :=
      { toFun := fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩
        invFun := fun q => ⟨⟨q.val, q.property.symm ▸ hS⟩, Subtype.ext q.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Fintype.card_congr e).trans (fiber_count p hL)
  let : ∀ y : Y, Fintype { x : X // f x = y } := fun _ => inferInstance
  change Fintype.card X = Fintype.card Y * _
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  simp only [hf, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]


private theorem reindex {α : Type} {A B : List α} (hA : A.Nodup) (hB : B.Nodup)
    (τ : Fin A.length ≃ Fin B.length) :
    ∃ g : α → α, (A.map g).Perm B ∧ ∀ i, g (A.get i) = B.get (τ i) := by
  let g := Function.extend A.get (B.get ∘ τ) id
  have hg (i) : g (A.get i) = B.get (τ i) :=
    (List.nodup_iff_injective_get.mp hA).extend_apply _ _ i
  refine ⟨g,?_,hg⟩
  have h : (A.map g).Nodup := by
    refine List.Nodup.map_on ?_ hA
    intro x hx y hy e
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
    rw [hg,hg] at e
    exact congrArg A.get (τ.injective (hB.get_inj_iff.mp e))
  apply (List.perm_ext_iff_of_nodup h hB).mpr
  intro x
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    rw [hg]
    exact B.get_mem _
  · intro hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
    obtain ⟨i,rfl⟩ := τ.surjective j
    exact List.mem_map.mpr ⟨_, A.get_mem i, hg i⟩

private theorem axes_nodup : Template.axes.Nodup := by
  let a (k : Axis) := Template.axes.get k (0,0,0) (1,0,0)
  let b (k : Axis) := Template.axes.get k (0,0,0) (0,1,0)
  have hs : ∀ i j : Axis, a i = a j → b i = b j → i = j := by
    unfold a b
    decide +kernel
  apply List.nodup_iff_injective_get.mpr
  intro i j h
  exact hs i j (congrArg (fun u : Template.Axis => u (0,0,0) (1,0,0)) h)
    (congrArg (fun u : Template.Axis => u (0,0,0) (0,1,0)) h)

private theorem axes_get (k : Axis) (x y : Row) :
    Template.axes.get k x y = (get x k == get y k) := by
  have hc : ∀ i : Axis, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases hc k with rfl|rfl|rfl <;> rfl

/-- Images from two inequivalent templates cannot meet. -/
theorem same_of_image_eq (p : Presentation L n) (q : Presentation M n)
    (hL : L.Nodup) (hM : M.Nodup) (eq : image p = image q) : Template.Same L M := by
  obtain ⟨τ,hτ⟩ := matching p q hL hM eq
  obtain ⟨g,hg,hgi⟩ := reindex hL hM τ
  obtain ⟨σ,hσ,hσi⟩ := reindex axes_nodup axes_nodup (q.1.symm.trans p.1)
  refine ⟨g,σ,hg,hσ,?_⟩
  intro a ha x hx y hy
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp ha
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
  rw [hσi,hgi,hgi]
  apply Bool.eq_iff_iff.mpr
  refine Iff.trans (Iff.trans (iff_of_eq (congrArg (· = true) (axes_get k _ _))) beq_iff_eq) ?_
  refine Iff.trans ?_ (Iff.trans (iff_of_eq (congrArg (· = true) (axes_get (p.1 (q.1.symm k)) _ _))) beq_iff_eq).symm
  obtain ⟨k,rfl⟩ := q.1.surjective k
  simp only [Equiv.symm_apply_apply]
  rw [← q.2.property, ← p.2.property, hτ i, hτ j]

end
end Hamming.Orbit
