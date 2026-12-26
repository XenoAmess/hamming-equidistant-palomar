module
public import Hamming.Automorph.Search
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
/-! Sort labels by decreasing key, retaining their natural order on ties.
For fixed keys the missing factor in the number of assignments is exactly
the product of the factorials of the sizes of the tie classes. -/

namespace Hamming.Cross
open scoped Classical
noncomputable section

theorem card_perm (α : Type) [Fintype α] [Fintype (Equiv.Perm α)] :
    Fintype.card (Equiv.Perm α) = (Fintype.card α).factorial := by
  rw [← Fintype.card_congr (Equiv.embeddingEquivOfFinite α), Fintype.card_embedding_eq,
    Nat.descFactorial_self]

variable {n : ℕ} {α : Type}

section Sorting
variable [LinearOrder α]

private theorem descending {h : Fin n → α} {p : Equiv.Perm (Fin n)} :
    p = Tuple.sortDesc h ↔ Antitone (h ∘ p) ∧
      ∀ i j, i < j → h (p i) = h (p j) → p i < p j := by
  rw [Tuple.eq_sortDesc_iff]
  refine and_congr_right fun _ => ⟨fun hs i j hij he =>
    lt_of_le_of_ne (hs hij.le he) (p.injective.ne hij.ne), ?_⟩
  intro ht i j hij he
  rcases hij.lt_or_eq with hlt | rfl
  · exact (ht _ _ hlt he).le
  · exact le_rfl

theorem sorted_exists (h : Fin n → α) : ∃ p : Equiv.Perm (Fin n),
    Antitone (h ∘ p) ∧ ∀ i j, i < j → h (p i) = h (p j) → p i < p j :=
  ⟨Tuple.sortDesc h, descending.mp rfl⟩

theorem sorted_unique {h : Fin n → α} {p q : Equiv.Perm (Fin n)}
    (hp : Antitone (h ∘ p)) (htp : ∀ i j, i < j → h (p i) = h (p j) → p i < p j)
    (hq : Antitone (h ∘ q)) (htq : ∀ i j, i < j → h (q i) = h (q j) → q i < q j) :
    p = q :=
  (descending.mpr ⟨hp, htp⟩).trans (descending.mpr ⟨hq, htq⟩).symm

/-- Within one tie class, sort the assigned labels in increasing order. -/
private theorem increasing {ι : Type} [LinearOrder ι] [Fintype ι] (g : ι → α)
    (hg : Function.Injective g) :
    ∃! p : Equiv.Perm ι, StrictMono (g ∘ p) := by
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  let q := Tuple.sort (g ∘ e)
  let p := e.toEquiv.permCongr q
  have hp : StrictMono (g ∘ p) := by
    have hm : Monotone (g ∘ p) := (Tuple.monotone_sort (g ∘ e)).comp e.symm.monotone
    exact hm.strictMono_of_injective (hg.comp p.injective)
  refine ⟨p, hp, fun r hr => ?_⟩
  have eq := Tuple.unique_monotone (f:=g ∘ e) (σ:=e.symm.toEquiv.permCongr r)
    (τ:=q) (by
      intro i j hij
      simpa [Equiv.permCongr_apply] using hr.monotone (e.monotone hij))
    (Tuple.monotone_sort _)
  exact e.symm.toEquiv.permCongr.injective (by
    rw [show e.symm.toEquiv.permCongr p = q from e.toEquiv.permCongr.symm_apply_apply q]
    exact Equiv.ext fun i => (hg.comp e.injective) (congrFun eq i))

end Sorting

abbrev Tied (f : Fin n → α) :=
  {p : Equiv.Perm (Fin n) // ∀ i j, i < j → f i = f j → p i < p j}

def den [DecidableEq α] (f : Fin n → α) :=
  ∏ k ∈ Finset.univ.image f, (Finset.univ.filter fun i => f i = k).card.factorial

variable [DecidableEq α]

private abbrev Key (f : Fin n → α) := ↥(Finset.univ.image f)
private abbrev Class (f : Fin n → α) (k : Key f) := {i // f i = k.val}
private abbrev Shuffle (f : Fin n → α) := ∀ k : Key f, Equiv.Perm (Class f k)

private def flatten (f : Fin n → α) : (Σ k : Key f, Class f k) ≃ Fin n where
  toFun a := a.2.val
  invFun i := ⟨⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩, i, rfl⟩
  left_inv := by
    rintro ⟨⟨k, hk⟩, ⟨i, hi⟩⟩
    change f i = k at hi
    subst k
    rfl
  right_inv _ := rfl

private def arrange (f : Fin n → α) (a : Shuffle f) :=
  (flatten f).permCongr (Equiv.sigmaCongrRight a)

private theorem arrange_class (f : Fin n → α) (a : Shuffle f) (k : Key f) (i : Class f k) :
    arrange f a i.val = (a k i).val := by
  change arrange f a (flatten f ⟨k, i⟩) = _
  rw [arrange, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

private theorem arrange_tied (f : Fin n → α) (p : Equiv.Perm (Fin n)) (a : Shuffle f) :
    (∀ i j, i < j → f i = f j → p (arrange f a i) < p (arrange f a j)) ↔
    ∀ k, StrictMono ((fun x : Class f k => p x.val) ∘ a k) := by
  constructor
  · intro h k i j hij
    have e := h i.val j.val hij (i.property.trans j.property.symm)
    rwa [arrange_class f a k i, arrange_class f a k j] at e
  · intro h i j hij he
    let k : Key f := ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    let x : Class f k := ⟨i, rfl⟩
    let y : Class f k := ⟨j, he.symm⟩
    change p (arrange f a x.val) < p (arrange f a y.val)
    rw [arrange_class, arrange_class]
    exact h k (show x < y from hij)

private theorem arrange_unique (f : Fin n → α) (p : Equiv.Perm (Fin n)) :
    ∃! a : Shuffle f, ∀ i j, i < j → f i = f j →
      p (arrange f a i) < p (arrange f a j) := by
  have hs (k : Key f) := increasing (fun x : Class f k => p x.val)
    (p.injective.comp Subtype.val_injective)
  refine ⟨fun k => (hs k).exists.choose, (arrange_tied f p _).mpr
    (fun k => (hs k).exists.choose_spec), fun a ha => ?_⟩
  exact funext fun k => (hs k).unique ((arrange_tied f p _).mp ha k) (hs k).exists.choose_spec

/-- A permutation splits uniquely into its ordered assignment and the
independent permutations of positions with equal keys. -/
private def decompose (f : Fin n → α) :
    Tied f × Shuffle f ≃ Equiv.Perm (Fin n) := by
  let expand := fun t : Tied f × Shuffle f => (arrange f t.2).symm.trans t.1.val
  have cancel (t : Tied f × Shuffle f) (i : Fin n) :
      expand t (arrange f t.2 i) = t.1.val i := by
    simp [expand]
  have tied (t : Tied f × Shuffle f) : ∀ i j, i < j → f i = f j →
      expand t (arrange f t.2 i) < expand t (arrange f t.2 j) := by
    simp only [cancel]
    exact t.1.property
  refine Equiv.ofBijective expand ⟨?_, ?_⟩
  · intro t u h
    have ht := tied t
    rw [h] at ht
    have eq := (arrange_unique f (expand u)).unique ht (tied u)
    refine Prod.ext (Subtype.ext (Equiv.ext fun i => ?_)) eq
    rw [← cancel t, ← cancel u, h, eq]
  · intro p
    obtain ⟨a, ha, _⟩ := arrange_unique f p
    refine ⟨⟨⟨(arrange f a).trans p, ha⟩, a⟩, Equiv.ext fun i => ?_⟩
    simp [expand]

theorem tied_count (f : Fin n → α) : Fintype.card (Tied f) * den f = n.factorial := by
  let _inst (k : Key f) : Fintype (Equiv.Perm (Class f k)) :=
    Fintype.ofInjective (fun g => ⇑g) (fun _ _ h => Equiv.ext (congrFun h))
  have eq : Fintype.card (Shuffle f) = den f := by
    rw [Fintype.card_pi, den, ← Finset.prod_coe_sort (Finset.univ.image f)]
    apply Finset.prod_congr rfl
    intro k _
    rw [card_perm, Fintype.card_subtype]
  rw [← eq, ← Fintype.card_prod, Fintype.card_congr (decompose f), card_perm, Fintype.card_fin]

end
end Hamming.Cross
