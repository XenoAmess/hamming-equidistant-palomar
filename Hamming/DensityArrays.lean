module
public import Hamming.DensityBounds
public import Hamming.DensityDef
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Permutation

@[expose] public section
namespace Hamming.Density
open scoped Classical

section Orders

variable {α : Type} [DecidableEq α] {k : ℕ} {P : Finset α → Prop}

private abbrev Orders (k : ℕ) (P : Finset α → Prop) :=
  Σ X : {S : Finset α // S.card = k ∧ P S}, ↥X.val.toList.permutations.toFinset

private abbrev Lists (k : ℕ) (P : Finset α → Prop) :=
  {f : Fin k → α // Function.Injective f ∧ P (Finset.univ.image f)}

private theorem support (f : Fin k → α) :
    (List.ofFn f).toFinset = Finset.univ.image f := by ext; simp

/-- Generalization of the ordering argument of Hamming.Diagonal to
arbitrary row counts, vertex types and properties of the image. -/
private def record (f : Lists k P) : Orders k P := by
  let l := List.ofFn f.val
  have nd : l.Nodup := List.nodup_ofFn.mpr f.property.1
  have h : P l.toFinset := (support f.val).symm ▸ f.property.2
  refine ⟨⟨l.toFinset, by rw [List.toFinset_card_of_nodup nd, List.length_ofFn], h⟩,
    ⟨l, List.mem_toFinset.mpr (List.mem_permutations.mpr ?_)⟩⟩
  exact (List.perm_ext_iff_of_nodup nd (Finset.nodup_toList _)).mpr (by simp)

private theorem orders_ext {x y : Orders k P} (h₁ : x.1.val = y.1.val)
    (h₂ : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨⟨X,hx⟩,⟨l,hl⟩⟩
  rcases y with ⟨⟨Y,hy⟩,⟨m,hm⟩⟩
  change X = Y at h₁
  change l = m at h₂
  subst Y m
  rfl

private theorem record_bijective : Function.Bijective (record (k := k) (P := P)) := by
  constructor
  · intro e f h
    exact Subtype.ext (List.ofFn_injective (congrArg (fun z : Orders k P => z.2.val) h))
  · rintro ⟨⟨X,hx⟩,⟨l,hl⟩⟩
    have perm : l.Perm X.toList := List.mem_permutations.mp (List.mem_toFinset.mp hl)
    have len : l.length = k := by rw [perm.length_eq, Finset.length_toList, hx.1]
    have nd := perm.nodup_iff.mpr X.nodup_toList
    let f : Fin k → α := fun i => l.get (i.cast len.symm)
    have inj : Function.Injective f :=
      fun i j h => Fin.ext (congrArg (@Fin.val l.length) (nd.get_inj_iff.mp h))
    have eq : List.ofFn f = l := (List.ofFn_congr len l.get).symm.trans (List.ofFn_get l)
    have he : l.toFinset = X := by
      ext z
      rw [List.mem_toFinset, perm.mem_iff, Finset.mem_toList]
    have ok : P (Finset.univ.image f) := by rw [← support, eq, he]; exact hx.2
    exact ⟨⟨f,inj,ok⟩, orders_ext ((congrArg List.toFinset eq).trans he) eq⟩

theorem arrays [Fintype α] (k : ℕ) (P : Finset α → Prop) :
    Fintype.card {f : Fin k → α // Function.Injective f ∧ P (Finset.univ.image f)} =
      k.factorial * Fintype.card {S : Finset α // S.card = k ∧ P S} := by
  rw [Fintype.card_congr (Equiv.ofBijective record record_bijective)]
  have card (X : {S : Finset α // S.card = k ∧ P S}) :
      Fintype.card ↥X.val.toList.permutations.toFinset = k.factorial := by
    rw [Fintype.card_coe, List.toFinset_card_of_nodup
      (List.nodup_permutations _ X.val.nodup_toList), List.length_permutations,
      Finset.length_toList, X.property.1]
  rw [Fintype.card_sigma]
  simp only [card, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  exact Nat.mul_comm _ _

theorem injections (k n : ℕ) :
    Fintype.card {f : Fin k → Fin n // Function.Injective f} = n.descFactorial k := by
  have h := arrays k (fun _ : Finset (Fin n) => True)
  simp only [and_true, Fintype.card_finset_len, Fintype.card_fin] at h
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact h

end Orders

private theorem compare {α : Type} [Fintype α] (P Q H : α → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred H]
    (h : ∀ x, H x → (P x ↔ Q x)) :
    Near (Fintype.card {x // P x}) (Fintype.card {x // Q x})
      (Fintype.card α - Fintype.card {x // H x}) := by
  rw [← Fintype.card_subtype_compl H, Fintype.card_subtype P, Fintype.card_subtype Q,
    Fintype.card_subtype (fun x => ¬ H x)]
  have aux (U V : α → Prop) [DecidablePred U] [DecidablePred V]
      (e : ∀ x, H x → U x → V x) : (Finset.univ.filter U).card ≤
        (Finset.univ.filter V).card + (Finset.univ.filter fun x => ¬ H x).card := by
    apply le_trans _ (Finset.card_union_le _ _)
    apply Finset.card_le_card
    intro x hx
    simp at hx ⊢
    by_cases y : H x
    · exact .inl (e x y hx)
    · exact .inr y
  exact ⟨aux P Q fun x z => (h x z).mp, aux Q P fun x z => (h x z).mpr⟩

variable {a b c k : ℕ}

private def Clean (R : Fin k → Point a b c) :=
  Function.Injective (fun i => (R i).2.1) ∧ Function.Injective (fun i => (R i).2.2)

private def Accept (R : Fin k → Point a b c) := Fits (fun i => (R i).1)

private def Ordered (R : Fin k → Point a b c) :=
  Function.Injective R ∧ Equalizes (Finset.univ.image R)

private theorem clean_card :
    Fintype.card {R : Fin k → Point a b c // Clean R} =
      a^k * (b.descFactorial k * c.descFactorial k) := by
  let e : {R : Fin k → Point a b c // Clean R} ≃
      (Fin k → Fin a) × {f : Fin k → Fin b // Function.Injective f} ×
        {g : Fin k → Fin c // Function.Injective g} :=
    { toFun := fun R => (fun i => (R.val i).1, ⟨fun i => (R.val i).2.1,R.property.1⟩,
                         ⟨fun i => (R.val i).2.2,R.property.2⟩)
      invFun := fun x => ⟨fun i => (x.1 i, x.2.1.val i, x.2.2.val i),
                           x.2.1.property, x.2.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, injections, injections,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private theorem accept_card :
    Fintype.card {R : Fin k → Point a b c // Accept R} = words a k * (b*c)^k := by
  let e : {R : Fin k → Point a b c // Accept R} ≃
      {f : Fin k → Fin a // Fits f} × (Fin k → Fin b × Fin c) :=
    { toFun := fun R => (⟨fun i => (R.val i).1, R.property⟩,fun i => (R.val i).2)
      invFun := fun x => ⟨fun i => (x.1.val i,x.2 i),x.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  rfl

/-- Relate the three-coordinate graph to the general projection theorem. -/
private def dims (b c : ℕ) : Fin 2 → ℕ := Fin.cases b (fun _ => c)

private def pack (x : Point a b c) : Injective.Word a (dims b c) :=
  (x.1, Fin.cons x.2.1 fun _ => x.2.2)

private theorem pack_bij : Function.Bijective (pack (a := a) (b := b) (c := c)) := by
  constructor
  · intro x y e
    exact Prod.ext (congrArg (fun z : Injective.Word a (dims b c) => z.1) e)
      (Prod.ext (congrArg (fun z : Injective.Word a (dims b c) => z.2 0) e)
                (congrArg (fun z : Injective.Word a (dims b c) => z.2 1) e))
  · intro w
    refine ⟨(w.1,w.2 0,w.2 1),Prod.ext rfl ?_⟩
    apply funext
    rw [Fin.forall_fin_two]
    exact ⟨rfl,rfl⟩

private theorem pack_dist (x y : Point a b c) :
    Injective.dist (pack x) (pack y) = dist x y := by
  rw [Injective.dist, Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton]
  change (if x.1 = y.1 then 0 else 1) +
    (if x.2.1 ≠ y.2.1 then insert (0 : Fin 2) (if x.2.2 ≠ y.2.2 then {1} else ∅)
      else (if x.2.2 ≠ y.2.2 then {1} else ∅) : Finset (Fin 2)).card = _
  by_cases e : x.2.1 = y.2.1 <;> by_cases f : x.2.2 = y.2.2 <;>
    simp [dist,e,f,Nat.add_assoc]

private theorem pack_iff (R : Fin k → Point a b c) :
    Equalizes (Finset.univ.image R) ↔ Injective.Equalizes (fun i => pack (R i)) := by
  have outside (x : Point a b c) :
      x ∉ Finset.univ.image R ↔ ∀ i, pack x ≠ pack (R i) := by
    simp [pack_bij.1.eq_iff,ne_comm]
  constructor
  · intro he x y hx hy ne
    obtain ⟨x,rfl⟩ := pack_bij.2 x
    obtain ⟨y,rfl⟩ := pack_bij.2 y
    obtain ⟨z,hz,eq⟩ := he x ((outside x).mpr hx) y ((outside y).mpr hy)
      (fun h => ne (congrArg _ h))
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨i,by rw [pack_dist,pack_dist,eq]⟩
  · intro he x hx y hy ne
    obtain ⟨i,eq⟩ := he (pack x) (pack y) ((outside x).mp hx) ((outside y).mp hy)
      (fun h => ne (pack_bij.1 h))
    rw [pack_dist, pack_dist] at eq
    exact ⟨R i,Finset.mem_image_of_mem _ (Finset.mem_univ i),eq⟩

private theorem agrees (hk : 7 ≤ k) (R : Fin k → Point a b c) (h : Clean R) :
    Ordered R ↔ Accept R := by
  have inj : Function.Injective R :=
    fun _ _ e => h.1 (congrArg (fun x : Point a b c => x.2.1) e)
  have cols : Injective.Columns (fun i => pack (R i)) := by
    rw [Injective.Columns, Fin.forall_fin_two]
    exact ⟨h.1,h.2⟩
  rw [Ordered, and_iff_right inj, pack_iff, Injective.equalizes_iff (by decide) hk cols]
  rfl

noncomputable def equalizerCount (a k b c : ℕ) :=
  Fintype.card {S : Finset (Point a b c) // S.card = k ∧ Equalizes S}

/-- An exact upper bound on the error: the only arrays on which the two
tests can differ have a repeated entry in one of the last two columns. -/
theorem collision_bound (a b c k : ℕ) (hk : 7 ≤ k) :
    Near (k.factorial * equalizerCount a k b c) (words a k * (b*c)^k)
      (a^k * ((b*c)^k - b.descFactorial k * c.descFactorial k)) := by
  have h := compare (fun R => Function.Injective R ∧ Equalizes (Finset.univ.image R)) Accept Clean (agrees (a := a) (b := b) (c := c) hk)
  rw [accept_card, clean_card, Fintype.card_fun, Fintype.card_fin] at h
  rw [arrays (α := Point a b c) k Equalizes, show Fintype.card (Point a b c) = a*(b*c) by simp [Point],
    Nat.mul_pow a, ← Nat.mul_sub] at h
  exact h

theorem array_bound (a k : ℕ) (hk : 7 ≤ k) (b c m : ℕ) (mb : m ≤ b) (mc : m ≤ c) :
    Near (m * (k.factorial * equalizerCount a k b c)) (m * (words a k * (b*c)^k))
      ((a^k * (2*k*k)) * (b*c)^k) := by
  apply ((collision_bound a b c k hk).mul m).enlarge
  rw [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_sub]
  exact Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add'.mpr (falling_pair mb mc k).2)

/-- Every fixed row count k ≥ 7 has a density, with no enumeration
assumptions for any of the three coordinates. -/
theorem equalizer_limit (a k : ℕ) (ha : 0 < a) (hk : 7 ≤ k) :
    Limit (equalizerCount a k) a k (words a k) (a^k) :=
  from_numerator ha (Nat.zero_lt_one) (C := a^k * (2*k*k))
    (fun b c m _ _ => array_bound a k hk b c m)

end Hamming.Density
