module
public import Hamming.Dimension
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Permutation

@[expose] public section
namespace Hamming
namespace Diagonal

variable {a b c : ℕ} {S : Finset (Point a b c)}

-- A restricted-growth column using at most six letters omits every letter >= 6.
theorem bounded {A : List ℕ} (h : RG A) (cap : A.toFinset.card ≤ 6) :
    ∀ i ∈ A, i < 6 := by
  intro i hi
  have sub : Finset.range (i+1) ⊆ A.toFinset := by
    intro j hj
    rw [List.mem_toFinset]
    have hj := Finset.mem_range.mp hj
    by_cases e : i = j
    · exact e ▸ hi
    obtain ⟨s, t, eq⟩ := List.mem_iff_append.mp hi
    exact eq ▸ List.mem_append_left _ (h s i t eq j (by omega))
  have := Finset.card_le_card sub
  rw [Finset.card_range] at this
  omega

open Mask in
theorem first_injective (ha : 4 ≤ a) (hb : 4 ≤ b) (hc : 4 ≤ c)
    (he : Equalizes S) (hk : S.card = 7) : Set.InjOn Prod.fst (S : Set (Point a b c)) := by
  by_contra h
  have cap : (S.image Prod.fst).card ≤ 6 := by
    have hn := mt Finset.card_image_iff.mp h
    have le : (S.image Prod.fst).card ≤ S.card := Finset.card_image_le
    omega
  obtain ⟨A,B,C,la,lb,lc,⟨rg,sorted,cnt⟩,rb,rc,order,ba,bb,bc,
      ⟨f,g,j,_,_,_,p⟩,_,good⟩ := normalize_orbit S he hk (by decide)
  have pa := p.map Prod.fst
  rw [List.map_fst_zip (by simp [la, lb, lc]), List.map_map] at pa
  have bound : A.toFinset.card ≤ 6 := by
    have sub : A.toFinset ⊆ (S.image Prod.fst).image (fun i => f i.val) := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (pa.mem_iff.mp (List.mem_toFinset.mp hx))
      exact Finset.mem_image.mpr ⟨w.1,
        Finset.mem_image_of_mem _ (Finset.mem_toList.mp hw), rfl⟩
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans cap)
  have hA : A ∈ first 7 := by
    refine List.mem_filter.mpr ⟨(complete rg la).1, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
    exact ⟨⟨sorted, bounded rg bound⟩, fun i _ => cnt i _ (by omega)⟩
  have hB : B ∈ second 7 A := List.mem_filter.mpr ⟨(complete rb lb).1, ord order⟩
  obtain ⟨_, ok⟩ := all7 A hA B hB
  exact check_sound ha hb hc ba bb bc lc rc good ok

-- Cyclic coordinate shifts allow the same exclusion to be applied to every column.
def rotate (z : Point a b c) : Point b c a := (z.2.1, z.2.2, z.1)

theorem rotated (he : Equalizes S) (hk : S.card = 7) :
    Equalizes (S.image rotate) ∧ (S.image rotate).card = 7 := by
  have inj : Function.Injective (rotate (a := a) (b := b) (c := c)) := by
    rintro ⟨u,v,w⟩ ⟨x,y,z⟩ e
    simp only [rotate, Prod.mk.injEq] at e ⊢
    exact ⟨e.2.2,e.1,e.2.1⟩
  refine ⟨?_, (Finset.card_image_of_injective _ inj).trans hk⟩
  intro x hx y hy n
  have outside (x : Point b c a) (hx : x ∉ S.image rotate) :
      rotate (rotate x) ∉ S :=
    fun h => hx (Finset.mem_image_of_mem rotate h)
  have ne : rotate (rotate x) ≠ rotate (rotate y) := fun e => n (congrArg rotate e)
  obtain ⟨z,hz,eq⟩ := he _ (outside x hx) _ (outside y hy) ne
  refine ⟨_, Finset.mem_image_of_mem rotate hz, ?_⟩
  simpa [dist, rotate, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using! eq

theorem atMostTwo {α : Type} [DecidableEq α] {f : Point a b c → α}
    (h : Set.InjOn f S) (u v : α) :
    (S.filter fun z => f z = u ∨ f z = v).card ≤ 2 := by
  have sub : (S.filter fun z => f z = u ∨ f z = v).image f ⊆ {u,v} := by
    intro i hi
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    simpa using (Finset.mem_filter.mp hz).2
  have inj := h.mono (show (↑(S.filter fun z => f z = u ∨ f z = v) :
      Set (Point a b c)) ⊆ S from fun _ hz => (Finset.mem_filter.mp hz).1)
  rw [← Finset.card_image_of_injOn inj]
  exact (Finset.card_le_card sub).trans Finset.card_le_two

theorem sufficient (hk : S.card = 7)
    (h₁ : Set.InjOn (fun z : Point a b c => z.1) S) (h₂ : Set.InjOn (fun z : Point a b c => z.2.1) S)
    (h₃ : Set.InjOn (fun z : Point a b c => z.2.2) S) : Equalizes S := by
  intro x _ y _ _
  let P := S.filter fun z => z.1 = x.1 ∨ z.1 = y.1
  let Q := S.filter fun z => z.2.1 = x.2.1 ∨ z.2.1 = y.2.1
  let R := S.filter fun z => z.2.2 = x.2.2 ∨ z.2.2 = y.2.2
  have few : (P ∪ Q ∪ R).card < S.card := by
    have hP : P.card ≤ 2 := atMostTwo h₁ _ _
    have hQ : Q.card ≤ 2 := atMostTwo h₂ _ _
    have hR : R.card ≤ 2 := atMostTwo h₃ _ _
    have := Finset.card_union_le P Q
    have := Finset.card_union_le (P ∪ Q) R
    omega
  obtain ⟨z, hz, miss⟩ := Finset.exists_mem_notMem_of_card_lt_card few
  refine ⟨z, hz, ?_⟩
  simp [P, Q, R, hz] at miss
  simp [dist, Ne.symm, miss]

end Diagonal

open Diagonal in
theorem seven_iff {a b c : ℕ} (ha : 7 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (S : Finset (Point a b c)) (hk : S.card = 7) :
    Equalizes S ↔ Set.InjOn (fun z : Point a b c => z.1) S ∧ Set.InjOn (fun z : Point a b c => z.2.1) S ∧
      Set.InjOn (fun z : Point a b c => z.2.2) S := by
  refine ⟨?_, fun ⟨h₁,h₂,h₃⟩ => sufficient hk h₁ h₂ h₃⟩
  intro he
  have ha' : 4 ≤ a := by omega
  have hb := ha'.trans hab
  have hc := hb.trans hbc
  obtain ⟨he', hk'⟩ := rotated he hk
  obtain ⟨he'', hk''⟩ := rotated he' hk'
  refine ⟨first_injective ha' hb hc he hk, ?_, ?_⟩
  · intro x hx y hy e
    have eq := first_injective hb hc ha' he' hk'
      (Finset.mem_image_of_mem rotate hx) (Finset.mem_image_of_mem rotate hy) e
    exact congrArg (fun z => rotate (rotate z)) eq
  · intro x hx y hy e
    have eq := first_injective hc ha' hb he'' hk''
      (Finset.mem_image_of_mem rotate (Finset.mem_image_of_mem rotate hx))
      (Finset.mem_image_of_mem rotate (Finset.mem_image_of_mem rotate hy)) e
    exact congrArg rotate eq

namespace Diagonal

abbrev Choice (n : ℕ) := {X : Finset (Fin n) // X.card = 7}
abbrev Orders (n : ℕ) :=
  Σ X : Choice n, ↥X.val.toList.permutations.toFinset

variable {n a b c : ℕ}

-- An injection of seven indices is a seven-element support together with
-- an ordering of its elements. The support is recovered from the ordering.
def record (e : Fin 7 ↪ Fin n) : Orders n := by
  let l := List.ofFn e
  have nd : l.Nodup := List.nodup_ofFn.mpr e.injective
  refine ⟨⟨l.toFinset, by rw [List.toFinset_card_of_nodup nd, List.length_ofFn]⟩,
    ⟨l, List.mem_toFinset.mpr (List.mem_permutations.mpr ?_)⟩⟩
  exact (List.perm_ext_iff_of_nodup nd (Finset.nodup_toList _)).mpr (by simp)

theorem orders_ext {x y : Orders n} (h₁ : x.1.val = y.1.val)
    (h₂ : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨⟨X,hx⟩,⟨l,hl⟩⟩
  rcases y with ⟨⟨Y,hy⟩,⟨m,hm⟩⟩
  change X = Y at h₁
  change l = m at h₂
  subst Y m
  rfl

theorem record_bijective (n : ℕ) : Function.Bijective (record (n := n)) := by
  constructor
  · intro e f h
    exact Function.Embedding.coe_injective
      (List.ofFn_injective (congrArg (fun z : Orders n => z.2.val) h))
  · rintro ⟨⟨X,hx⟩,⟨l,hl⟩⟩
    have perm : l.Perm X.toList := List.mem_permutations.mp (List.mem_toFinset.mp hl)
    have len : l.length = 7 := by rw [perm.length_eq, Finset.length_toList, hx]
    have nd := perm.nodup_iff.mpr X.nodup_toList
    let e : Fin 7 ↪ Fin n := ⟨fun i => l.get (i.cast len.symm),
      fun i j h => Fin.ext (congrArg (@Fin.val l.length) (nd.get_inj_iff.mp h))⟩
    have eq : List.ofFn e = l := (List.ofFn_congr len l.get).symm.trans (List.ofFn_get l)
    have he : l.toFinset = X := by
      ext z
      rw [List.mem_toFinset, perm.mem_iff, Finset.mem_toList]
    exact ⟨e, orders_ext ((congrArg List.toFinset eq).trans he) eq⟩

theorem embedding_count (n : ℕ) :
    Fintype.card (Fin 7 ↪ Fin n) = n.choose 7 * Nat.factorial 7 := by
  rw [Fintype.card_congr (Equiv.ofBijective _ (record_bijective n))]
  have card (X : Choice n) : Fintype.card ↥X.val.toList.permutations.toFinset =
      Nat.factorial 7 := by
    rw [Fintype.card_coe, List.toFinset_card_of_nodup
      (List.nodup_permutations _ X.val.nodup_toList), List.length_permutations,
      Finset.length_toList, X.property]
  rw [Fintype.card_sigma]
  simp only [card, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  simp [Choice]

abbrev Data (a b c : ℕ) := Choice a × (Fin 7 ↪ Fin b) × (Fin 7 ↪ Fin c)
abbrev Sets (a b c : ℕ) := {S : Finset (Point a b c) // S.card = 7 ∧ Equalizes S}

noncomputable def index (X : Choice a) : Fin 7 ≃ ↥X.val :=
  (Finset.equivFinOfCardEq X.property).symm

noncomputable def row (d : Data a b c) (i : Fin 7) : Point a b c :=
  ((index d.1 i).val, d.2.1 i, d.2.2 i)

theorem byCoord {α : Type} {f : Point a b c → α} (d : Data a b c)
    (inj : Function.Injective (fun i => f (row d i))) :
    Set.InjOn f (↑(Finset.univ.image (row d)) : Set (Point a b c)) := by
  intro x hx y hy eq
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  exact congrArg _ (inj eq)

-- Fix any numbering of the first support. The other two columns are arbitrary
-- injections on these seven indices.
noncomputable def assemble (d : Data a b c) : Sets a b c := by
  have hi : Function.Injective (fun i => (row d i).1) :=
    fun _ _ h => (index d.1).injective (Subtype.ext h)
  have hk : (Finset.univ.image (row d)).card = 7 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => hi (congrArg Prod.fst h)),
      Finset.card_fin]
  exact ⟨_, hk, sufficient hk (byCoord d hi) (byCoord d d.2.1.injective)
    (byCoord d d.2.2.injective)⟩

theorem support (d : Data a b c) : (assemble d).val.image Prod.fst = d.1.val := by
  change (Finset.univ.image (row d)).image Prod.fst = _
  rw [Finset.image_image]
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (index d.1 i).property
  · intro hx
    obtain ⟨i, hi⟩ := (index d.1).surjective ⟨x, hx⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩

theorem unique : Function.Injective (assemble (a := a) (b := b) (c := c)) := by
  rintro ⟨X,f,g⟩ ⟨Y,h,j⟩ eq
  have xy : X = Y := Subtype.ext (by
    simpa only [support] using congrArg (fun S : Sets a b c => S.val.image Prod.fst) eq)
  subst Y
  have pairs (i : Fin 7) : f i = h i ∧ g i = j i := by
    have mem : row (X,f,g) i ∈ (assemble (X,h,j)).val := by
      rw [← eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨k, _, he⟩ := Finset.mem_image.mp mem
    have ke : k = i := (index X).injective (Subtype.ext (congrArg Prod.fst he))
    subst k
    exact Prod.mk.inj (congrArg Prod.snd he.symm)
  exact Prod.ext rfl (Prod.ext (Function.Embedding.ext fun i => (pairs i).1)
    (Function.Embedding.ext fun i => (pairs i).2))

theorem onto (ha : 7 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    Function.Surjective (assemble (a := a) (b := b) (c := c)) := by
  rintro ⟨S, hk, he⟩
  obtain ⟨h₁,h₂,h₃⟩ := (seven_iff ha hab hbc S hk).mp he
  let X : Choice a := ⟨S.image Prod.fst, (Finset.card_image_of_injOn h₁).trans hk⟩
  have existsRow (i : Fin 7) : ∃ z ∈ S, z.1 = (index X i).val :=
    Finset.mem_image.mp (index X i).property
  let z (i) := Classical.choose (existsRow i)
  have mem (i) : z i ∈ S := (Classical.choose_spec (existsRow i)).1
  have first (i) : (z i).1 = (index X i).val := (Classical.choose_spec (existsRow i)).2
  have zi : Function.Injective z := by
    intro i j e
    apply (index X).injective
    apply Subtype.ext
    rw [← first, ← first, e]
  let f : Fin 7 ↪ Fin b :=
    ⟨fun i => (z i).2.1, fun i j h => zi (h₂ (mem i) (mem j) h)⟩
  let g : Fin 7 ↪ Fin c :=
    ⟨fun i => (z i).2.2, fun i j h => zi (h₃ (mem i) (mem j) h)⟩
  refine ⟨(X,f,g), Subtype.ext ?_⟩
  apply Finset.eq_of_subset_of_card_le _ (le_of_eq (hk.trans (assemble (X,f,g)).property.1.symm))
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  have same : row (X,f,g) i = z i := Prod.ext (first i).symm rfl
  exact same.symm ▸ mem i

noncomputable def labelledEquiv (ha : 7 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    Data a b c ≃ Sets a b c :=
  Equiv.ofBijective assemble ⟨unique, onto ha hab hbc⟩

end Diagonal

open scoped Classical in
theorem seven_count {a b c : ℕ} (ha : 7 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    Fintype.card {S : Finset (Point a b c) // S.card = 7 ∧ Equalizes S} =
      (Nat.factorial 7)^2 * a.choose 7 * b.choose 7 * c.choose 7 := by
  rw [← Fintype.card_congr (Diagonal.labelledEquiv ha hab hbc)]
  simp only [Diagonal.Data, Diagonal.Choice, Fintype.card_prod,
    Fintype.card_finset_len, Fintype.card_fin, Diagonal.embedding_count, Nat.pow_two]
  ac_rfl

namespace Diagonal

variable {a b c : ℕ}

theorem minimum_iff (ha : 7 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (S : Finset (Point a b c)) :
    (Equalizes S ∧ ∀ T : Finset (Point a b c), Equalizes T → S.card ≤ T.card) ↔
      S.card = 7 ∧ Equalizes S := by
  have d := dimension (show 2 ≤ a by omega) hab hbc
  rw [show value a b c = 7 by unfold value; split_ifs <;> omega] at d
  obtain ⟨⟨T, hT, hk⟩, bound⟩ := d
  constructor
  · rintro ⟨hs, hmin⟩
    exact ⟨Nat.le_antisymm ((hmin T hT).trans hk.le) (bound S hs), hs⟩
  · rintro ⟨h, hs⟩
    exact ⟨hs, fun U hu => h.le.trans (bound U hu)⟩

end Diagonal

/-- Full characterization of the minimum equalizers for long alphabets. -/
theorem seven_minimum_iff {a b c : ℕ} (ha : 7 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (S : Finset (Point a b c)) :
    (Equalizes S ∧ ∀ T : Finset (Point a b c), Equalizes T → S.card ≤ T.card) ↔
      S.card = 7 ∧ Set.InjOn (fun z : Point a b c => z.1) S ∧
        Set.InjOn (fun z : Point a b c => z.2.1) S ∧ Set.InjOn (fun z : Point a b c => z.2.2) S := by
  rw [Diagonal.minimum_iff ha hab hbc]
  exact and_congr_right (seven_iff ha hab hbc S)

open scoped Classical in
theorem seven_minimum_count {a b c : ℕ} (ha : 7 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    Fintype.card {S : Finset (Point a b c) // Equalizes S ∧
      ∀ T : Finset (Point a b c), Equalizes T → S.card ≤ T.card} =
      (Nat.factorial 7)^2 * a.choose 7 * b.choose 7 * c.choose 7 := by
  exact (Fintype.card_congr (Equiv.subtypeEquivRight (Diagonal.minimum_iff ha hab hbc))).trans
    (seven_count ha hab hbc)

end Hamming
