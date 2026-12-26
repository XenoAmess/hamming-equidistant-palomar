module
public import Hamming.Automorph.Search
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma

@[expose] public section
/-! The two quotients in the third column of the independent enumeration.
The row positions are a disjoint union of consecutive cells. The third
letters are distinct in each cell, but can repeat in different cells. -/

namespace Hamming.Cross
open Finset
open scoped Classical
noncomputable section

abbrev Matrix (a b : ℕ) := Fin a → Fin b → ℕ
abbrev Family (a b c : ℕ) := Finset (Point a b c) → Prop
variable {a b c : ℕ}

def rename (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) (r : Equiv.Perm (Fin c))
    (S : Finset (Point a b c)) : Finset (Point a b c) :=
  S.image fun x => (p x.1, q x.2.1, r x.2.2)

/-- A test may depend on the set, including its behaviour after adjoining
spare letters, provided it does not distinguish names on fixed supports. -/
def Stable (P : Family a b c) : Prop :=
  ∀ p q r S, P S → P (rename p q r S)

theorem mem_rename (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b))
    (r : Equiv.Perm (Fin c)) (S : Finset (Point a b c)) (i j x) :
    (p i, q j, r x) ∈ rename p q r S ↔ (i, j, x) ∈ S := by
  simp [rename]

def cell (S : Finset (Point a b c)) (i : Fin a) (j : Fin b) : Finset (Fin c) :=
  univ.filter fun x => (i, j, x) ∈ S

def counts (S : Finset (Point a b c)) : Matrix a b :=
  fun i j => (cell S i j).card

def FullThird (S : Finset (Point a b c)) : Prop := ∀ x, ∃ i j, (i, j, x) ∈ S

abbrev Labelled (m : Matrix a b) (P : Family a b c) :=
  {S : Finset (Point a b c) // counts S = m ∧ FullThird S ∧ P S}

/-- Each cell has a linearly ordered set of slots. -/
abbrev Slot (m : Matrix a b) := Σ i : Fin a, Σ j : Fin b, Fin (m i j)

def rows {m : Matrix a b} (f : Slot m → Fin c) : Finset (Point a b c) :=
  univ.image fun z => (z.1, z.2.1, f z)

theorem mem_rows {m : Matrix a b} (f : Slot m → Fin c) (i j x) :
    (i, j, x) ∈ rows f ↔ ∃ t, f ⟨i, j, t⟩ = x := by
  constructor
  · intro h
    obtain ⟨⟨u,v,t⟩,_,e⟩ := mem_image.mp h
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    exact ⟨t,rfl⟩
  · rintro ⟨t,rfl⟩
    exact mem_image.mpr ⟨⟨i,j,t⟩,mem_univ _,rfl⟩

def Distinct {m : Matrix a b} (f : Slot m → Fin c) : Prop :=
  ∀ i j, Function.Injective fun t => f ⟨i,j,t⟩

abbrev Word (m : Matrix a b) (P : Family a b c) :=
  {f : Slot m → Fin c // Distinct f ∧ Function.Surjective f ∧ P (rows f)}

def cellFactor (m : Matrix a b) := ∏ i, ∏ j, (m i j).factorial

theorem constant_fibres {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y)
    (k : ℕ) (h : ∀ y, Fintype.card {x // f x = y} = k) :
    Fintype.card X = Fintype.card Y * k := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  exact sum_const_nat fun y _ => h y

variable {m : Matrix a b} {P : Family a b c}

theorem counts_rows {f : Slot m → Fin c} (h : Distinct f) : counts (rows f) = m := by
  funext i j
  have he : cell (rows f) i j = univ.image (fun t => f ⟨i,j,t⟩) := by
    ext x
    simp [cell, mem_rows]
  rw [counts,he,card_image_of_injective _ (h i j),card_univ,Fintype.card_fin]

theorem full_rows {f : Slot m → Fin c} : FullThird (rows f) ↔ Function.Surjective f := by
  constructor
  · intro h x
    obtain ⟨i,j,hij⟩ := h x
    obtain ⟨t,ht⟩ := (mem_rows f i j x).mp hij
    exact ⟨⟨i,j,t⟩,ht⟩
  · intro h x
    obtain ⟨⟨i,j,t⟩,ht⟩ := h x
    exact ⟨i,j,(mem_rows f i j x).mpr ⟨t,ht⟩⟩

def forgetOrder (w : Word m P) : Labelled m P :=
  ⟨rows w.val, counts_rows w.property.1, full_rows.mpr w.property.2.1, w.property.2.2⟩

abbrev Orders (S : Labelled m P) := ∀ i j, Fin (m i j) ↪ ↥(cell S.val i j)

theorem cell_size (S : Labelled m P) (i j) :
    Fintype.card ↥(cell S.val i j) = m i j := by
  rw [Fintype.card_coe]
  exact congrFun (congrFun S.property.1 i) j

theorem orders_card (S : Labelled m P) : Fintype.card (Orders S) = cellFactor m := by
  simp only [Orders, Fintype.card_pi, Fintype.card_embedding_eq, cell_size, Fintype.card_fin,
    Nat.descFactorial_self, cellFactor]

def place (S : Labelled m P) (e : Orders S) (z : Slot m) : Fin c :=
  (e z.1 z.2.1 z.2.2).val

theorem rows_place (S : Labelled m P) (e : Orders S) : rows (place S e) = S.val := by
  ext ⟨i,j,x⟩
  rw [mem_rows]
  constructor
  · rintro ⟨t,rfl⟩
    exact (mem_filter.mp (e i j t).property).2
  · intro hx
    have hb : Function.Bijective (e i j) := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      exact ⟨(e i j).injective, by rw [cell_size, Fintype.card_fin]⟩
    obtain ⟨t,ht⟩ := hb.surjective ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    exact ⟨t,congrArg Subtype.val ht⟩

def fill (S : Labelled m P) (e : Orders S) : {w : Word m P // forgetOrder w = S} :=
  ⟨⟨place S e, fun i j _ _ h => (e i j).injective (Subtype.ext h),
    full_rows.mp (by rw [rows_place]; exact S.property.2.1),
    by rw [rows_place]; exact S.property.2.2⟩,Subtype.ext (rows_place S e)⟩

theorem fill_bijective (S : Labelled m P) : Function.Bijective (fill S) := by
  constructor
  · intro e e' he
    funext i j
    apply DFunLike.ext
    intro t
    exact Subtype.ext (congrArg (fun w => w.val.val ⟨i,j,t⟩) he)
  · rintro ⟨w,hw⟩
    subst S
    let e : Orders (forgetOrder w) := fun i j =>
      ⟨fun t => ⟨w.val ⟨i,j,t⟩,mem_filter.mpr ⟨mem_univ _,(mem_rows w.val i j _).mpr
        ⟨t,rfl⟩⟩⟩,fun _ _ h => w.property.1 i j (congrArg Subtype.val h)⟩
    exact ⟨e,rfl⟩

/-- Forgetting the order within every cell removes exactly the cell factorials. -/
theorem count_orders (m : Matrix a b) (P : Family a b c) :
    Fintype.card (Word m P) = Fintype.card (Labelled m P) * cellFactor m := by
  apply constant_fibres forgetOrder
  intro S
  exact (Fintype.card_congr (Equiv.ofBijective _ (fill_bijective S))).symm.trans (orders_card S)

end
end Hamming.Cross
