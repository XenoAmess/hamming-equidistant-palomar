module
public import Hamming.Realize.Data

@[expose] public section
namespace Hamming.Realize

def mask (x y z : Bool) : ℕ := x.toNat + 2*y.toNat + 4*z.toNat

def accepts (t : Entry) (m : ℕ) : Bool :=
  t.flags.any fun f => (m &&& f) == m

def fit (t : Entry) (x y z : ℕ) : Bool :=
  accepts t (mask (decide (t.support.1 < x)) (decide (t.support.2.1 < y))
    (decide (t.support.2.2 < z)))

def eligible (t : Entry) (a : ℕ) : Bool :=
  decide (t.rows.length = value a a a ∧ t.support.1 ≤ a) &&
    fit t (max a t.support.1) (max a t.support.2.1) (max a t.support.2.2)

/-- The three columns contain every letter of their indicated initial intervals. -/
abbrev Full (t : Entry) : Prop :=
  (∀ i ∈ List.range t.support.1, ∃ r ∈ t.rows, r.1 = i) ∧
  (∀ i ∈ List.range t.support.2.1, ∃ r ∈ t.rows, r.2.1 = i) ∧
  (∀ i ∈ List.range t.support.2.2, ∃ r ∈ t.rows, r.2.2 = i)

/-- The stored codes form the antichain of maximal accepted flags. -/
abbrev Maximal (t : Entry) : Prop :=
  t.flags.Nodup ∧ (∀ f ∈ t.flags, f < 8) ∧
    ∀ m ∈ List.range 8, m ∈ t.flags ↔ (accepts t m = true ∧
      ∀ p ∈ List.range 8, accepts t p = true → (m &&& p) = m → p = m)

abbrev Metadata (t : Entry) : Prop :=
  t.rows ≠ [] ∧ 7 ≤ t.rows.length ∧ t.rows.length ≤ 9 ∧
  t.support.1 ≤ t.support.2.1 ∧ t.support.2.1 ≤ t.support.2.2 ∧
  Full t ∧ Maximal t ∧ t.minima ≠ [] ∧ t.minima = [3,4,5,6].filter (eligible t)

def test (t : Entry) (x y z : Bool) : Prop :=
  let p := EqualList (t.support.1+x.toNat) (t.support.2.1+y.toNat)
    (t.support.2.2+z.toNat) t.rows
  if accepts t (mask x y z) then p else ¬p

structure Valid (t : Entry) : Prop where
  rows : t.rows.Nodup ∧ ∀ r ∈ t.rows, Inside t.support.1 t.support.2.1 t.support.2.2 r
  fields : Metadata t
  checked : ∀ x y z, test t x y z

theorem certify (t : Entry) (k : ℕ)
    (hr : t.rows.Nodup ∧ t.rows.length = k ∧
      ∀ r ∈ t.rows, Inside t.support.1 t.support.2.1 t.support.2.2 r)
    (hm : Metadata t)
    (f0 : test t false false false) (f1 : test t true false false)
    (f2 : test t false true false) (f3 : test t true true false)
    (f4 : test t false false true) (f5 : test t true false true)
    (f6 : test t false true true) (f7 : test t true true true) :
    Valid t := by
  refine ⟨⟨hr.1,hr.2.2⟩,hm,?_⟩
  simp only [Bool.forall_bool]
  exact ⟨⟨⟨f0, f4⟩,⟨f2, f6⟩⟩,⟨⟨f1, f5⟩,⟨f3, f7⟩⟩⟩

end Hamming.Realize
