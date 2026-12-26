module
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace Hamming
def RG (L : List ℕ) : Prop :=
  ∀ (l : List ℕ) (x : ℕ) (t : List ℕ), L = l ++ x :: t → ∀ y : ℕ, y < x → y ∈ l
end Hamming

namespace Hamming.Partition

variable {k n : ℕ}

abbrev Rel (k : ℕ) := Fin k → Fin k → Prop

/-- All smaller letters have occurred strictly earlier. -/
def Growth (w : Fin k → ℕ) : Prop :=
  ∀ i, ∀ x < w i, ∃ j < i, w j = x

def Encodes (R : Rel k) (w : Fin k → ℕ) : Prop :=
  ∀ i j, w i = w j ↔ R i j

/-- The consecutive fibers of the first column, ordered by their labels. -/
def fiber (A : Fin k → Fin n) (i : Fin n) := Finset.univ.filter fun x => A x = i

def size (A : Fin k → Fin n) (i : Fin n) := (fiber A i).card

def Same (A : Fin k → Fin n) : Rel k := fun x y => A x = A y

def Preserves (A : Fin k → Fin n) (p : Equiv.Perm (Fin k)) : Prop :=
  ∀ x y, A (p x) = A (p y) ↔ A x = A y

/-- The order isomorphism matches positions of equal offset. -/
def exchange (A : Fin k → Fin n) (i j : Fin n)
    (e : ↥(fiber A i) ≃o ↥(fiber A j)) (x : Fin k) : Fin k :=
  if h : x ∈ fiber A i then (e ⟨x,h⟩).val
  else if h : x ∈ fiber A j then (e.symm ⟨x,h⟩).val
  else x

/-- Products of adjacent within-block swaps and adjacent whole-block exchanges. -/
inductive Generated (A : Fin k → Fin n) : Equiv.Perm (Fin k) → Prop where
  | identity : Generated A (Equiv.refl _)
  | compose {p q} : Generated A p → Generated A q → Generated A (p.trans q)
  | inside (x y : Fin k) : x.val + 1 = y.val → A x = A y → Generated A (Equiv.swap x y)
  | across (i j : Fin n) (adj : i.val + 1 = j.val) (same : size A i = size A j)
      (e : ↥(fiber A i) ≃o ↥(fiber A j)) (p : Equiv.Perm (Fin k))
      (act : ⇑p = exchange A i j e) : Generated A p

def pull (p : Equiv.Perm (Fin k)) (R : Rel k) : Rel k := fun x y => R (p x) (p y)

variable {A : Fin k → Fin n}

-- §3 Each equivalence relation has exactly one restricted growth word.
theorem unique_word (R : Rel k) (eq : Equivalence R) :
    ∃! w, Growth w ∧ Encodes R w := by sorry

-- §3 The coordinate condition agrees with the prefix test on the list of letters.
theorem growth_iff (w : Fin k → ℕ) : Growth w ↔ RG (List.ofFn w) := by sorry

-- §3 The search predicate gives a unique encoding of each unlabelled partition.
theorem unique_rg (R : Rel k) (eq : Equivalence R) :
    ∃! w, RG (List.ofFn w) ∧ Encodes R w := by sorry

-- §3 Row permutations put every partition into consecutive blocks of nonincreasing lengths.
theorem ordered_layout (R : Rel k) (eq : Equivalence R) :
    ∃ (n : ℕ) (A : Fin k → Fin n) (p : Equiv.Perm (Fin k)),
      Function.Surjective A ∧ Monotone A ∧ Antitone (size A) ∧ Same A = pull p R := by sorry

-- §3 A row stabilizer induces a size-preserving permutation of the blocks.
theorem block_action (onto : Function.Surjective A) (p : Equiv.Perm (Fin k))
    (h : Preserves A p) :
    ∃ q : Equiv.Perm (Fin n), (∀ x, A (p x) = q (A x)) ∧
      (∀ i, size A (q i) = size A i) := by sorry

-- §3 Adjacent exchanges realize every size-preserving block permutation.
theorem realize_blocks (sizes : Antitone (size A)) (q : Equiv.Perm (Fin n))
    (pres : ∀ i, size A (q i) = size A i) :
    ∃ p : Equiv.Perm (Fin k), Generated A p ∧ ∀ x, A (p x) = q (A x) := by sorry

-- §3 Adjacent swaps generate all within-block permutations.
theorem generate_inside (mono : Monotone A) (p : Equiv.Perm (Fin k))
    (h : ∀ x, A (p x) = A x) : Generated A p := by sorry

-- §3 The two kinds of adjacent moves generate exactly the unlabelled stabilizer.
theorem stabilizer (onto : Function.Surjective A) (mono : Monotone A)
    (sizes : Antitone (size A)) (p : Equiv.Perm (Fin k)) :
    Generated A p ↔ Preserves A p := by sorry

-- §3 Keeping a representative of each second-column orbit preserves every admissible triple.
theorem representatives (onto : Function.Surjective A) (mono : Monotone A)
    (sizes : Antitone (size A)) (keep : Rel k → Prop)
    (hits : ∀ B : Rel k, Equivalence B →
      ∃ p : Equiv.Perm (Fin k), Preserves A p ∧ keep (pull p B))
    (test : Rel k → Rel k → Rel k → Prop)
    (invariant : ∀ p U V W, test U V W → test (pull p U) (pull p V) (pull p W))
    (B C : Rel k) (eb : Equivalence B) (ec : Equivalence C)
    (ok : test (Same A) B C) :
    ∃ p : Equiv.Perm (Fin k), Generated A p ∧ keep (pull p B) ∧
      test (Same A) (pull p B) (pull p C) ∧
      (∃! w, Growth w ∧ Encodes (pull p B) w) ∧
      (∃! w, Growth w ∧ Encodes (pull p C) w) := by sorry

end Hamming.Partition
