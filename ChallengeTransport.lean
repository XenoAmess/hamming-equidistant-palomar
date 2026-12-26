module
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace Hamming

abbrev Point (a b c : ℕ) := Fin a × Fin b × Fin c
abbrev Row := ℕ × ℕ × ℕ
def dist {a b c : ℕ} (x y : Point a b c) : ℕ :=
  (if x.1 = y.1 then 0 else 1) + (if x.2.1 = y.2.1 then 0 else 1) +
  (if x.2.2 = y.2.2 then 0 else 1)
def Equalizes {a b c : ℕ} (S : Finset (Point a b c)) : Prop :=
  ∀ x ∉ S, ∀ y ∉ S, x ≠ y → ∃ z ∈ S, dist x z = dist y z
def D (x y : Row) : ℕ :=
  (if x.1 = y.1 then 0 else 1) + (if x.2.1 = y.2.1 then 0 else 1) +
  (if x.2.2 = y.2.2 then 0 else 1)
def Inside (a b c : ℕ) (x : Row) : Prop := x.1 < a ∧ x.2.1 < b ∧ x.2.2 < c
def EqualList (a b c : ℕ) (L : List Row) : Prop :=
  ∀ x y, Inside a b c x → Inside a b c y →
    ∃ z ∈ L, x = z ∨ y = z ∨ D x z = D y z

namespace Boxes
def encode {d e f : ℕ} (x : Point d e f) : Row := (x.1.val, x.2.1.val, x.2.2.val)
end Boxes

namespace Automorph
abbrev Axis := Fin 3
def get (x : Row) (i : Axis) : ℕ :=
  if i.val = 0 then x.1 else if i.val = 1 then x.2.1 else x.2.2
end Automorph
end Hamming

namespace Hamming.Transport
open Hamming.Automorph

-- §3 Lemma 3. Restrict along arbitrary injections of the three alphabets.
theorem restrict {a b c d e f : ℕ} (u : Fin a ↪ Fin d) (v : Fin b ↪ Fin e)
    (w : Fin c ↪ Fin f) (S : Finset (Point a b c))
    (h : Equalizes (S.image fun x => (u x.1, v x.2.1, w x.2.2))) :
    Equalizes S := by sorry

def Same (L M : List Row) (π : Fin L.length ≃ Fin M.length) (σ : Equiv.Perm Axis) : Prop :=
  ∀ i j k, get (L.get i) k = get (L.get j) k ↔
    get (M.get (π i)) (σ k) = get (M.get (π j)) (σ k)

def Spare (n : Row) (L : List Row) (k : Axis) : Prop :=
  ∃ x < get n k, ∀ r ∈ L, x ≠ get r k

variable {n m : Row} {L M : List Row}
variable {π : Fin L.length ≃ Fin M.length} {σ : Equiv.Perm Axis}

-- §3 Lemma 3. A spare letter preserves distances to all rows and outside membership.
theorem vertex (hm : ∀ r ∈ M, Inside m.1 m.2.1 m.2.2 r)
    (same : Same L M π σ) (flags : ∀ k, Spare n L k → Spare m M (σ k))
    (x : Row) (hx : Inside n.1 n.2.1 n.2.2 x) :
    ∃ y, Inside m.1 m.2.1 m.2.2 y ∧ ∀ i,
      (x = L.get i ↔ y = M.get (π i)) ∧ D x (L.get i) = D y (M.get (π i)) := by sorry

-- §3 Lemma 3. A subbox may lose unused letters.
theorem transport (hm : ∀ r ∈ M, Inside m.1 m.2.1 m.2.2 r)
    (same : Same L M π σ) (flags : ∀ k, Spare n L k → Spare m M (σ k))
    (ok : EqualList m.1 m.2.1 m.2.2 M) : EqualList n.1 n.2.1 n.2.2 L := by sorry

-- §3 Lemma 3. Equal partitions and spare flags give equivalent tests for arbitrary arrays.
theorem invariant (hn : ∀ r ∈ L, Inside n.1 n.2.1 n.2.2 r)
    (hm : ∀ r ∈ M, Inside m.1 m.2.1 m.2.2 r)
    (same : Same L M π σ) (flags : ∀ k, Spare n L k ↔ Spare m M (σ k)) :
    EqualList n.1 n.2.1 n.2.2 L ↔ EqualList m.1 m.2.1 m.2.2 M := by sorry

-- §3 Lemma 3. Apply this to the defining outside-pair test for nonempty sets.
theorem equalizes_iff {a b c d e f : ℕ}
    (S : Finset (Point a b c)) (T : Finset (Point d e f))
    (left : S.image Boxes.encode = L.toFinset) (right : T.image Boxes.encode = M.toFinset)
    (nonempty : L ≠ []) (same : Same L M π σ)
    (flags : ∀ k, Spare (a,b,c) L k ↔ Spare (d,e,f) M (σ k)) :
    Equalizes S ↔ Equalizes T := by sorry

end Hamming.Transport
