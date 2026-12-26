module
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace Hamming

-- A finite vertex uses bounded letters. An array uses the same letters as natural numbers.
abbrev Point (a b c : ℕ) := Fin a × Fin b × Fin c
abbrev Row := ℕ × ℕ × ℕ
def dist {a b c : ℕ} (x y : Point a b c) : ℕ :=
  (if x.1 = y.1 then 0 else 1) + (if x.2.1 = y.2.1 then 0 else 1) +
  (if x.2.2 = y.2.2 then 0 else 1)
def Equalizes {a b c : ℕ} (S : Finset (Point a b c)) : Prop :=
  ∀ x ∉ S, ∀ y ∉ S, x ≠ y → ∃ z ∈ S, dist x z = dist y z
def value (a b c : ℕ) : ℕ :=
  if a = 2 then b*c else if a ≤ 4 then a+4 else if a ≤ 6 then 9 else 7
def D (x y : Row) : ℕ :=
  (if x.1 = y.1 then 0 else 1) + (if x.2.1 = y.2.1 then 0 else 1) +
  (if x.2.2 = y.2.2 then 0 else 1)
def Inside (a b c : ℕ) (x : Row) : Prop := x.1 < a ∧ x.2.1 < b ∧ x.2.2 < c
def EqualList (a b c : ℕ) (L : List Row) : Prop :=
  ∀ x y, Inside a b c x → Inside a b c y →
    ∃ z ∈ L, x = z ∨ y = z ∨ D x z = D y z

namespace Boxes
def box (a b c : ℕ) : List Row :=
  (List.range a).flatMap fun i =>
  (List.range b).flatMap fun j =>
  (List.range c).map fun k => (i,j,k)
def band (z : Row) (d : ℕ) : List Row → ℕ
  | [] => 0
  | y::ys => (band z d ys <<< 1) ||| (if y = z ∨ D y z = d then 1 else 0)
def chooseBand (z : Row) (d : ℕ) (xs : List Row) : ℕ :=
  match d with
  | 0 => band z 0 xs
  | 1 => band z 1 xs
  | 2 => band z 2 xs
  | 3 => band z 3 xs
  | n => band z n xs
def cover (xs : List Row) (x : Row) : List Row → ℕ
  | [] => 0
  | z::zs => if x = z then 2^xs.length-1 else chooseBand z (D x z) xs ||| cover xs x zs
def checkBox (a b c : ℕ) (rows : List Row) : Bool :=
  let xs := box a b c
  xs.all fun x => cover xs x rows == 2^xs.length-1
def failure (a b c : ℕ) (L : List Row) (x y : Row) : Bool :=
  (x.1 < a && x.2.1 < b && x.2.2 < c) &&
  (y.1 < a && y.2.1 < b && y.2.2 < c) &&
  L.all fun z => x != z && y != z && D x z != D y z

-- §8 The vertex list contains exactly the words inside the box.
theorem in_box (a b c : ℕ) (x : Row) : x ∈ box a b c ↔ Inside a b c x := by sorry
-- §8 The distance dispatch selects the prescribed band.
theorem chooseBand_eq (z : Row) (d : ℕ) (xs : List Row) :
    chooseBand z d xs = band z d xs := by sorry
-- §8 A set bit identifies the selected row itself or a vertex at distance d.
theorem band_hit (z y : Row) (d i : ℕ) (xs : List Row) (hy : xs[i]? = some y)
    (h : (band z d xs).testBit i = true) : y = z ∨ D y z = d := by sorry
-- §8 A covered pair has a witness unless an endpoint belongs to the array.
theorem cover_hit (x y : Row) (i : ℕ) (xs L : List Row) (hy : xs[i]? = some y)
    (h : (cover xs x L).testBit i = true) :
    ∃ z ∈ L, x = z ∨ y = z ∨ D x z = D y z := by sorry
-- §8 Full coverage certifies the equalizer property.
theorem certified {a b c : ℕ} {L : List Row}
    (ok : checkBox a b c L = true) : EqualList a b c L := by sorry
-- §8 A counterexample checked by direct distances invalidates the array.
theorem rejected {a b c : ℕ} {L : List Row} {x y : Row}
    (bad : failure a b c L x y = true) : ¬ EqualList a b c L := by sorry

variable {a b c d e f i j k : ℕ} {L : List Row}
def encode (x : Point d e f) : Row := (x.1.val, x.2.1.val, x.2.2.val)
-- §8 Restrict the word pairs to any smaller box as in §3.
theorem restrict (h : EqualList d e f L) (ha : a ≤ d) (hb : b ≤ e) (hc : c ≤ f) :
    EqualList a b c L := by sorry
-- §8 An existing spare in each enlarged direction suffices for extension.
theorem extend (n : L ≠ []) (h : EqualList d e f L)
    (ha : ∀ z ∈ L, a ≤ d ∨ z.1+1 < d)
    (hb : ∀ z ∈ L, b ≤ e ∨ z.2.1+1 < e)
    (hc : ∀ z ∈ L, c ≤ f ∨ z.2.2+1 < f) : EqualList a b c L := by sorry
-- §8 Compress each factor to the support and at most one spare.
theorem compress (n : L ≠ []) (bound : ∀ r ∈ L, Inside i j k r) :
    EqualList d e f L ↔ EqualList (min d (i+1)) (min e (j+1)) (min f (k+1)) L := by sorry
-- §8 Encoding distinct finite vertices gives distinct rows.
theorem encode_inj : Function.Injective (encode (d:=d) (e:=e) (f:=f)) := by sorry
-- §8 An isometric placement transports the equalizer property.
theorem placed (S : Finset (Point a b c)) (g : Point a b c ≃ Point d e f)
    (iso : ∀ x y, dist (g x) (g y) = dist x y)
    (seen : S.image (encode ∘ g) = L.toFinset) (n : L ≠ []) :
    Equalizes S ↔ EqualList d e f L := by sorry
-- §8 The compressed test recognizes bases of the prescribed minimum size.
theorem minimum_flag (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (S : Finset (Point a b c)) (g : Point a b c ≃ Point d e f)
    (iso : ∀ x y, dist (g x) (g y) = dist x y)
    (seen : S.image (encode ∘ g) = L.toFinset) (nd : L.Nodup)
    (len : L.length = value a b c) (bound : ∀ r ∈ L, Inside i j k r) :
    (Equalizes S ∧ ∀ T : Finset (Point a b c), Equalizes T → S.card ≤ T.card) ↔
       EqualList (min d (i+1)) (min e (j+1)) (min f (k+1)) L := by sorry
end Boxes

namespace Projection
abbrev Cell := ℕ × ℕ
def appendLetter (u : Cell) (i : ℕ) : Row := (u.1, u.2, i)
def front (x : Row) : Cell := (x.1, x.2.1)
def score (u : Cell) (z : Row) : ℤ :=
  (if u.1 = z.1 then 1 else 0) + (if u.2 = z.2.1 then 1 else 0)
def total (x z : Row) : ℤ := score (front x) z + (if x.2.2 = z.2.2 then 1 else 0)
def delta (u v : Cell) (z : Row) : ℤ := score u z - score v z
def block (L : List Row) (i : ℕ) : Finset (Fin L.length) :=
  Finset.univ.filter fun r => i = (L.get r).2.2
def level (L : List Row) (u v : Cell) (d : ℤ) : Finset (Fin L.length) :=
  Finset.univ.filter fun r => delta u v (L.get r) = d
def occupied (L : List Row) (u : Cell) : Finset (Fin L.length) :=
  Finset.univ.filter fun r => score u (L.get r) = 2
def Bad (L : List Row) (x y : Row) : Prop :=
  x ∉ L ∧ y ∉ L ∧ ∀ z ∈ L, D x z ≠ D y z
def Reject (L : List Row) (u v : Cell) (i j : ℕ) : Prop :=
  if i = j then
    level L u v 0 = ∅ ∧ Disjoint (block L i) (occupied L u ∪ occupied L v)
  else
    level L u v 0 ⊆ block L i ∪ block L j ∧
    Disjoint (block L i) (level L u v (-1) ∪ occupied L u) ∧
    Disjoint (block L j) (level L u v 1 ∪ occupied L v)
variable {L : List Row} {u v : Cell} {i j : ℕ} {x y : Row}

-- §8 Match counts complement Hamming distance.
theorem matches_distance (x z : Row) : total x z + (D x z : ℤ) = 3 := by sorry
-- §8 Equal match counts characterize an equidistant row.
theorem matches_iff (x y z : Row) : total x z = total y z ↔ D x z = D y z := by sorry
-- §8 The last coordinate adds the signed difference of two block indicators.
theorem delta_append (L : List Row) (u v : Cell) (i j : ℕ) (r : Fin L.length) :
    total (appendLetter u i) (L.get r) - total (appendLetter v j) (L.get r) =
      delta u v (L.get r) + (if r ∈ block L i then 1 else 0) -
        (if r ∈ block L j then 1 else 0) := by sorry
-- §8 A common final letter preserves every projected difference.
theorem delta_common (u v : Cell) (i : ℕ) (z : Row) :
    total (appendLetter u i) z - total (appendLetter v i) z = delta u v z := by sorry
-- §8 Forbidden rows for the first block include occupied cells.
theorem avoid_iff (r : Fin L.length) :
    r ∈ level L u v (-1) ∪ occupied L u ↔
      (score u (L.get r) = 0 ∧ score v (L.get r) = 1) ∨
      (score u (L.get r) = 1 ∧ score v (L.get r) = 2) ∨
      score u (L.get r) = 2 := by sorry
-- §8 Swapping endpoints exchanges the positive and negative unit levels.
theorem avoid_swap (L : List Row) (u v : Cell) :
    level L u v 1 = level L v u (-1) := by sorry
-- §8 Outside membership is disjointness from occupied rows.
theorem outside_iff :
    appendLetter u i ∉ L ↔ Disjoint (block L i) (occupied L u) := by sorry
-- §8 Different letters must break all ties without cancelling a unit difference.
theorem different_iff (h : i ≠ j) :
    (∀ z ∈ L, D (appendLetter u i) z ≠ D (appendLetter v j) z) ↔
      level L u v 0 ⊆ block L i ∪ block L j ∧
      Disjoint (block L i) (level L u v (-1)) ∧
      Disjoint (block L j) (level L u v 1) := by sorry
-- §8 Exact rejection criterion for distinct last letters and outside endpoints.
theorem bad_different_iff (h : i ≠ j) :
    Bad L (appendLetter u i) (appendLetter v j) ↔
      level L u v 0 ⊆ block L i ∪ block L j ∧
      Disjoint (block L i) (level L u v (-1) ∪ occupied L u) ∧
      Disjoint (block L j) (level L u v 1 ∪ occupied L v) := by sorry
-- §8 Exact rejection criterion for a common last letter.
theorem bad_common_iff :
    Bad L (appendLetter u i) (appendLetter v i) ↔
      level L u v 0 = ∅ ∧ Disjoint (block L i) (occupied L u ∪ occupied L v) := by sorry
-- §8 Two ties in distinct blocks force the final letters up to exchange.
theorem anchors {r s : Fin L.length}
    (bad : Bad L (appendLetter u i) (appendLetter v j))
    (hr : r ∈ level L u v 0) (hs : s ∈ level L u v 0)
    (d : (L.get r).2.2 ≠ (L.get s).2.2) :
    (i = (L.get r).2.2 ∧ j = (L.get s).2.2) ∨
      (j = (L.get r).2.2 ∧ i = (L.get s).2.2) := by sorry
-- §8 In a nonempty array a rejected pair has distinct endpoints.
theorem bad_ne (nonempty : L ≠ []) (h : Bad L x y) : x ≠ y := by sorry
-- §8 Both rejection branches agree with literal Hamming distances.
theorem reject_iff : Reject L u v i j ↔ Bad L (appendLetter u i) (appendLetter v j) := by sorry
-- §8 Success means absence of an outside pair without a witness.
theorem success_iff {a b c : ℕ} :
    EqualList a b c L ↔ ∀ x y, Inside a b c x → Inside a b c y → ¬ Bad L x y := by sorry
-- §8 Testing all projected cells and last letters is necessary and sufficient.
theorem projection_iff {a b c : ℕ} :
    EqualList a b c L ↔ ∀ (u v : Cell) (i j : ℕ),
      Inside a b c (appendLetter u i) → Inside a b c (appendLetter v j) →
        ¬ Reject L u v i j := by sorry

abbrev Axis := Fin 3
def coord (x : Row) (k : Axis) : ℕ :=
  if k.val = 0 then x.1 else if k.val = 1 then x.2.1 else x.2.2
def exhausted (s n : Row) : Finset Axis :=
  Finset.univ.filter fun k => coord n k = coord s k
def usesSpare (s x y : Row) : Finset Axis :=
  Finset.univ.filter fun k => coord x k = coord s k ∨ coord y k = coord s k
abbrev Full (s x : Row) : Prop := Inside (s.1+1) (s.2.1+1) (s.2.2+1) x
abbrev Reduced (s n x : Row) : Prop :=
  Inside (min n.1 (s.1+1)) (min n.2.1 (s.2.1+1)) (min n.2.2 (s.2.2+1)) x
def Recorded (L : List Row) (s : Row) (U : Finset Axis) : Prop :=
  ∃ x y, Full s x ∧ Full s y ∧ x ≠ y ∧ x ∉ L ∧ y ∉ L ∧
    (∀ z ∈ L, total x z ≠ total y z) ∧ U = usesSpare s x y
variable {s n : Row}

-- §8 A pair survives restriction exactly when its spare axes avoid exhaustion.
theorem reduced_pair_iff (fit : ∀ k, coord s k ≤ coord n k) :
    Reduced s n x ∧ Reduced s n y ↔
      Full s x ∧ Full s y ∧ Disjoint (usesSpare s x y) (exhausted s n) := by sorry
-- §8 Every recorded set of spare axes must meet the exhaustion set.
theorem exhaustion_iff (nonempty : L ≠ [])
    (bound : ∀ z ∈ L, Inside s.1 s.2.1 s.2.2 z)
    (fit : ∀ k, coord s k ≤ coord n k) :
    EqualList n.1 n.2.1 n.2.2 L ↔
      ∀ U, Recorded L s U → ¬ Disjoint U (exhausted s n) := by sorry
-- §8 The exhaustion test characterizes equalizers of the original finite box.
theorem equalizes_iff {a b c : ℕ} (S : Finset (Point a b c))
    (seen : S.image Boxes.encode = L.toFinset) (nonempty : L ≠ [])
    (bound : ∀ z ∈ L, Inside s.1 s.2.1 s.2.2 z)
    (fit : ∀ k, coord s k ≤ coord (a,b,c) k) :
    Equalizes S ↔ ∀ U, Recorded L s U → ¬ Disjoint U (exhausted s (a,b,c)) := by sorry
-- §8 The projected search needs at most one spare letter per coordinate.
theorem equalizes_projection_iff {a b c : ℕ} (S : Finset (Point a b c))
    (seen : S.image Boxes.encode = L.toFinset) (nonempty : L ≠ [])
    (bound : ∀ z ∈ L, Inside s.1 s.2.1 s.2.2 z) :
    Equalizes S ↔ ∀ (u v : Cell) (i j : ℕ),
      Reduced s (a,b,c) (appendLetter u i) → Reduced s (a,b,c) (appendLetter v j) →
        ¬ Reject L u v i j := by sorry
end Projection
end Hamming
