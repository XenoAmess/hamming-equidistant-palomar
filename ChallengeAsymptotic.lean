module
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Hamming
open scoped Classical
section
abbrev Point (a b c : ℕ) := Fin a × Fin b × Fin c
variable {a b c : ℕ}
def dist (x y : Point a b c) : ℕ := (if x.1 = y.1 then 0 else 1) + (if x.2.1 = y.2.1 then 0 else 1) + (if x.2.2 = y.2.2 then 0 else 1)
def Equalizes (S : Finset (Point a b c)) : Prop := ∀ x ∉ S, ∀ y ∉ S, x ≠ y → ∃ z ∈ S, dist x z = dist y z
def Exact (a b c k : ℕ) : Prop := (∃ S : Finset (Point a b c), Equalizes S ∧ S.card = k) ∧ (∀ S : Finset (Point a b c), Equalizes S → k ≤ S.card)
def value (a b c : ℕ) : ℕ := if a = 2 then b*c else if a ≤ 4 then a+4 else if a ≤ 6 then 9 else 7
namespace Diagonal
variable {S : Finset (Point a b c)}
-- §3 Seven rows with three injective projections suffice.
theorem sufficient (hk : S.card = 7) (h₁ : Set.InjOn (fun z : Point a b c => z.1) S) (h₂ : Set.InjOn (fun z : Point a b c => z.2.1) S)
    (h₃ : Set.InjOn (fun z : Point a b c => z.2.2) S) : Equalizes S := by sorry
end Diagonal
-- §1 and §3 The seven-row projection criterion.
theorem seven_iff {a b c : ℕ} (ha : 7 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (S : Finset (Point a b c)) (hk : S.card = 7) :
    Equalizes S ↔ Set.InjOn (fun z : Point a b c => z.1) S ∧ Set.InjOn (fun z : Point a b c => z.2.1) S ∧
      Set.InjOn (fun z : Point a b c => z.2.2) S := by sorry
-- §1 and §3 Number of equalizing seven-element subsets.
theorem seven_count {a b c : ℕ} (ha : 7 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) : Fintype.card {S : Finset (Point a b c) // S.card = 7 ∧ Equalizes S} =
      (Nat.factorial 7)^2 * a.choose 7 * b.choose 7 * c.choose 7 := by sorry
-- §1 and §3 Characterization under the defining minimum condition.
theorem seven_minimum_iff {a b c : ℕ} (ha : 7 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (S : Finset (Point a b c)) :
    (Equalizes S ∧ ∀ T : Finset (Point a b c), Equalizes T → S.card ≤ T.card) ↔ S.card = 7 ∧ Set.InjOn (fun z : Point a b c => z.1) S ∧
        Set.InjOn (fun z : Point a b c => z.2.1) S ∧ Set.InjOn (fun z : Point a b c => z.2.2) S := by sorry
-- §1 and §3 Labelled minimum sets on three large alphabets.
theorem seven_minimum_count {a b c : ℕ} (ha : 7 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) : Fintype.card {S : Finset (Point a b c) // Equalizes S ∧
      ∀ T : Finset (Point a b c), Equalizes T → S.card ≤ T.card} = (Nat.factorial 7)^2 * a.choose 7 * b.choose 7 * c.choose 7 := by sorry
end
namespace Injective
abbrev Tail {r : ℕ} (b : Fin r → ℕ) := (i : Fin r) → Fin (b i)
abbrev Word (a : ℕ) {r : ℕ} (b : Fin r → ℕ) := Fin a × Tail b
variable {a k r : ℕ} {b : Fin r → ℕ}
def dist (x y : Word a b) : ℕ := (if x.1 = y.1 then 0 else 1) + (Finset.univ.filter fun i => x.2 i ≠ y.2 i).card
def Equalizes (R : Fin k → Word a b) : Prop := ∀ x y, (∀ t, x ≠ R t) → (∀ t, y ≠ R t) → x ≠ y → ∃ t, dist x (R t) = dist y (R t)
def Columns (R : Fin k → Word a b) : Prop := ∀ i, Function.Injective fun t => (R t).2 i
def rows (R : Fin k → Word a b) (α : Fin a) : Finset (Fin k) := Finset.univ.filter fun t => α = (R t).1
def count (R : Fin k → Word a b) (α : Fin a) : ℕ := (rows R α).card
def Bound (R : Fin k → Word a b) : Prop := ∀ α β : Fin a, α ≠ β → count R α + count R β ≤ k - 2*(r+1) + 1
def others (R : Fin k → Word a b) (α β : Fin a) : Finset (Fin k) := Finset.univ \ (rows R α ∪ rows R β)
def touched (R : Fin k → Word a b) (z : Tail b) : Finset (Fin k) := Finset.univ.filter fun t => ∃ i, z i = (R t).2 i
-- §7 Size of the complement of two letter classes.
theorem card_others (R : Fin k → Word a b) {α β : Fin a} (ne : α ≠ β) : (others R α β).card = k - (count R α + count R β) := by sorry
-- §7 At most r rows match a prescribed suffix.
theorem touched_le {R : Fin k → Word a b} (inj : Columns R) (z : Tail b) : (touched R z).card ≤ r := by sorry
-- §7 A suffix with no matches has full distance.
theorem suffix_full (R : Fin k → Word a b) (z : Tail b) (t : Fin k) :
    (Finset.univ.filter fun i => z i ≠ (R t).2 i).card = r ↔ t ∉ touched R z := by sorry
-- §7 Full distance in every coordinate.
theorem dist_full (R : Fin k → Word a b) (x : Word a b) (t : Fin k) : dist x (R t) = r+1 ↔ x.1 ≠ (R t).1 ∧ t ∉ touched R x.2 := by sorry
-- §7 Sufficiency of the two-letter bound.
theorem sufficient {R : Fin k → Word a b} (hk : 2*(r+1)+1 ≤ k) (inj : Columns R) (bound : Bound R) : Equalizes R := by sorry
-- §7 Realization of prescribed matches in the suffix.
theorem realize {R : Fin k → Word a b} (inj : Columns R) (X : Finset (Fin k))
    (h : 0 < X.card) (hr : X.card ≤ r) : ∃ z, touched R z = X := by sorry
-- §7 An outside word from its prescribed matches.
theorem outside {R : Fin k → Word a b} (inj : Columns R) (α : Fin a) {X : Finset (Fin k)} (z : Tail b) (hz : touched R z = X)
    (ho : 1 < X.card ∨ ∃ t ∈ X, α ≠ (R t).1) : ∀ t, (α,z) ≠ R t := by sorry
-- §7 Construction of an outside pair without a witness.
theorem block {R : Fin k → Word a b} (inj : Columns R) {α β : Fin a} (ne : α ≠ β) (X Y : Finset (Fin k)) (hx : 0 < X.card) (hx' : X.card ≤ r)
    (hy : 0 < Y.card) (hy' : Y.card ≤ r) (ox : 1 < X.card ∨ ∃ t ∈ X, α ≠ (R t).1) (oy : 1 < Y.card ∨ ∃ t ∈ Y, β ≠ (R t).1)
    (part : ∀ t, (α ≠ (R t).1 ∧ t ∉ X) ↔ ¬(β ≠ (R t).1 ∧ t ∉ Y)) : ¬ Equalizes R := by sorry
-- §7 Failure when the two classes contain every row.
theorem no_other {R : Fin k → Word a b} (inj : Columns R) {α β : Fin a} (ne : α ≠ β) (hr : 2 ≤ r) (hk : 2 ≤ k)
    (h : (others R α β).card = 0) : ¬ Equalizes R := by sorry
-- §7 Failure with a single remaining row.
theorem one_other {R : Fin k → Word a b} (inj : Columns R) {α β : Fin a} (ne : α ≠ β) (hr : 2 ≤ r) (h : (others R α β).card = 1)
    (ha : 2 ≤ count R α) : ¬ Equalizes R := by sorry
-- §7 Failure with two to 2r remaining rows.
theorem many_others {R : Fin k → Word a b} (inj : Columns R) {α β : Fin a} (ne : α ≠ β) (hr : 2 ≤ r) (h : 2 ≤ (others R α β).card)
    (hl : (others R α β).card ≤ 2*r) : ¬ Equalizes R := by sorry
-- §7 Necessity of the bound.
theorem necessary {R : Fin k → Word a b} (hr : 2 ≤ r) (hk : 2*(r+1)+1 ≤ k) (inj : Columns R) (he : Equalizes R) : Bound R := by sorry
-- §7 Theorem 8 for indexed rows in an arbitrary mixed product.
theorem equalizes_iff {R : Fin k → Word a b} (hr : 2 ≤ r) (hk : 2*(r+1)+1 ≤ k) (inj : Columns R) : Equalizes R ↔ Bound R := by sorry
-- §7 Theorem 8 for unordered sets.
theorem finset_iff (S : Finset (Word a b)) (hr : 2 ≤ r) (hk : 2*(r+1)+1 ≤ S.card) (inj : ∀ i, Set.InjOn (fun z : Word a b => z.2 i) ↑S) :
    (∀ x ∉ S, ∀ y ∉ S, x ≠ y → ∃ z ∈ S, dist x z = dist y z) ↔ (∀ α β : Fin a, α ≠ β →
      (S.filter fun z => α = z.1).card + (S.filter fun z => β = z.1).card ≤ S.card - 2*(r+1) + 1) := by sorry
-- §7 A maximum multiplicity occurs.
theorem max_letter (R : Fin k → Word a b) (U : Finset (Fin a)) (hu : U.Nonempty) : ∃ α ∈ U, ∀ β ∈ U, count R β ≤ count R α := by sorry
-- §7 Reduction to the two largest multiplicities, allowing zeros.
theorem two_largest (R : Fin k → Word a b) (ha : 2 ≤ a) : ∃ α β : Fin a, α ≠ β ∧ (∀ γ, count R γ ≤ count R α) ∧
      (∀ γ, γ ≠ α → count R γ ≤ count R β) ∧ (Bound R ↔ count R α + count R β ≤ k - 2*(r+1) + 1) := by sorry
end Injective
namespace Changes
abbrev Letter := Fin 10 ⊕ Fin 6
abbrev Term := ℕ × Letter × Letter × Letter
def table7 : List Term := [
  (729, Sum.inl 3, Sum.inl 3, Sum.inr 3), (729, Sum.inl 3, Sum.inr 3, Sum.inl 3), (729, Sum.inr 3, Sum.inl 3, Sum.inl 3),
  (26244, Sum.inl 3, Sum.inr 3, Sum.inr 3), (26244, Sum.inr 3, Sum.inl 3, Sum.inr 3), (26244, Sum.inr 3, Sum.inr 3, Sum.inl 3),
  (39123, Sum.inr 3, Sum.inr 3, Sum.inr 3), (36, Sum.inr 3, Sum.inr 3, Sum.inr 4), (36, Sum.inr 3, Sum.inr 4, Sum.inr 3),
  (36, Sum.inr 4, Sum.inr 3, Sum.inr 3), (48600, Sum.inr 3, Sum.inl 5, Sum.inl 5), (48600, Sum.inl 5, Sum.inr 3, Sum.inl 5),
  (48600, Sum.inl 5, Sum.inl 5, Sum.inr 3)]
def table8 : List Term := [
  (2304, Sum.inl 3, Sum.inl 3, Sum.inr 4), (2304, Sum.inl 3, Sum.inr 4, Sum.inl 3), (2304, Sum.inr 4, Sum.inl 3, Sum.inl 3),
  (153600, Sum.inr 4, Sum.inl 5, Sum.inl 5), (153600, Sum.inl 5, Sum.inr 4, Sum.inl 5), (153600, Sum.inl 5, Sum.inl 5, Sum.inr 4)]
def table9 : List Term := [
  (20844, Sum.inl 3, Sum.inl 3, Sum.inl 3), (6165, Sum.inl 3, Sum.inl 3, Sum.inr 5), (6165, Sum.inl 3, Sum.inr 5, Sum.inl 3),
  (6165, Sum.inr 5, Sum.inl 3, Sum.inl 3), (362880, Sum.inl 3, Sum.inl 3, Sum.inl 9), (362880, Sum.inl 3, Sum.inl 9, Sum.inl 3),
  (362880, Sum.inl 9, Sum.inl 3, Sum.inl 3), (60480, Sum.inl 3, Sum.inl 4, Sum.inl 7), (60480, Sum.inl 3, Sum.inl 7, Sum.inl 4),
  (60480, Sum.inl 4, Sum.inl 3, Sum.inl 7), (60480, Sum.inl 4, Sum.inl 7, Sum.inl 3), (60480, Sum.inl 7, Sum.inl 3, Sum.inl 4),
  (60480, Sum.inl 7, Sum.inl 4, Sum.inl 3), (21600, Sum.inl 3, Sum.inl 5, Sum.inl 5), (21600, Sum.inl 5, Sum.inl 3, Sum.inl 5),
  (21600, Sum.inl 5, Sum.inl 5, Sum.inl 3), (10800, Sum.inl 3, Sum.inr 5, Sum.inr 5), (10800, Sum.inr 5, Sum.inl 3, Sum.inr 5),
  (10800, Sum.inr 5, Sum.inr 5, Sum.inl 3), (3175200, Sum.inl 3, Sum.inl 7, Sum.inl 7), (3175200, Sum.inl 7, Sum.inl 3, Sum.inl 7),
  (3175200, Sum.inl 7, Sum.inl 7, Sum.inl 3), (411000, Sum.inl 5, Sum.inl 5, Sum.inr 5), (411000, Sum.inl 5, Sum.inr 5, Sum.inl 5),
  (411000, Sum.inr 5, Sum.inl 5, Sum.inl 5), (41150592000, Sum.inl 5, Sum.inl 9, Sum.inl 9), (41150592000, Sum.inl 9, Sum.inl 5, Sum.inl 9),
  (41150592000, Sum.inl 9, Sum.inl 9, Sum.inl 5), (54000, Sum.inr 5, Sum.inr 5, Sum.inr 5), (362880000, Sum.inl 6, Sum.inl 6, Sum.inl 7),
  (362880000, Sum.inl 6, Sum.inl 7, Sum.inl 6), (362880000, Sum.inl 7, Sum.inl 6, Sum.inl 6), (3483648000, Sum.inl 6, Sum.inl 6, Sum.inl 8),
  (3483648000, Sum.inl 6, Sum.inl 8, Sum.inl 6), (3483648000, Sum.inl 8, Sum.inl 6, Sum.inl 6), (5225472000, Sum.inl 6, Sum.inl 6, Sum.inl 9),
  (5225472000, Sum.inl 6, Sum.inl 9, Sum.inl 6), (5225472000, Sum.inl 9, Sum.inl 6, Sum.inl 6), (30989952000, Sum.inl 6, Sum.inl 7, Sum.inl 7),
  (30989952000, Sum.inl 7, Sum.inl 6, Sum.inl 7), (30989952000, Sum.inl 7, Sum.inl 7, Sum.inl 6), (146313216000, Sum.inl 6, Sum.inl 7, Sum.inl 8),
  (146313216000, Sum.inl 6, Sum.inl 8, Sum.inl 7), (146313216000, Sum.inl 7, Sum.inl 6, Sum.inl 8), (146313216000, Sum.inl 7, Sum.inl 8, Sum.inl 6),
  (146313216000, Sum.inl 8, Sum.inl 6, Sum.inl 7), (146313216000, Sum.inl 8, Sum.inl 7, Sum.inl 6), (146313216000, Sum.inl 6, Sum.inl 7, Sum.inl 9),
  (146313216000, Sum.inl 6, Sum.inl 9, Sum.inl 7), (146313216000, Sum.inl 7, Sum.inl 6, Sum.inl 9), (146313216000, Sum.inl 7, Sum.inl 9, Sum.inl 6),
  (146313216000, Sum.inl 9, Sum.inl 6, Sum.inl 7), (146313216000, Sum.inl 9, Sum.inl 7, Sum.inl 6), (536481792000, Sum.inl 6, Sum.inl 8, Sum.inl 8),
  (536481792000, Sum.inl 8, Sum.inl 6, Sum.inl 8), (536481792000, Sum.inl 8, Sum.inl 8, Sum.inl 6), (438939648000, Sum.inl 6, Sum.inl 8, Sum.inl 9),
  (438939648000, Sum.inl 6, Sum.inl 9, Sum.inl 8), (438939648000, Sum.inl 8, Sum.inl 6, Sum.inl 9), (438939648000, Sum.inl 8, Sum.inl 9, Sum.inl 6),
  (438939648000, Sum.inl 9, Sum.inl 6, Sum.inl 8), (438939648000, Sum.inl 9, Sum.inl 8, Sum.inl 6), (329204736000, Sum.inl 6, Sum.inl 9, Sum.inl 9),
  (329204736000, Sum.inl 9, Sum.inl 6, Sum.inl 9), (329204736000, Sum.inl 9, Sum.inl 9, Sum.inl 6)]
def diagonal : List Term := [(25401600, Sum.inl 7, Sum.inl 7, Sum.inl 7)]
def table (m : ℕ) : List Term :=
  if m ≤ 3 then table7 else if m = 4 then table8 else if m ≤ 6 then table9 else diagonal
def basis (x i : ℕ) : Letter → ℕ
  | .inl r => if i ≤ r.val then x.choose (r.val-i) else 0
  | .inr r => if i = 0 ∧ x = r.val then 1 else 0
def sumTerms (T : List Term) (x y n i j h : ℕ) : ℕ := (T.map fun t => t.1 * basis x i t.2.1 * basis y j t.2.2.1 * basis n h t.2.2.2).sum
def F (x y n i j h : ℕ) : ℕ := sumTerms (table (min (min x y) n)) x y n i j h
def count (x y n : ℕ) : ℕ := F x y n 0 0 0
end Changes
namespace Density
def Near (u v e : ℕ) : Prop := u ≤ v + e ∧ v ≤ u + e
def Limit (N : ℕ → ℕ → ℕ) (a k p q : ℕ) : Prop := 0 < q ∧ ∀ r : ℕ, 0 < r → ∃ M, ∀ b c : ℕ, M ≤ b → M ≤ c →
    let D := (a*b*c).choose k
    0 < D ∧ r * (N b c * q) < r * (p * D) + q * D ∧ r * (p * D) < r * (N b c * q) + q * D
def rows (a : ℕ) := value a a a
def leading (a : ℕ) := if a ≤ 4 then 0 else if a = 5 then 5 * (Nat.factorial 9 / 2^4)
  else if a = 6 then 30 * (Nat.factorial 9 / 2^4) + 20 * (Nat.factorial 9 / 2^3) else a.descFactorial 7
def Fits {a k : ℕ} (f : Fin k → Fin a) : Prop := ∀ α β : Fin a, α ≠ β →
    (Finset.univ.filter fun t => α = f t).card + (Finset.univ.filter fun t => β = f t).card ≤ k - 6 + 1
noncomputable def words (a k : ℕ) := Fintype.card {f : Fin k → Fin a // Fits f}
noncomputable def equalizerCount (a k b c : ℕ) := Fintype.card {S : Finset (Point a b c) // S.card = k ∧ Equalizes S}
noncomputable def minimumCount (a b c : ℕ) := Fintype.card {S : Finset (Point a b c) // Equalizes S ∧
    ∀ T : Finset (Point a b c), Equalizes T → S.card ≤ T.card}
def distinctColumns {a b c k : ℕ} (R : Fin k → Point a b c) := Function.Injective (fun i => (R i).2.1) ∧ Function.Injective (fun i => (R i).2.2)
noncomputable def collisions (a b c k : ℕ) := Fintype.card {R : Fin k → Point a b c // ¬ distinctColumns R}
noncomputable def distinctRows (a b c k : ℕ) := Fintype.card {R : Fin k → Point a b c // Function.Injective R}
def tabulate (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => 0 ^ n
  | a+1, n, u =>
    ((List.range (n+1)).map fun j => n.choose j * if j ≤ u then tabulate p a (n-j) (min u (p-j)) else 0).sum
open Finset
variable {a b c : ℕ}
def occurrences (f : Fin 9 → Fin a) (i : Fin a) := (univ.filter fun t => i = f t).card
def letters (f : Fin 9 → Fin a) (m : ℕ) := univ.filter fun i => occurrences f i = m
def profile (f : Fin 9 → Fin a) (p q : ℕ) := (∀ i, occurrences f i ≤ 2) ∧ (letters f 2).card = p ∧ (letters f 1).card = q
def assignments (a p q : ℕ) : Finset ((_s : Finset (Fin a)) × Finset (Fin a)) := (powersetCard p univ).sigma fun s => powersetCard q sᶜ
variable {k p q : ℕ}
section
variable {α : Type} [DecidableEq α]
-- §7 Ordering any selected family of k-element subsets.
theorem arrays [Fintype α] (k : ℕ) (P : Finset α → Prop) : Fintype.card {f : Fin k → α // Function.Injective f ∧ P (Finset.univ.image f)} =
      k.factorial * Fintype.card {S : Finset α // S.card = k ∧ P S} := by sorry
end
-- §7 One-column falling factorial estimate.
theorem falling {m n : ℕ} (hm : m ≤ n) (k : ℕ) : Near (m * n.descFactorial k) (m * n^k) (k*k * n^k) := by sorry
-- §7 Two-column falling factorial estimate.
theorem falling_pair {b c m : ℕ} (mb : m ≤ b) (mc : m ≤ c) (k : ℕ) :
    Near (m*(b.descFactorial k*c.descFactorial k)) (m*(b*c)^k) ((2*k*k)*(b*c)^k) := by sorry
-- §7 Exact number of samples with a collision.
theorem collisions_count (a b c k : ℕ) : collisions a b c k = a^k * ((b*c)^k - b.descFactorial k * c.descFactorial k) := by sorry
-- §7 Union bound for the last two columns.
theorem collision_probability (a b c k : ℕ) : b*c * collisions a b c k ≤ k.choose 2 * (b+c) * (a*b*c)^k := by sorry
-- §7 Uniform subset after conditioning on distinct rows.
theorem uniform {a b c k : ℕ} (S : Finset (Point a b c)) (hk : S.card = k) : Fintype.card {R : Fin k → Point a b c //
      Function.Injective R ∧ Finset.univ.image R = S} = k.factorial := by sorry
-- §7 Counting ordered samples of distinct rows.
theorem distinct_count (a b c k : ℕ) : distinctRows a b c k = (a*b*c).descFactorial k := by sorry
-- §7 The probability of distinct rows tends to one.
theorem conditioning (a k : ℕ) (ha : 0 < a) : ∀ r : ℕ, 0 < r → ∃ M, ∀ b c : ℕ, M ≤ b → M ≤ c →
      let T := (a*b*c)^k
      0 < T ∧ distinctRows a b c k ≤ T ∧ r*T < r*distinctRows a b c k + T := by sorry
-- §7 Ordered distinct letters in a single column.
theorem injections (k n : ℕ) : Fintype.card {f : Fin k → Fin n // Function.Injective f} = n.descFactorial k := by sorry
-- §7 Error bounded by the collision count.
theorem collision_bound (a b c k : ℕ) (hk : 7 ≤ k) : Near (k.factorial * equalizerCount a k b c) (words a k * (b*c)^k)
      (a^k * ((b*c)^k - b.descFactorial k * c.descFactorial k)) := by sorry
-- §7 A uniform error estimate for independent growth.
theorem array_bound (a k : ℕ) (hk : 7 ≤ k) (b c m : ℕ) (mb : m ≤ b) (mc : m ≤ c) :
    Near (m * (k.factorial * equalizerCount a k b c)) (m * (words a k * (b*c)^k)) ((a^k * (2*k*k)) * (b*c)^k) := by sorry
-- §7 The density of all equalizers of fixed size k ≥ 7.
theorem equalizer_limit (a k : ℕ) (ha : 0 < a) (hk : 7 ≤ k) : Limit (equalizerCount a k) a k (words a k) (a^k) := by sorry
-- §7 First-column occupancy recurrence.
theorem words_eq {a : ℕ} (ha : 2 ≤ a) (k : ℕ) : words a k = tabulate (k-6+1) a k (k-6+1) := by sorry
-- §7 No admissible first column for a = 3.
theorem words3 : words 3 7 = 0 := by sorry
-- §7 No admissible first column for a = 4.
theorem words4 : words 4 8 = 0 := by sorry
-- §7 First columns over five letters.
theorem words5 : words 5 9 = 113400 := by sorry
-- §7 First columns over six letters.
theorem words6 : words 6 9 = 1587600 := by sorry
-- §7 Seven letters must all be distinct for a ≥ 7.
theorem fits_iff {a : ℕ} (ha : 7 ≤ a) (f : Fin 7 → Fin a) : Fits f ↔ Function.Injective f := by sorry
-- §7 Total multiplicity for nine rows.
theorem occurrences_total (f : Fin 9 → Fin a) : ∑ i, occurrences f i = 9 := by sorry
-- §7 Multiplicity bound for five or six letters.
theorem at_most_two (ha : 5 ≤ a) (hb : a ≤ 6) (f : Fin 9 → Fin a) (hf : Fits f) (i : Fin a) : occurrences f i ≤ 2 := by sorry
-- §7 The two admissible multiplicity patterns.
theorem profiles (ha : 5 ≤ a) (hb : a ≤ 6) (f : Fin 9 → Fin a) : Fits f ↔ profile f 4 1 ∨ (a = 6 ∧ profile f 3 3) := by sorry
-- §7 Selection of the single and double letters.
theorem profile_iff (f : Fin 9 → Fin a) : profile f p q ↔ (∀ i, occurrences f i ≤ 2) ∧ ⟨letters f 2,letters f 1⟩ ∈ assignments a p q := by sorry
-- §7 Count assignments of letters to multiplicities.
theorem assignment_count (a p q : ℕ) : (assignments a p q).card = a.choose p * (a-p).choose q := by sorry
-- §7 The three assignment counts 5, 30 and 20.
theorem assignment_counts : (assignments 5 4 1).card = 5 ∧ (assignments 6 4 1).card = 30 ∧ (assignments 6 3 3).card = 20 := by sorry
-- §7 Every assigned pattern occurs.
theorem assignments_realized {s t : Finset (Fin a)} (htot : 2*p+q=9) (h : ⟨s,t⟩ ∈ assignments a p q) :
    ∃ f : Fin 9 → Fin a, profile f p q ∧ letters f 2 = s ∧ letters f 1 = t := by sorry
-- §7 Multinomial totals over five and six letters.
theorem profile_totals : words 5 9 = (assignments 5 4 1).card * (Nat.factorial 9 / 2^4) ∧
    words 6 9 = (assignments 6 4 1).card * (Nat.factorial 9 / 2^4) + (assignments 6 3 3).card * (Nat.factorial 9 / 2^3) := by sorry
-- §7 Eventual dimension with no order imposed on b and c.
theorem dimension_rows (ha : 3 ≤ a) (hb : a ≤ b) (hc : a ≤ c) : Exact a b c (rows a) := by sorry
-- §7 Passage to fixed-size sets in the counting argument.
theorem minimumCount_eq (ha : 3 ≤ a) (hb : a ≤ b) (hc : a ≤ c) : minimumCount a b c = equalizerCount a (rows a) b c := by sorry
-- §7 First-column counts in all four regimes.
theorem leading_eq (a : ℕ) (ha : 3 ≤ a) : words a (rows a) = leading a := by sorry
-- §7 Corollary 9 for the defining family of minimum sets.
theorem minimum_limit (a : ℕ) (ha : 3 ≤ a) : Limit (minimumCount a) a (rows a) (leading a) (a^rows a) := by sorry
-- §7 Corollary 9 independently from Table 2.
theorem formula_limit (a : ℕ) (ha : 3 ≤ a) : Limit (Changes.count a) a (rows a) (leading a) (a^rows a) := by sorry
end Density
end Hamming
