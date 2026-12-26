module
public import Hamming.BoardBound
public import Hamming.Placement
public import Hamming.Geometry
public import Hamming.Flags.F0
public import Hamming.Flags.F13
public import Hamming.Flags.F16
public import Mathlib.Algebra.Field.Rat

@[expose] public section
namespace Hamming.Examples
variable {a b c : ℕ}

open Binary

-- §2 Either constant matrix attains the bound on a board with both sides at least three.
theorem constant_board (hb : 3 ≤ b) (hc : 3 ≤ c) (t : Fin 2) :
    let S := transversal (fun _ : Cell b c => t)
    Equalizes S ∧ S.card = b*c := by
  refine ⟨(large_iff hb hc _).mpr ?_, card_transversal _⟩
  rintro ⟨_, _, _, _, h0, h1, _⟩
  exact (show (0 : Fin 2) ≠ 1 by decide) (h0.symm.trans h1)

-- §2 Either constant first row and its complement work when there are at least three columns.
theorem constant_first (hc : 3 ≤ c) (t : Fin 2) :
    let S := transversal (fun u : Cell 2 c => if u.1 = 0 then t else other t)
    Equalizes S ∧ S.card = 2*c := by
  refine ⟨(two_iff _).mpr ⟨?_, (noTwice_iff _).mpr ?_⟩, card_transversal _⟩
  · intro j
    simpa using (other_eq t (other t)).mp rfl
  · intro j k hj _
    obtain ⟨i,hj',hk'⟩ := third hc hj
    exact ⟨i,hj',hk',rfl⟩

-- §2 The two rows 01 and 10 give the four-element example.
theorem alternating :
    let S := transversal (fun u : Cell 2 2 => if u.1 = u.2 then 0 else 1)
    Equalizes S ∧ S.card = 4 := by
  refine ⟨(two_iff _).mpr ⟨?_, (noTwice_iff _).mpr ?_⟩, card_transversal _⟩
  · intro j
    simp only
    split <;> split <;> omega
  · intro j k hj hf
    simp only at hf
    split at hf <;> split at hf <;> omega

def rate (b c : ℕ) : ℚ :=
  ((b*(b-1)*(c*(c-1)) : ℕ) : ℚ) / ((2^((2*b-3)+(2*c-3)) : ℕ) : ℚ)

def ratio (b : ℕ) : ℚ := ((b+1 : ℕ) : ℚ) / ((4*(b-1) : ℕ) : ℚ)

private theorem frac_le (u v m n : ℕ) (hv : 0 < v) (hn : 0 < n) (h : u*n ≤ m*v) :
    (u : ℚ) / v ≤ (m : ℚ) / n := by
  apply Rat.not_lt.mp
  intro bad
  rw [Rat.div_lt_iff (Rat.natCast_pos.mpr hn), div_mul_eq_mul_div,
    Rat.lt_div_iff (Rat.natCast_pos.mpr hv), ← Rat.natCast_mul,
    ← Rat.natCast_mul, Rat.natCast_lt_natCast] at bad
  exact Nat.not_lt.mpr h bad

-- §2 The union bound controls the fraction of binary boards that fail.
theorem fraction_bound (hb : 3 ≤ b) (hc : 3 ≤ c) :
    ((2^(b*c) - number b c : ℕ) : ℚ) / ((2^(b*c) : ℕ) : ℚ) ≤ rate b c := by
  have d : (2*b-3)+(2*c-3) ≤ b*c := by
    have := Nat.mul_le_mul_left (c-2) (show 2 ≤ b by omega)
    rw [Nat.mul_comm (c-2) b, Nat.mul_sub, Nat.sub_mul, Nat.mul_comm c 2, Nat.mul_comm b 2] at this
    omega
  have h := Nat.sub_le_iff_le_add'.mpr (union_bound hb hc)
  apply frac_le _ _ _ _ (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  apply (Nat.mul_le_mul_right _ h).trans
  rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel d]

-- §2 Increasing a side multiplies the bound by a factor of at most one half.
theorem ratio_half (hb : 3 ≤ b) : ratio b ≤ 1/2 := by
  exact frac_le (b+1) (4*(b-1)) 1 2 (by omega) (by decide) (by omega)

private theorem rate_swap (b c : ℕ) : rate b c = rate c b := by
  unfold rate
  rw [Nat.mul_comm (b*(b-1)), Nat.add_comm (2*b-3)]

-- §2 Exact multiplier for one more row.
theorem rate_row (hb : 3 ≤ b) (c : ℕ) : rate (b+1) c = rate b c * ratio b := by
  unfold rate ratio
  rw [div_mul_div_comm, ← Rat.natCast_mul, ← Rat.natCast_mul]
  apply (div_eq_div_iff (Rat.natCast_eq_zero_iff.not.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide))))
    (Rat.natCast_eq_zero_iff.not.mpr (Nat.mul_ne_zero (Nat.ne_of_gt (Nat.pow_pos (by decide)))
      (by omega)))).mpr
  rw [← Rat.natCast_mul, ← Rat.natCast_mul, Rat.natCast_inj, Nat.add_sub_cancel,
    show (2*(b+1)-3)+(2*c-3) = ((2*b-3)+(2*c-3))+2 by omega, Nat.pow_add 2 _ 2, show 2^2=4 by decide]
  ac_rfl

-- §2 Exact multiplier for one more column.
theorem rate_col (b : ℕ) (hc : 3 ≤ c) : rate b (c+1) = rate b c * ratio c := by
  rw [rate_swap b (c+1), rate_row hc, rate_swap c b]

private theorem decrease {m : ℕ} (hm : 3 ≤ m) (h : m ≤ b) (c : ℕ) :
    rate b c ≤ rate m c := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have h := hm.trans hn
    have p : 0 ≤ rate n c := Rat.div_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
    have q := Rat.mul_le_mul_of_nonneg_left ((ratio_half h).trans (by decide +kernel : (1/2 : ℚ) ≤ 1)) p
    rw [Rat.mul_one] at q
    rw [rate_row h]
    exact q.trans ih

private theorem off_corner (hb : 4 ≤ b) (hc : 3 ≤ c) : rate b c ≤ 9/32 := by
  apply (decrease (by decide) hb c).trans
  rw [rate_swap]
  exact (decrease (by decide) hc 4).trans (by decide +kernel)

-- §2 The value at (3,3) and the uniform improvement everywhere else.
theorem rate_bounds : rate 3 3 = 9/16 ∧
    ∀ b c, 3 ≤ b → 3 ≤ c → (b,c) ≠ (3,3) → rate b c ≤ 9/32 := by
  refine ⟨by decide +kernel, ?_⟩
  intro b c hb hc h
  by_cases hb' : 4 ≤ b
  · exact off_corner hb' hc
  · rw [rate_swap]
    exact off_corner (by simp only [ne_eq, Prod.mk.injEq] at h; omega) hb

-- §3 A pair distinguished by all projections must cover every letter above its two cells.
theorem fiber_covers (S : Finset (Point a b c)) (ok : Equalizes S)
    (u v : Base a b) (ne : u ≠ v) (h : ∀ z ∈ S, projected u z ≠ projected v z) :
    ∀ i : Fin c, lift u i ∈ S ∨ lift v i ∈ S := by
  intro i
  by_cases hu : lift u i ∈ S
  · exact Or.inl hu
  by_cases hv : lift v i ∈ S
  · exact Or.inr hv
  have neq : lift u i ≠ lift v i := fun e => ne (congrArg (fun x : Point a b c => (x.1,x.2.1)) e)
  obtain ⟨z,hz,eq⟩ := ok _ hu _ hv neq
  exact (h z hz (Nat.add_right_cancel eq)).elim

def I (S : Finset (Point a b c)) (x : Point a b c) := S.filter fun z => x.1 = z.1
def J (S : Finset (Point a b c)) (x : Point a b c) := S.filter fun z => x.2.1 = z.2.1
def K (S : Finset (Point a b c)) (x : Point a b c) := S.filter fun z => x.2.2 = z.2.2
def score (x z : Point a b c) : ℕ :=
  (if x.1 = z.1 then 1 else 0) + (if x.2.1 = z.2.1 then 1 else 0) +
  (if x.2.2 = z.2.2 then 1 else 0)
def scores (S : Finset (Point a b c)) (x : Point a b c) (d : ℕ) :=
  S.filter fun z => score x z = d

-- §3 The match score complements the Hamming distance.
theorem score_dist (x z : Point a b c) : score x z + dist x z = 3 := by
  unfold score dist
  split_ifs <;> decide

-- §3 The triple intersection detects exactly the vertices to skip.
theorem skip_iff (S : Finset (Point a b c)) (x : Point a b c) :
    x ∈ S ↔ (I S x ∩ J S x ∩ K S x).Nonempty := by
  constructor
  · intro h
    exact ⟨x, by simp [I,J,K,h]⟩
  · rintro ⟨z,h⟩
    simp only [I,J,K,Finset.mem_inter,Finset.mem_filter] at h
    rw [show x = z from Prod.ext h.1.1.2 (Prod.ext h.1.2.2 h.2.2)]
    exact h.2.1

-- §3 For an outside vertex the three match classes use union, symmetric difference and intersections.
theorem score_classes (S : Finset (Point a b c)) (x : Point a b c) (hx : x ∉ S) :
    scores S x 0 = S \ (I S x ∪ J S x ∪ K S x) ∧
    scores S x 1 = symmDiff (symmDiff (I S x) (J S x)) (K S x) ∧
    scores S x 2 = (I S x ∩ J S x) ∪ (I S x ∩ K S x) ∪ (J S x ∩ K S x) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext z <;>
    simp only [scores, score, I, J, K, Finset.mem_filter, Finset.mem_union,
      Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff] <;> grind [Prod.ext]

-- §3 The test finds a witness exactly when corresponding match classes intersect.
theorem witness_iff (S : Finset (Point a b c)) (x y : Point a b c) (hx : x ∉ S) (_hy : y ∉ S) :
    (∃ z ∈ S, dist x z = dist y z) ↔ ∃ d ≤ 2, (scores S x d ∩ scores S y d).Nonempty := by
  constructor
  · rintro ⟨z,hz,e⟩
    have ex := score_dist x z
    have ey := score_dist y z
    have dx : x ≠ z := fun h => hx (h.symm ▸ hz)
    have lt : score x z ≤ 2 := by
      unfold score
      split_ifs <;> first | decide | exact (dx (by apply Prod.ext <;> grind [Prod.ext])).elim
    exact ⟨_, lt, z, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨hz, rfl⟩, Finset.mem_filter.mpr ⟨hz, by omega⟩⟩⟩
  · rintro ⟨d, _, z, h⟩
    simp only [Finset.mem_inter, scores, Finset.mem_filter] at h
    have := score_dist x z
    have := score_dist y z
    exact ⟨z, h.1.1, by omega⟩

def outsidePairs (S : Finset (Point a b c)) := Finset.powersetCard 2 Sᶜ

def failures (S : Finset (Point a b c)) :=
  (outsidePairs S).filter fun P => ¬∃ z ∈ S, ∀ x ∈ P, ∀ y ∈ P, score x z = score y z

private theorem pair_count (S : Finset (Point a b c)) :
    (outsidePairs S).card = (a * (b * c) - S.card).choose 2 := by
  simp only [outsidePairs, Finset.card_powersetCard, Finset.card_compl, Point,
    Fintype.card_prod, Fintype.card_fin]

private theorem no_failure {S : Finset (Point a b c)} (ok : Equalizes S) :
    (failures S).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hp
  simp only [failures, Finset.mem_filter] at hp
  obtain ⟨mem, bad⟩ := hp
  obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp mem
  obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp card
  obtain ⟨z,hz,e⟩ := ok x (Finset.mem_compl.mp (sub (by simp)))
    y (Finset.mem_compl.mp (sub (by simp))) ne
  have := score_dist x z
  have := score_dist y z
  exact bad ⟨z, hz, by simp [show score x z = score y z by omega]⟩

def rows₇ : Finset (Point 3 4 4) :=
  {(0,0,0),(1,0,0),(2,0,0),(0,1,0),(0,2,0),(0,0,1),(0,0,2)}
def rows₈ : Finset (Point 4 4 4) :=
  {(0,0,0),(1,0,0),(2,0,0),(3,0,0),(0,1,0),(0,2,0),(0,0,1),(0,0,2)}
def rows₉ : Finset (Point 4 4 4) :=
  {(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),(1,0,0),(1,1,1),(2,0,0)}

-- §3 The seven rows in the 3 by 4 by 4 box pass all 820 unordered outside pairs.
theorem seven_check : rows₇.card = 7 ∧ (outsidePairs rows₇).card = 820 ∧
    (failures rows₇).card = 0 ∧ Equalizes rows₇ := by
  have ok := (Boxes.placed (L := Flags.t1) rows₇ (Equiv.refl _)
    (fun _ _ => rfl) (by decide +kernel) (by decide)).mpr Flags.flag1_6
  have n : rows₇.card = 7 := by decide +kernel
  exact ⟨n, by rw [pair_count, n]; decide +kernel, no_failure ok, ok⟩

-- §3 The eight rows in the 4 by 4 by 4 box pass all 1540 unordered outside pairs.
theorem eight_check : rows₈.card = 8 ∧ (outsidePairs rows₈).card = 1540 ∧
    (failures rows₈).card = 0 ∧ Equalizes rows₈ := by
  let g : Point 4 4 4 ≃ Point 4 4 4 :=
    ⟨fun x => (x.2.2,x.2.1,x.1), fun x => (x.2.2,x.2.1,x.1), fun _ => rfl, fun _ => rfl⟩
  have iso : ∀ x y, dist (g x) (g y) = dist x y := by
    intro x y
    simp only [dist, g, Equiv.coe_fn_mk]
    ac_rfl
  have ok := (Boxes.placed (L := Flags.t137) rows₈ g iso
    (by unfold g; decide +kernel) (by decide)).mpr Flags.flag137_3
  have n : rows₈.card = 8 := by decide +kernel
  exact ⟨n, by rw [pair_count, n]; decide +kernel, no_failure ok, ok⟩

-- §3 The nine rows in the 4 by 4 by 4 box pass all 1485 unordered outside pairs.
theorem nine_check : rows₉.card = 9 ∧ (outsidePairs rows₉).card = 1485 ∧
    (failures rows₉).card = 0 ∧ Equalizes rows₉ := by
  have ok := (Boxes.placed (L := Flags.t161) rows₉ (Equiv.refl _)
    (fun _ _ => rfl) (by decide +kernel) (by decide)).mpr Flags.flag161_7
  have n : rows₉.card = 9 := by decide +kernel
  exact ⟨n, by rw [pair_count, n]; decide +kernel, no_failure ok, ok⟩

def sevenList : List Row :=
  [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,2,0),(1,0,0),(2,0,0)]

def permits (m : ℕ) : Prop :=
  EqualList (3+(m.testBit 0).toNat) (3+(m.testBit 1).toNat) (3+(m.testBit 2).toNat) sevenList

def maximal (m : ℕ) : Prop :=
  m < 8 ∧ permits m ∧ ∀ p < 8, permits p → m &&& p = m → p = m

-- §4 With three spare letters the two distinct outside words 003 and 331 have no witness.
theorem spare_failure : Inside 4 4 4 (0,0,3) ∧ Inside 4 4 4 (3,3,1) ∧
    (0,0,3) ≠ (3,3,1) ∧ (0,0,3) ∉ sevenList ∧ (3,3,1) ∉ sevenList ∧
    ∀ z ∈ sevenList, D (0,0,3) z ≠ D (3,3,1) z := by
  unfold Inside
  decide +kernel

-- §4 The seven rows allow every choice of at most two spare directions.
theorem admissible_flags (m : ℕ) (hm : m < 8) : permits m ↔ m ≠ 7 := by
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true Flags.flag1_0 (by decide)
  · exact iff_of_true Flags.flag1_1 (by decide)
  · exact iff_of_true Flags.flag1_2 (by decide)
  · exact iff_of_true Flags.flag1_3 (by decide)
  · exact iff_of_true Flags.flag1_4 (by decide)
  · exact iff_of_true Flags.flag1_5 (by decide)
  · exact iff_of_true Flags.flag1_6 (by decide)
  · refine iff_of_false ?_ (by decide)
    intro ok
    obtain ⟨hx,hy,_,nx,ny,h⟩ := spare_failure
    obtain ⟨z,hz,ex|ey|e⟩ := ok (0,0,3) (3,3,1) hx hy
    · exact nx (ex.symm ▸ hz)
    · exact ny (ey.symm ▸ hz)
    · exact h z hz e

-- §4 Exactly the three incomparable masks 3, 5 and 6 are maximal for this template.
theorem maximal_flags (m : ℕ) : maximal m ↔ m ∈ [3,5,6] := by
  have tab : ∀ i ∈ List.range 8, (i ≠ 7 ∧ ∀ p ∈ List.range 8,
      p ≠ 7 → i &&& p = i → p = i) ↔ i ∈ [3,5,6] := by decide +kernel
  by_cases hm : m < 8
  · rw [maximal, and_iff_right hm, admissible_flags m hm, ← tab m (List.mem_range.mpr hm)]
    simp only [List.mem_range]
    exact and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp =>
      imp_congr_left (admissible_flags p hp)
  · simp [maximal, hm]
    omega

end Hamming.Examples
