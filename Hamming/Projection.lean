module
public import Hamming.Placement

@[expose] public section
namespace Hamming.Projection

abbrev Cell := ℕ × ℕ

def appendLetter (u : Cell) (i : ℕ) : Row := (u.1, u.2, i)
def front (x : Row) : Cell := (x.1, x.2.1)

def score (u : Cell) (z : Row) : ℤ :=
  (if u.1 = z.1 then 1 else 0) + (if u.2 = z.2.1 then 1 else 0)

def total (x z : Row) : ℤ :=
  score (front x) z + (if x.2.2 = z.2.2 then 1 else 0)

def delta (u v : Cell) (z : Row) : ℤ := score u z - score v z

-- Positions are row indices. An unused letter has empty block.
def block (L : List Row) (i : ℕ) : Finset (Fin L.length) :=
  Finset.univ.filter fun r => i = (L.get r).2.2

def level (L : List Row) (u v : Cell) (d : ℤ) : Finset (Fin L.length) :=
  Finset.univ.filter fun r => delta u v (L.get r) = d

def occupied (L : List Row) (u : Cell) : Finset (Fin L.length) :=
  Finset.univ.filter fun r => score u (L.get r) = 2

def Bad (L : List Row) (x y : Row) : Prop :=
  x ∉ L ∧ y ∉ L ∧ ∀ z ∈ L, D x z ≠ D y z

variable {L : List Row} {u v : Cell} {i j : ℕ} {x y : Row}

theorem matches_distance (x z : Row) : total x z + (D x z : ℤ) = 3 := by
  unfold total front score D
  simp only
  split_ifs <;> decide

theorem matches_iff (x y z : Row) : total x z = total y z ↔ D x z = D y z := by
  have := matches_distance x z
  have := matches_distance y z
  omega

theorem delta_append (L : List Row) (u v : Cell) (i j : ℕ) (r : Fin L.length) :
    total (appendLetter u i) (L.get r) - total (appendLetter v j) (L.get r) =
      delta u v (L.get r) + (if r ∈ block L i then 1 else 0) -
        (if r ∈ block L j then 1 else 0) := by
  simp only [total, front, appendLetter, block, Finset.mem_filter, Finset.mem_univ,
    true_and, delta, Prod.eta]
  omega

theorem delta_common (u v : Cell) (i : ℕ) (z : Row) :
    total (appendLetter u i) z - total (appendLetter v i) z = delta u v z := by
  simp only [total, appendLetter, front, delta, Prod.eta]
  omega

/-- The two mask tests in the projected search, including the cells
occupied by a row of the array. The second mask exchanges u and v. -/
theorem avoid_iff (r : Fin L.length) :
    r ∈ level L u v (-1) ∪ occupied L u ↔
      (score u (L.get r) = 0 ∧ score v (L.get r) = 1) ∨
      (score u (L.get r) = 1 ∧ score v (L.get r) = 2) ∨
      score u (L.get r) = 2 := by
  have bounds (w : Cell) : 0 ≤ score w (L.get r) ∧ score w (L.get r) ≤ 2 := by
    unfold score
    split_ifs <;> decide
  have := bounds u
  have := bounds v
  simp only [level, occupied, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and]
  unfold delta
  omega

theorem avoid_swap (L : List Row) (u v : Cell) :
    level L u v 1 = level L v u (-1) := by
  ext r
  simp only [level, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold delta
  omega

theorem outside_iff :
    appendLetter u i ∉ L ↔ Disjoint (block L i) (occupied L u) := by
  have cell (z : Row) : score u z = 2 ↔ u.1 = z.1 ∧ u.2 = z.2.1 := by
    unfold score
    split_ifs <;> simp_all
  rw [Finset.disjoint_left, List.mem_iff_get]
  simp only [block, occupied, Finset.mem_filter, Finset.mem_univ, true_and, cell,
    appendLetter, Prod.ext_iff]
  grind

private theorem indexes (x y : Row) :
    (∀ z ∈ L, D x z ≠ D y z) ↔ ∀ r : Fin L.length,
      total x (L.get r) - total y (L.get r) ≠ 0 := by
  constructor
  · intro h r
    exact sub_ne_zero.mpr (mt (matches_iff ..).mp (h _ (L.get_mem r)))
  · intro h z hz
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hz
    exact mt (matches_iff ..).mpr (sub_ne_zero.mp (h r))

/-- For different last letters the two blocks are disjoint. A projected tie
must be broken and a discrepancy of either sign must not be cancelled. -/
theorem different_iff (h : i ≠ j) :
    (∀ z ∈ L, D (appendLetter u i) z ≠ D (appendLetter v j) z) ↔
      level L u v 0 ⊆ block L i ∪ block L j ∧
      Disjoint (block L i) (level L u v (-1)) ∧
      Disjoint (block L j) (level L u v 1) := by
  rw [indexes, Finset.subset_iff, Finset.disjoint_left, Finset.disjoint_left]
  simp only [delta_append, level, block, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro fail
    refine ⟨?_, ?_, ?_⟩
    · intro r e
      have := fail r
      split_ifs at this <;> omega
    · intro r e
      have := fail r
      split_ifs at this <;> omega
    · intro r e
      have := fail r
      split_ifs at this <;> omega
  · rintro ⟨cover, neg, pos⟩ r
    have h₀ := @cover r
    have hm := @neg r
    have hp := @pos r
    split_ifs <;> omega

theorem bad_different_iff (h : i ≠ j) :
    Bad L (appendLetter u i) (appendLetter v j) ↔
      level L u v 0 ⊆ block L i ∪ block L j ∧
      Disjoint (block L i) (level L u v (-1) ∪ occupied L u) ∧
      Disjoint (block L j) (level L u v 1 ∪ occupied L v) := by
  simp only [Bad, outside_iff, different_iff h, Finset.disjoint_union_right]
  grind

theorem bad_common_iff :
    Bad L (appendLetter u i) (appendLetter v i) ↔
      level L u v 0 = ∅ ∧ Disjoint (block L i) (occupied L u ∪ occupied L v) := by
  simp only [Bad, outside_iff, indexes, delta_common, Finset.disjoint_union_right,
    Finset.eq_empty_iff_forall_notMem, level, Finset.mem_filter, Finset.mem_univ, true_and]
  grind

-- Once a tied row r is chosen, its letter fixes one of the two blocks.
-- If s is still tied after removing that block, it fixes the other one.
theorem anchors {r s : Fin L.length}
    (bad : Bad L (appendLetter u i) (appendLetter v j))
    (hr : r ∈ level L u v 0) (hs : s ∈ level L u v 0)
    (d : (L.get r).2.2 ≠ (L.get s).2.2) :
    (i = (L.get r).2.2 ∧ j = (L.get s).2.2) ∨
      (j = (L.get r).2.2 ∧ i = (L.get s).2.2) := by
  by_cases h : i = j
  · subst j
    have emp := (bad_common_iff.mp bad).1
    simp [emp] at hr
  have cover := (bad_different_iff h).mp bad |>.1
  have h₁ := cover hr
  have h₂ := cover hs
  simp [block] at h₁ h₂
  grind

theorem bad_ne (nonempty : L ≠ []) (h : Bad L x y) : x ≠ y := by
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil L nonempty
  exact fun e => h.2.2 z hz (by rw [e])

/-- This is the exact test on projected cells, with both kinds of last letter.
It includes the exclusions for occupied cells, so a rejection uses outside points. -/
def Reject (L : List Row) (u v : Cell) (i j : ℕ) : Prop :=
  if i = j then
    level L u v 0 = ∅ ∧ Disjoint (block L i) (occupied L u ∪ occupied L v)
  else
    level L u v 0 ⊆ block L i ∪ block L j ∧
    Disjoint (block L i) (level L u v (-1) ∪ occupied L u) ∧
    Disjoint (block L j) (level L u v 1 ∪ occupied L v)

theorem reject_iff : Reject L u v i j ↔ Bad L (appendLetter u i) (appendLetter v j) := by
  unfold Reject
  split
  · next h => subst j; exact bad_common_iff.symm
  · next h => exact (bad_different_iff h).symm

theorem success_iff {a b c : ℕ} :
    EqualList a b c L ↔ ∀ x y, Inside a b c x → Inside a b c y → ¬ Bad L x y := by
  constructor
  · intro good x y hx hy bad
    obtain ⟨z,hz,e⟩ := good x y hx hy
    rcases e with rfl|rfl|h
    · exact bad.1 hz
    · exact bad.2.1 hz
    exact bad.2.2 z hz h
  · intro good x y hx hy
    by_contra h
    apply good x y hx hy
    exact ⟨fun hx => h ⟨x,hx,.inl rfl⟩, fun hy => h ⟨y,hy,.inr (.inl rfl)⟩,
      fun z hz e => h ⟨z,hz,.inr (.inr e)⟩⟩

theorem projection_iff {a b c : ℕ} :
    EqualList a b c L ↔ ∀ (u v : Cell) (i j : ℕ),
      Inside a b c (appendLetter u i) → Inside a b c (appendLetter v j) →
        ¬ Reject L u v i j := by
  rw [success_iff]
  simp only [reject_iff]
  exact ⟨fun h _ _ _ _ => h _ _, fun h x y => h (front x) (front y) x.2.2 y.2.2⟩

/- Exhaustion profiles. The supports are the initial intervals below s.
The letter with index s in each coordinate represents all spare letters. -/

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

private theorem reduced_iff (fit : ∀ k, coord s k ≤ coord n k) (x : Row) :
    Reduced s n x ↔ Full s x ∧
      ∀ k : Axis, coord x k = coord s k → coord n k ≠ coord s k := by
  have h0 := fit 0
  have h1 := fit 1
  have h2 := fit 2
  have three (p : Axis → Prop) : (∀ k, p k) ↔ p 0 ∧ p 1 ∧ p 2 := by
    constructor
    · exact fun h => ⟨h 0,h 1,h 2⟩
    · rintro ⟨h0,h1,h2⟩ k
      rcases (show ∀ k : Axis, k = 0 ∨ k = 1 ∨ k = 2 by decide) k with rfl|rfl|rfl <;>
        assumption
  rw [three]
  simp [Reduced, Full, Inside, coord] at h0 h1 h2 ⊢
  omega

theorem reduced_pair_iff (fit : ∀ k, coord s k ≤ coord n k) :
    Reduced s n x ∧ Reduced s n y ↔
      Full s x ∧ Full s y ∧ Disjoint (usesSpare s x y) (exhausted s n) := by
  rw [reduced_iff fit, reduced_iff fit, Finset.disjoint_left]
  simp only [usesSpare, exhausted, Finset.mem_filter, Finset.mem_univ, true_and]
  grind

/-- E succeeds exactly when no recorded U is disjoint from E. -/
theorem exhaustion_iff (nonempty : L ≠ [])
    (bound : ∀ z ∈ L, Inside s.1 s.2.1 s.2.2 z)
    (fit : ∀ k, coord s k ≤ coord n k) :
    EqualList n.1 n.2.1 n.2.2 L ↔
      ∀ U, Recorded L s U → ¬ Disjoint U (exhausted s n) := by
  rw [Boxes.compress nonempty bound, success_iff]
  constructor
  · rintro ok U ⟨x,y,hx,hy,_,ox,oy,bad,rfl⟩ dis
    obtain ⟨rx,ry⟩ := (reduced_pair_iff fit).mpr ⟨hx,hy,dis⟩
    exact ok x y rx ry ⟨ox,oy,fun z hz e => bad z hz ((matches_iff ..).mpr e)⟩
  · intro test x y rx ry bad
    obtain ⟨hx,hy,dis⟩ := (reduced_pair_iff fit).mp ⟨rx,ry⟩
    exact test _ ⟨x,y,hx,hy,bad_ne nonempty bad,bad.1,bad.2.1,
      fun z hz e => bad.2.2 z hz ((matches_iff ..).mp e),rfl⟩ dis

/-- The same profile criterion for the original finite Hamming box. -/
theorem equalizes_iff {a b c : ℕ} (S : Finset (Point a b c))
    (seen : S.image Boxes.encode = L.toFinset) (nonempty : L ≠ [])
    (bound : ∀ z ∈ L, Inside s.1 s.2.1 s.2.2 z)
    (fit : ∀ k, coord s k ≤ coord (a,b,c) k) :
    Equalizes S ↔ ∀ U, Recorded L s U → ¬ Disjoint U (exhausted s (a,b,c)) :=
  (Boxes.placed S (Equiv.refl _) (fun _ _ => rfl) seen nonempty).trans
    (exhaustion_iff nonempty bound fit)

/-- In the projected search itself it suffices to scan cells and final
letters in the compressed box, including at most one unused letter per side. -/
theorem equalizes_projection_iff {a b c : ℕ} (S : Finset (Point a b c))
    (seen : S.image Boxes.encode = L.toFinset) (nonempty : L ≠ [])
    (bound : ∀ z ∈ L, Inside s.1 s.2.1 s.2.2 z) :
    Equalizes S ↔ ∀ (u v : Cell) (i j : ℕ),
      Reduced s (a,b,c) (appendLetter u i) → Reduced s (a,b,c) (appendLetter v j) →
        ¬ Reject L u v i j :=
  (Boxes.placed S (Equiv.refl _) (fun _ _ => rfl) seen nonempty).trans
    ((Boxes.compress nonempty bound).trans projection_iff)

end Hamming.Projection
