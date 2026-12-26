module
public import Hamming.Model

@[expose] public section
namespace Hamming

/-- The rows of L come from S by permuting the letters independently in each
factor and reordering the rows. Each permutation preserves its alphabet. -/
def Renamed {a b c : ℕ} (S : Finset (Point a b c)) (L : List Row) : Prop :=
  ∃ f g h : Equiv.Perm ℕ, (∀ i, f i < a ↔ i < a) ∧ (∀ i, g i < b ↔ i < b) ∧
    (∀ i, h i < c ↔ i < c) ∧
    L.Perm (S.toList.map fun z => (f z.1.val, g z.2.1.val, h z.2.2.val))

namespace Normalization

variable {a b c k : ℕ} {S : Finset (Point a b c)}

private abbrev fst (x : Row) := x.1
private abbrev snd (x : Row) := x.2.1
private abbrev trd (x : Row) := x.2.2

-- Every step preserves distinctness, even though EqualList only needs membership.
private structure Good (S : Finset (Point a b c)) (k : ℕ) (L : List Row) : Prop where
  size : L.length = k
  nodup : L.Nodup
  origin : Renamed S L
  inside : ∀ z ∈ L, Inside a b c z
  covers : EqualList a b c L

variable {L M : List Row}

private theorem initial (S : Finset (Point a b c)) (hs : Equalizes S)
    (hk : S.card = k) (hk0 : 0 < k) : ∃ L, Good S k L := by
  let row (z : Point a b c) : Row := (z.1.val, z.2.1.val, z.2.2.val)
  have inj : Function.Injective row := by
    intro z w hw
    simpa [row, Prod.ext_iff, Fin.val_eq_val] using hw
  refine ⟨S.toList.map row, by simp [hk], S.nodup_toList.map inj, ?_, ?_, ?_⟩
  · exact ⟨.refl _, .refl _, .refl _, fun _ => Iff.rfl, fun _ => Iff.rfl,
      fun _ => Iff.rfl, .refl _⟩
  · intro z hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
    exact ⟨w.1.isLt, w.2.1.isLt, w.2.2.isLt⟩
  · intro x y hx hy
    let u : Point a b c := (⟨x.1, hx.1⟩, ⟨x.2.1, hx.2.1⟩, ⟨x.2.2, hx.2.2⟩)
    let v : Point a b c := (⟨y.1, hy.1⟩, ⟨y.2.1, hy.2.1⟩, ⟨y.2.2, hy.2.2⟩)
    have mem (z : Point a b c) (hz : z ∈ S) : row z ∈ S.toList.map row :=
      List.mem_map_of_mem (Finset.mem_toList.mpr hz)
    by_cases hu : u ∈ S
    · exact ⟨row u, mem u hu, .inl rfl⟩
    by_cases hv : v ∈ S
    · exact ⟨row v, mem v hv, .inr (.inl rfl)⟩
    have witness : ∃ z ∈ S, dist u z = dist v z := by
      by_cases e : u = v
      · obtain ⟨z, hz⟩ := Finset.card_pos.mp (hk ▸ hk0 : 0 < S.card)
        exact ⟨z, hz, by rw [e]⟩
      exact hs u hu v hv e
    obtain ⟨z, hz, he⟩ := witness
    refine ⟨row z, mem z hz, .inr (.inr ?_)⟩
    simpa [dist, D, ← Fin.val_eq_val, row, u, v] using he

private theorem Good.perm (h : Good S k L) (p : L.Perm M) : Good S k M := by
  refine ⟨p.length_eq.symm.trans h.size, p.nodup_iff.mp h.nodup,
    ?_, fun z hz => h.inside z (p.mem_iff.mpr hz), ?_⟩
  · obtain ⟨f, g, j, hf, hg, hj, q⟩ := h.origin
    exact ⟨f, g, j, hf, hg, hj, p.symm.trans q⟩
  intro x y hx hy
  obtain ⟨z, hz, hw⟩ := h.covers x y hx hy
  exact ⟨z, p.mem_iff.mp hz, hw⟩

private structure Label (n : ℕ) (f : ℕ → ℕ) : Prop where
  inv : Function.Involutive f
  small : ∀ x, x < n → f x < n

private theorem Label.stays {n : ℕ} {f : ℕ → ℕ} (hf : Label n f) (x : ℕ) :
    f x < n ↔ x < n :=
  ⟨fun e => hf.inv x ▸ hf.small (f x) e, hf.small x⟩

private theorem fixed (n : ℕ) : Label n id := ⟨fun _ => rfl, fun _ h => h⟩

private theorem swapLabel {x y n : ℕ} (hx : x < n) (hy : y < n) :
    Label n (Equiv.swap x y) := by
  refine ⟨Equiv.swap_apply_self x y, ?_⟩
  intro i hi
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

private def relabel (f g h : ℕ → ℕ) (z : Row) : Row := (f z.1, g z.2.1, h z.2.2)

private theorem Good.relabelled (hl : Good S k L) {f g h : ℕ → ℕ}
    (hf : Label a f) (hg : Label b g) (hh : Label c h) :
    Good S k (L.map (relabel f g h)) := by
  let p := relabel f g h
  have inv : Function.Involutive p := by
    intro z
    simp [p, relabel, hf.inv _, hg.inv _, hh.inv _]
  have fit (z) (hz : Inside a b c z) : Inside a b c (p z) :=
    ⟨hf.small _ hz.1, hg.small _ hz.2.1, hh.small _ hz.2.2⟩
  have same (x y) : D (p x) (p y) = D x y := by
    simp [p, relabel, D, hf.inv.injective.eq_iff, hg.inv.injective.eq_iff,
      hh.inv.injective.eq_iff]
  refine ⟨by simp [hl.size], hl.nodup.map inv.injective, ?_, ?_, ?_⟩
  · obtain ⟨u, v, w, hu, hv, hw, q⟩ := hl.origin
    refine ⟨u.trans (hf.inv.toPerm f), v.trans (hg.inv.toPerm g), w.trans (hh.inv.toPerm h),
      fun i => (hf.stays _).trans (hu i), fun i => (hg.stays _).trans (hv i),
      fun i => (hh.stays _).trans (hw i), ?_⟩
    have qr := q.map p
    rw [List.map_map] at qr
    exact qr
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    exact fit _ (hl.inside _ hw)
  · intro x y hx hy
    obtain ⟨z, hz, hw⟩ := hl.covers (p x) (p y) (fit _ hx) (fit _ hy)
    refine ⟨p z, List.mem_map_of_mem hz, ?_⟩
    rcases hw with rfl | rfl | e
    · exact .inl (inv _).symm
    · exact .inr (.inl (inv _).symm)
    · exact .inr (.inr (by simpa only [inv _] using
        ((same (p x) z).trans (e.trans (same (p y) z).symm))))

private theorem Good.bounds (h : Good S k L) :
    (∀ i ∈ L.map fst, i < a) ∧ (∀ i ∈ L.map snd, i < b) ∧
      (∀ i ∈ L.map trd, i < c) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i hi <;> obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hi
  · exact (h.inside z hz).1
  · exact (h.inside z hz).2.1
  · exact (h.inside z hz).2.2

-- Lexicographic minimization is well-founded at a fixed length.
private theorem leastWord (k : ℕ) (P : List ℕ → Prop)
    (hit : ∃ l, P l) (len : ∀ l, P l → l.length = k) :
    ∃ l, P l ∧ ∀ t, P t → ¬List.Lex (· < ·) t l := by
  classical
  induction k generalizing P with
  | zero =>
    obtain ⟨l, hl⟩ := hit
    have e : l = [] := List.length_eq_zero_iff.mp (len _ hl)
    subst l
    exact ⟨[], hl, fun _ _ h => by cases h⟩
  | succ k ih =>
    have cons : ∃ n, ∃ t, P (n :: t) := by
      obtain ⟨l, hl⟩ := hit
      cases l with
      | nil => have := len _ hl; simp at this
      | cons n t => exact ⟨n, t, hl⟩
    let n := Nat.find cons
    obtain ⟨t, ht, hmin⟩ := ih (fun t => P (n :: t)) (Nat.find_spec cons)
      (fun t h => Nat.succ.inj (len _ h))
    refine ⟨n :: t, ht, ?_⟩
    intro m hm h
    cases h with
    | nil => simpa using len _ hm
    | rel hlt => exact Nat.find_min cons hlt ⟨_, hm⟩
    | cons hlt => exact hmin _ hm hlt

private theorem leastColumn (f : Row → ℕ) (P : List Row → Prop)
    (hit : ∃ L, P L) (len : ∀ L, P L → L.length = k) :
    ∃ L, P L ∧ ∀ M, P M → ¬List.Lex (· < ·) (M.map f) (L.map f) := by
  let Q := fun l => ∃ L, P L ∧ L.map f = l
  obtain ⟨T, hT⟩ := hit
  have size (l) (h : Q l) : l.length = k := by
    obtain ⟨L, hL, rfl⟩ := h
    simpa using len _ hL
  obtain ⟨l, ⟨L, hL, rfl⟩, hmin⟩ := leastWord k Q ⟨_, T, hT, rfl⟩ size
  exact ⟨L, hL, fun M hm => hmin _ ⟨M, hm, rfl⟩⟩

-- An unused smaller letter can replace the first occurrence of a larger one.
private theorem smaller {x y : ℕ} (hxy : y < x) {l : List ℕ} (hy : y ∉ l)
    (t : List ℕ) : List.Lex (· < ·) ((l ++ x :: t).map (Equiv.swap x y)) (l ++ x :: t) := by
  induction l with
  | nil => simp only [List.nil_append, List.map_cons, Equiv.swap_apply_left]; exact .rel hxy
  | cons z l ih =>
    simp only [List.mem_cons, not_or] at hy
    simp only [List.cons_append, List.map_cons]
    by_cases e : z = x
    · subst z
      rw [Equiv.swap_apply_left]
      exact .rel hxy
    rw [Equiv.swap_apply_of_ne_of_ne e (Ne.symm hy.1)]
    exact .cons (ih hy.2)

private theorem restricted {n : ℕ} {l : List ℕ} (bound : ∀ i ∈ l, i < n)
    (optimal : ∀ x y, y < x → x < n → ¬List.Lex (· < ·) (l.map (Equiv.swap x y)) l) :
    RG l := by
  intro s x t e y hy
  subst l
  by_contra h
  exact optimal x y hy (bound x (by simp)) (smaller hy h t)

-- Minimizing the sum in the first column orders its letter multiplicities.
private theorem swapSum (l : List ℕ) {x y : ℕ} (lt : x < y) :
    (l.map (Equiv.swap x y)).sum + (y - x) * l.count y =
      l.sum + (y - x) * l.count x := by
  induction l with
  | nil => simp
  | cons z l ih =>
    by_cases ex : z = x
    · subst z
      simp only [List.map_cons, Equiv.swap_apply_left, List.sum_cons,
        List.count_cons_self, List.count_cons_of_ne lt.ne, Nat.mul_succ]
      omega
    by_cases ey : z = y
    · subst z
      simp only [List.map_cons, Equiv.swap_apply_right, List.sum_cons,
        List.count_cons_self, List.count_cons_of_ne ex, Nat.mul_succ]
      omega
    simp only [List.map_cons, Equiv.swap_apply_of_ne_of_ne ex ey, List.sum_cons,
      List.count_cons_of_ne ex, List.count_cons_of_ne ey]
    omega

private theorem exchange (s t u : List Row) (x y : Row) :
    (s ++ x :: (t ++ y :: u)).Perm (s ++ y :: (t ++ x :: u)) := by
  apply List.Perm.append_left
  exact (List.Perm.cons x List.perm_middle).trans
    ((List.Perm.swap y x _).trans (List.Perm.cons y List.perm_middle.symm))

private theorem ordered (R : Row → Row → Prop) (L : List Row)
    (h : ∀ s t u x y, L = s ++ x :: (t ++ y :: u) → R x y) :
    L.Pairwise R := by
  induction L with
  | nil => exact .nil
  | cons x xs ih =>
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨t, u, rfl⟩ := List.mem_iff_append.mp hy
      exact h [] t u x y rfl
    exact ih fun s t u y z e => h (x :: s) t u y z (by rw [e]; rfl)

private theorem mkShape {A : List ℕ} (order : A.Pairwise (· ≤ ·))
    (counts : ∀ x y : ℕ, x < y → A.count y ≤ A.count x) : Shape A := by
  refine ⟨?_, order, counts⟩
  intro s x t e y hy
  have occurs : y ∈ A := by
    apply List.count_pos_iff.mp
    exact Nat.lt_of_lt_of_le (List.count_pos_iff.mpr (show x ∈ A by rw [e]; simp))
      (counts _ _ hy)
  rw [e, List.mem_append] at occurs
  rw [e] at order
  rcases occurs with h | h
  · exact h
  rcases List.mem_cons.mp h with rfl | h
  · exact False.elim (Nat.lt_irrefl _ hy)
  have le := (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 _ h
  exact False.elim (Nat.not_le.mpr hy le)

private theorem firstColumn (hit : ∃ L, Good S k L) :
    ∃ L, Good S k L ∧ Shape (L.map fst) := by
  classical
  have sums : ∃ n, ∃ L, Good S k L ∧ (L.map fst).sum = n := by
    obtain ⟨L, hL⟩ := hit
    exact ⟨_, L, hL, rfl⟩
  let P := fun L => Good S k L ∧ (L.map fst).sum = Nat.find sums
  obtain ⟨L, ⟨hl, hs⟩, hmin⟩ :=
    leastColumn (k := k) fst P (Nat.find_spec sums) (fun _ h => h.1.size)
  refine ⟨L, hl, mkShape ?_ ?_⟩
  · apply List.pairwise_map.mpr
    apply ordered
    intro s t u x y e
    subst L
    by_contra h
    have p := exchange s t u x y
    apply hmin _ ⟨hl.perm p, (p.map fst).sum_eq.symm.trans hs⟩
    simp only [List.map_append, List.map_cons]
    exact List.Lex.append_left _ (.rel (Nat.lt_of_not_le h)) _
  · intro x y hxy
    by_contra h
    have lt := Nat.lt_of_not_le h
    have hy := hl.bounds.1 y
      (List.count_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) lt))
    have hr := hl.relabelled (swapLabel (hxy.trans hy) hy) (fixed b) (fixed c)
    have hm : Nat.find sums ≤ ((L.map fst).map (Equiv.swap x y)).sum := by
      apply Nat.find_min' sums
      exact ⟨_, hr, by rw [List.map_map, List.map_map]; rfl⟩
    have hsum := swapSum (L.map fst) hxy
    have prod := Nat.mul_lt_mul_of_pos_left lt (Nat.sub_pos_of_lt hxy)
    omega

private abbrev Blocks (A B : List ℕ) : Prop :=
  (A.zip B).Pairwise (fun x y => x.1 = y.1 → x.2 ≤ y.2)

-- Fix the entire first column before minimizing the second one.
-- Exchanging two rows in a single block leaves the first column unchanged.
private theorem secondColumn (hit : ∃ L, Good S k L ∧ Shape (L.map fst)) :
    ∃ L, Good S k L ∧ Shape (L.map fst) ∧ RG (L.map snd) ∧
      Blocks (L.map fst) (L.map snd) := by
  obtain ⟨T, ht, hA⟩ := hit
  let P := fun L => Good S k L ∧ L.map fst = T.map fst
  obtain ⟨L, ⟨hl, ha⟩, hmin⟩ :=
    leastColumn (k := k) snd P ⟨T, ht, rfl⟩ (fun _ h => h.1.size)
  refine ⟨L, hl, ha.symm ▸ hA, restricted hl.bounds.2.1 ?_, ?_⟩
  · intro x y hy hx h
    have hr := hl.relabelled (fixed a) (swapLabel hx (hy.trans hx)) (fixed c)
    apply hmin _ ⟨hr, by rw [List.map_map]; exact ha⟩
    rw [List.map_map] at h ⊢
    exact h
  · unfold Blocks
    rw [List.zip_map', List.pairwise_map]
    apply ordered
    intro s t u x y e eq
    change fst x = fst y at eq
    subst L
    by_contra h
    have p := exchange s t u x y
    apply hmin _ ⟨hl.perm p, ?_⟩
    · simp only [List.map_append, List.map_cons]
      exact List.Lex.append_left _ (.rel (Nat.lt_of_not_le h)) _
    · simpa only [List.map_append, List.map_cons, eq] using ha

private theorem allColumns (hit : ∃ L, Good S k L) :
    ∃ L, Good S k L ∧ Shape (L.map fst) ∧ RG (L.map snd) ∧ RG (L.map trd) ∧
      Blocks (L.map fst) (L.map snd) := by
  obtain ⟨T, ht, hA, hB, hAB⟩ := secondColumn (firstColumn hit)
  let P := fun L => Good S k L ∧ L.map fst = T.map fst ∧ L.map snd = T.map snd
  obtain ⟨L, ⟨hl, ha, hb⟩, hmin⟩ :=
    leastColumn (k := k) trd P ⟨T, ht, rfl, rfl⟩ (fun _ h => h.1.size)
  refine ⟨L, hl, ha.symm ▸ hA, hb.symm ▸ hB, restricted hl.bounds.2.2 ?_,
    by rw [ha, hb]; exact hAB⟩
  intro x y hy hx h
  have hr := hl.relabelled (fixed a) (fixed b) (swapLabel hx (hy.trans hx))
  apply hmin _ ⟨hr, by rw [List.map_map]; exact ha, by rw [List.map_map]; exact hb⟩
  rw [List.map_map] at h ⊢
  exact h

private theorem zipColumns (L : List Row) :
    (L.map fst).zip ((L.map snd).zip (L.map trd)) = L := by
  rw [List.zip_map', List.zip_map']
  exact List.map_id' L

end Normalization

open Normalization

/-- Normalize all three columns, keeping distinct rows and sorting the second
column within the constant blocks of the first column. -/
theorem normalize_orbit {a b c k : ℕ} (S : Finset (Point a b c))
    (hs : Equalizes S) (hk : S.card = k) (hk0 : 0 < k) :
    ∃ A B C : List ℕ, A.length = k ∧ B.length = k ∧ C.length = k ∧
      Shape A ∧ RG B ∧ RG C ∧
      (A.zip B).Pairwise (fun x y => x.1 = y.1 → x.2 ≤ y.2) ∧
      (∀ i ∈ A, i < a) ∧ (∀ i ∈ B, i < b) ∧ (∀ i ∈ C, i < c) ∧
      Renamed S (A.zip (B.zip C)) ∧ (A.zip (B.zip C)).Nodup ∧ EqualList a b c (A.zip (B.zip C)) := by
  obtain ⟨L, hl, hA, hB, hC, hAB⟩ := allColumns (initial S hs hk hk0)
  obtain ⟨ha, hb, hc⟩ := hl.bounds
  refine ⟨L.map fst, L.map snd, L.map trd, by simp [hl.size],
    by simp [hl.size], by simp [hl.size], hA, hB, hC,
    hAB, ha, hb, hc, ?_⟩
  rw [zipColumns]
  exact ⟨hl.origin, hl.nodup, hl.covers⟩

theorem normalize_sorted {a b c k : ℕ} (S : Finset (Point a b c))
    (hs : Equalizes S) (hk : S.card = k) (hk0 : 0 < k) :
    ∃ A B C : List ℕ, A.length = k ∧ B.length = k ∧ C.length = k ∧
      Shape A ∧ RG B ∧ RG C ∧
      (A.zip B).Pairwise (fun x y => x.1 = y.1 → x.2 ≤ y.2) ∧
      (∀ i ∈ A, i < a) ∧ (∀ i ∈ B, i < b) ∧ (∀ i ∈ C, i < c) ∧
      EqualList a b c (A.zip (B.zip C)) := by
  obtain ⟨A, B, C, la, lb, lc, hA, hB, hC, hAB, ha, hb, hc, _, _, he⟩ :=
    normalize_orbit S hs hk hk0
  exact ⟨A, B, C, la, lb, lc, hA, hB, hC, hAB, ha, hb, hc, he⟩

theorem normalize {a b c k : ℕ} (S : Finset (Point a b c))
    (hs : Equalizes S) (hk : S.card = k) (hk0 : 0 < k) :
    ∃ A B C : List ℕ, A.length = k ∧ B.length = k ∧ C.length = k ∧
      Shape A ∧ RG B ∧ RG C ∧
      (∀ i ∈ A, i < a) ∧ (∀ i ∈ B, i < b) ∧ (∀ i ∈ C, i < c) ∧
      EqualList a b c (A.zip (B.zip C)) := by
  obtain ⟨A, B, C, la, lb, lc, hA, hB, hC, _, ha, hb, hc, he⟩ :=
    normalize_sorted S hs hk hk0
  exact ⟨A, B, C, la, lb, lc, hA, hB, hC, ha, hb, hc, he⟩

end Hamming
