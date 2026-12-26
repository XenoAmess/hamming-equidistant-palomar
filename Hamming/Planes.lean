module
public import Hamming.Model

@[expose] public section
namespace Hamming

/-
Order the restricted growth columns lexicographically, from low bits to high.
With m letters already seen, each old first letter owns a block of the same
width. The final block starts with the new letter m.
-/
namespace Plane

def size : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, m => m * size n m + size n (m+1)

/-- Prefix the bits of y by m copies of the low w bits of x. -/
def copies : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, y => y
  | m+1, w, x, y => (x &&& (2^w - 1)) ||| (copies m w x y <<< w)

/-- The first row when the old blocks have width a and the new block has width b. -/
def head (m a b v : ℕ) : ℕ :=
  if v < m then (2^a - 1) <<< (v*a)
  else if v = m then (2^b - 1) <<< (m*a)
  else 0

def bits : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | n+1, m, 0, v => head m (size n m) (size n (m+1)) v
  | n+1, m, r+1, v => copies m (size n m) (bits n m r v) (bits n (m+1) r v)

theorem copies_old (m w x y : ℕ) {j t : ℕ} (hj : j < m) (ht : t < w) :
    (copies m w x y).testBit (j*w+t) = x.testBit t := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [copies, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftLeft]
    cases j with
    | zero => simp [ht, Nat.not_le.mpr ht]
    | succ j =>
      rw [Nat.succ_mul]
      have hw : w ≤ j*w+w+t := by omega
      have he : j*w+w+t-w = j*w+t := by omega
      simp [hw, Nat.not_lt.mpr hw, he, ih (by omega : j < m)]

theorem copies_new (m w x y t : ℕ) :
    (copies m w x y).testBit (m*w+t) = y.testBit t := by
  induction m with
  | zero => simp [copies]
  | succ m ih =>
    rw [copies, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftLeft, Nat.succ_mul]
    have hw : w ≤ m*w+w+t := by omega
    have he : m*w+w+t-w = m*w+t := by omega
    simp [hw, Nat.not_lt.mpr hw, he, ih]

theorem band (start w bit : ℕ) :
    ((2^w - 1) <<< start : ℕ).testBit bit = true ↔ start ≤ bit ∧ bit < start+w := by
  simp only [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
    decide_eq_true_eq]
  omega

theorem block_before {v j : ℕ} (a : ℕ) (h : v < j) : v*a + a ≤ j*a := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right a h

theorem head_old (m a b v : ℕ) {j t : ℕ} (hj : j < m) (ht : t < a) :
    (head m a b v).testBit (j*a+t) = true ↔ j = v := by
  unfold head
  split
  · rw [band]
    rcases Nat.lt_trichotomy j v with h | rfl | h
    · have := block_before a h
      omega
    · omega
    · have := block_before a h
      omega
  · split
    · rw [band]
      have := block_before a hj
      omega
    · simp
      omega

theorem head_new (m a b v : ℕ) {t : ℕ} (ht : t < b) :
    (head m a b v).testBit (m*a+t) = true ↔ m = v := by
  unfold head
  split
  · rename_i hv
    rw [band]
    have := block_before a hv
    omega
  · split
    · rw [band]
      omega
    · simp
      omega

/-- L is the prefix of the column and its letters are exactly those below m. -/
theorem cover_aux (C L : List ℕ) (m : ℕ) (seen : ∀ j : ℕ, j ∈ L ↔ j < m)
    (rg : RG (L ++ C)) :
    ∃ bit : ℕ, bit < size C.length m ∧ ∀ r : ℕ, r < C.length →
      ∀ v : ℕ, (bits C.length m r v).testBit bit = true ↔ C[r]? = some v := by
  induction C generalizing L m with
  | nil => exact ⟨0, by simp [size], by simp⟩
  | cons j C ih =>
    have hj : j ≤ m := by
      by_contra h
      exact Nat.lt_irrefl m ((seen m).mp (rg L j C rfl m (by omega)))
    have rg' : RG ((L ++ [j]) ++ C) := by simpa using rg
    rw [List.length_cons]
    rcases Nat.lt_or_eq_of_le hj with h | rfl
    · have seen' (v : ℕ) : v ∈ L ++ [j] ↔ v < m := by
        simp only [List.mem_append, List.mem_singleton, seen]
        omega
      obtain ⟨t, ht, hbits⟩ := ih _ m seen' rg'
      refine ⟨j * size C.length m + t, ?_, ?_⟩
      · rw [size]
        have := block_before (size C.length m) h
        omega
      · rintro (_ | r) hr v
        · rw [bits, head_old _ _ _ _ h ht, List.getElem?_cons_zero, Option.some.injEq]
        · rw [bits, copies_old _ _ _ _ h ht, List.getElem?_cons_succ]
          exact hbits r (by omega) v
    · have seen' (v : ℕ) : v ∈ L ++ [j] ↔ v < j+1 := by
        simp only [List.mem_append, List.mem_singleton, seen]
        omega
      obtain ⟨t, ht, hbits⟩ := ih _ (j+1) seen' rg'
      refine ⟨j * size C.length j + t, ?_, ?_⟩
      · rw [size]
        exact Nat.add_lt_add_left ht _
      · rintro (_ | r) hr v
        · rw [bits, head_new _ _ _ _ ht, List.getElem?_cons_zero, Option.some.injEq]
        · rw [bits, copies_new, List.getElem?_cons_succ]
          exact hbits r (by omega) v

end Plane

/-- Number of bits reserved for all length-k columns. -/
def width (k : ℕ) : ℕ := Plane.size k 0

/-- Bits selecting the columns with letter v in row r. -/
def plane (k r v : ℕ) : ℕ := Plane.bits k 0 r v

theorem cover_plane {k : ℕ} (C : List ℕ) (len : C.length = k) (rg : RG C) :
    ∃ bit : ℕ, bit < width k ∧ ∀ r : ℕ, r < k →
      ∀ v : ℕ, (plane k r v).testBit bit = true ↔ C[r]? = some v := by
  subst k
  exact Plane.cover_aux C [] 0 (by simp) (by simpa)

theorem width_six : width 6 = 203 := by decide +kernel
theorem width_seven : width 7 = 877 := by decide +kernel
theorem width_eight : width 8 = 4140 := by decide +kernel

end Hamming
