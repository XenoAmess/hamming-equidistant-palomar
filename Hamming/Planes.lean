module
public import Hamming.Normalize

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

namespace Hamming.Mask

def full (k : ℕ) : ℕ := 2 ^ width k - 1

def sel (k r v : ℕ) : ℕ :=
  match r,v with
  | 0, 0 => plane k 0 0
  | 0, 1 => plane k 0 1
  | 0, 2 => plane k 0 2
  | 0, 3 => plane k 0 3
  | 0, 4 => plane k 0 4
  | 0, 5 => plane k 0 5
  | 0, 6 => plane k 0 6
  | 0, 7 => plane k 0 7
  | 1, 0 => plane k 1 0
  | 1, 1 => plane k 1 1
  | 1, 2 => plane k 1 2
  | 1, 3 => plane k 1 3
  | 1, 4 => plane k 1 4
  | 1, 5 => plane k 1 5
  | 1, 6 => plane k 1 6
  | 1, 7 => plane k 1 7
  | 2, 0 => plane k 2 0
  | 2, 1 => plane k 2 1
  | 2, 2 => plane k 2 2
  | 2, 3 => plane k 2 3
  | 2, 4 => plane k 2 4
  | 2, 5 => plane k 2 5
  | 2, 6 => plane k 2 6
  | 2, 7 => plane k 2 7
  | 3, 0 => plane k 3 0
  | 3, 1 => plane k 3 1
  | 3, 2 => plane k 3 2
  | 3, 3 => plane k 3 3
  | 3, 4 => plane k 3 4
  | 3, 5 => plane k 3 5
  | 3, 6 => plane k 3 6
  | 3, 7 => plane k 3 7
  | 4, 0 => plane k 4 0
  | 4, 1 => plane k 4 1
  | 4, 2 => plane k 4 2
  | 4, 3 => plane k 4 3
  | 4, 4 => plane k 4 4
  | 4, 5 => plane k 4 5
  | 4, 6 => plane k 4 6
  | 4, 7 => plane k 4 7
  | 5, 0 => plane k 5 0
  | 5, 1 => plane k 5 1
  | 5, 2 => plane k 5 2
  | 5, 3 => plane k 5 3
  | 5, 4 => plane k 5 4
  | 5, 5 => plane k 5 5
  | 5, 6 => plane k 5 6
  | 5, 7 => plane k 5 7
  | 6, 0 => plane k 6 0
  | 6, 1 => plane k 6 1
  | 6, 2 => plane k 6 2
  | 6, 3 => plane k 6 3
  | 6, 4 => plane k 6 4
  | 6, 5 => plane k 6 5
  | 6, 6 => plane k 6 6
  | 6, 7 => plane k 6 7
  | 7, 0 => plane k 7 0
  | 7, 1 => plane k 7 1
  | 7, 2 => plane k 7 2
  | 7, 3 => plane k 7 3
  | 7, 4 => plane k 7 4
  | 7, 5 => plane k 7 5
  | 7, 6 => plane k 7 6
  | 7, 7 => plane k 7 7
  | r,v => plane k r v

theorem sel_eq (k r v : ℕ) : sel k r v = plane k r v := by
  unfold sel
  split <;> rfl

def uses (k v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sel k n v ||| uses k v n

def available (k i : ℕ) : ℕ :=
  if i < k-3 then full k else uses k i k

def miss (x y : ℕ) : ℕ := if x = y then 0 else 1

-- Third-coordinate choices making this row a bad witness.
def accept (k r i j u v : ℕ) : ℕ :=
  let X := sel k r i
  let Y := sel k r j
  if i = j then
    if u = v then 0 else if u = 0 ∨ v = 0 then full k ^^^ X else full k
  else if u = v then
    if u = 0 then 0 else X ||| Y
  else
    let badX := if u = 0 ∨ u = v+1 then X else 0
    let badY := if v = 0 ∨ v = u+1 then Y else 0
    full k ^^^ (badX ||| badY)

def kill (k x y i z w j : ℕ) : List ℕ → List ℕ → ℕ → ℕ
  | a::A, b::B, r =>
    accept k r i j (miss x a + miss y b) (miss z a + miss w b) &&&
    kill k x y i z w j A B (r+1)
  | _, _, _ => available k i &&& available k j

def fits (k : ℕ) (A : List ℕ) (x : ℕ) : Bool := decide (x < k-3) || A.contains x

def probe (k : ℕ) (A B : List ℕ) (t : ℕ) : ℕ :=
  let x := t &&& 7
  let y := (t >>> 3) &&& 7
  let z := (t >>> 6) &&& 7
  let w := (t >>> 9) &&& 7
  let i := (t >>> 12) &&& 7
  let j := (t >>> 15) &&& 7
  if fits k A x && fits k B y && fits k A z && fits k B w then
    kill k x y i z w j A B 0
  else 0

def scan (k : ℕ) (A B : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, t => probe k A B t ||| scan k A B n (t >>> 18)

def check (k : ℕ) (A B : List ℕ) (t : ℕ) : Bool :=
  scan k A B (t &&& 255) (t >>> 8) == full k

end Hamming.Mask

namespace Hamming.Mask
abbrev Batch := List (List ℕ × ℕ)

def Done (k : ℕ) (A : List ℕ) (bs : List (List ℕ)) :=
  ∀ B ∈ bs, ∃ t, check k A B t = true

theorem merge {k : ℕ} {A : List ℕ} {l r : List (List ℕ)}
    (hl : Done k A l) (hr : Done k A r) : Done k A (l ++ r) := by
  intro B hb
  exact (List.mem_append.mp hb).elim (hl B) (hr B)

theorem via {k : ℕ} {A : List ℕ} {qs : Batch}
    (h : qs.all (fun p => check k A p.1 p.2) = true) : Done k A (qs.map Prod.fst) := by
  intro B hb
  obtain ⟨⟨b,t⟩,ht,rfl⟩ := List.mem_map.mp hb
  exact ⟨t, List.all_eq_true.mp h _ ht⟩
end Hamming.Mask

namespace Hamming.Mask
variable {k bit a b c : ℕ} {A B C : List ℕ}

def Models (k bit : ℕ) (C : List ℕ) : Prop :=
  bit < width k ∧ ∀ r : ℕ, r < k → ∀ v : ℕ,
    (plane k r v).testBit bit = true ↔ C[r]? = some v

theorem avail {i : ℕ} (h : Models k bit C)
    (hc : k - 3 ≤ c) (bd : ∀ v ∈ C, v < c)
    (t : (available k i).testBit bit = true) : i < c := by
  unfold available at t
  split at t
  · omega
  suffices ∀ n, n ≤ k → (uses k i n).testBit bit = true → i < c from this k le_rfl t
  intro n
  induction n with
  | zero => simp [uses]
  | succ n ih =>
    intro hn ht
    rw [uses, Nat.testBit_or, sel_eq, Bool.or_eq_true] at ht
    rcases ht with ht|ht
    · exact bd _ (List.mem_of_getElem? ((h.2 n hn i).mp ht))
    · exact ih (by omega) ht

theorem accept_sound {r i j u v d : ℕ}
    (hb : bit < width k)
    (hi : (plane k r i).testBit bit = true ↔ d = i)
    (hj : (plane k r j).testBit bit = true ↔ d = j)
    (h : (accept k r i j u v).testBit bit = true) :
    (u + miss i d ≠ 0) ∧ (v + miss j d ≠ 0) ∧
      (u + miss i d ≠ v + miss j d) := by
  have hf : (full k).testBit bit = true := by simp [full, Nat.testBit_two_pow_sub_one, hb]
  have ei : (plane k r i).testBit bit = decide (d = i) := by rw [Bool.eq_iff_iff, hi, decide_eq_true_iff]
  have ej : (plane k r j).testBit bit = decide (d = j) := by rw [Bool.eq_iff_iff, hj, decide_eq_true_iff]
  simp only [accept] at h
  split_ifs at h <;>
    simp [Nat.testBit_or, Nat.testBit_xor, sel_eq, hf, ei, ej] at h <;>
    unfold miss <;> split_ifs <;> omega


theorem kill_avail {x y i z w j r : ℕ}
    (t : (kill k x y i z w j A B r).testBit bit = true) :
    (available k i).testBit bit = true ∧ (available k j).testBit bit = true := by
  induction A generalizing B r with
  | nil => simpa [kill, Nat.testBit_and] using t
  | cons a A ih =>
    cases B with
    | nil => simpa [kill, Nat.testBit_and] using t
    | cons b B =>
      rw [kill, Nat.testBit_and, Bool.and_eq_true] at t
      exact ih t.2

theorem kill_sound {x y i z w j r : ℕ} (hb : bit < width k)
    (hc : r + C.length = k)
    (hp : ∀ s, s < C.length → ∀ v, (plane k (r+s) v).testBit bit = true ↔ C[s]? = some v)
    (t : (kill k x y i z w j A B r).testBit bit = true) :
    ∀ e ∈ A.zip (B.zip C), ¬ ((x,y,i) = e ∨ (z,w,j) = e ∨ D (x,y,i) e = D (z,w,j) e) := by
  induction A generalizing B C r with
  | nil => simp
  | cons a A ih =>
    cases B with
    | nil => simp
    | cons b B =>
      cases C with
      | nil => simp
      | cons d C =>
        rw [kill, Nat.testBit_and, Bool.and_eq_true] at t
        have h (v : ℕ) : (plane k r v).testBit bit = true ↔ d = v := by
          simpa using hp 0 (by simp) v
        have hd := accept_sound hb (h i) (h j) t.1
        simp only [List.zip_cons_cons, List.forall_mem_cons]
        constructor
        · rintro (he|he|he)
          · simp [Prod.ext_iff] at he
            simp [he, miss] at hd
          · simp [Prod.ext_iff] at he
            simp [he, miss] at hd
          · exact hd.2.2 he
        · apply ih (r := r+1) _ _ t.2
          · simp only [List.length_cons] at hc
            omega
          · intro s hs v
            rw [show r+1+s = r+(s+1) by omega]
            simpa using hp (s+1) (by simpa) v

theorem fits_sound {x : ℕ} (ha : k - 3 ≤ a) (ba : ∀ i ∈ A, i < a)
    (t : fits k A x = true) : x < a := by
  simp [fits] at t
  exact t.elim (fun h => by omega) (ba x)

theorem probe_sound (h : Models k bit C) (ha : k-3 ≤ a) (hb : k-3 ≤ b) (hc : k-3 ≤ c)
    (ba : ∀ i ∈ A, i < a) (bb : ∀ i ∈ B, i < b) (bc : ∀ i ∈ C, i < c)
    (len : C.length = k) (good : EqualList a b c (A.zip (B.zip C)))
    (t : ℕ) (ht : (probe k A B t).testBit bit = true) : False := by
  unfold probe at ht
  dsimp only at ht
  split at ht
  next oks =>
    simp only [Bool.and_eq_true] at oks
    obtain ⟨⟨⟨ox,oy⟩,oz⟩,ow⟩ := oks
    obtain ⟨hi,hj⟩ := kill_avail ht
    obtain ⟨e,he,hw⟩ := good (_,_,_) (_,_,_)
      ⟨fits_sound ha ba ox, fits_sound hb bb oy, avail h hc bc hi⟩
      ⟨fits_sound ha ba oz, fits_sound hb bb ow, avail h hc bc hj⟩
    exact kill_sound h.1 (C := C) (by simpa only [Nat.zero_add] using len)
      (by simpa only [Nat.zero_add,len] using h.2) ht e he hw
  next => simp at ht

theorem scan_mem {t n : ℕ} (h : (scan k A B n t).testBit bit = true) :
    ∃ v, (probe k A B v).testBit bit = true := by
  induction n generalizing t with
  | zero => simp [scan] at h
  | succ n ih =>
    rw [scan, Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (fun p => ⟨_,p⟩) fun p => ih p

theorem check_sound (ha : k-3 ≤ a) (hb : k-3 ≤ b) (hc : k-3 ≤ c)
    (ba : ∀ i ∈ A, i < a) (bb : ∀ i ∈ B, i < b) (bc : ∀ i ∈ C, i < c)
    (len : C.length = k) (rg : RG C) (good : EqualList a b c (A.zip (B.zip C)))
    {t : ℕ} (ht : check k A B t = true) : False := by
  obtain ⟨bit,hb',hp⟩ := cover_plane C len rg
  unfold check at ht
  have e := beq_iff_eq.mp ht
  have s : (scan k A B (t &&& 255) (t >>> 8)).testBit bit = true := by
    rw [e, full, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hb'
  obtain ⟨v,hv⟩ := scan_mem s
  exact probe_sound ⟨hb',hp⟩ ha hb hc ba bb bc len good v hv
end Hamming.Mask

namespace Hamming.Mask

def words : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n+1, m => (List.range (m+1)).flatMap fun i =>
    (words n (max m (i+1))).map (i :: ·)

theorem complete_aux (C L : List ℕ) (m : ℕ) (seen : ∀ j : ℕ, j ∈ L ↔ j < m)
    (rg : RG (L ++ C)) : C ∈ words C.length m ∧ (∀ i ∈ C, i < m + C.length) := by
  induction C generalizing L m with
  | nil => simp [words]
  | cons j C ih =>
    have hj : j ≤ m := by
      by_contra h
      exact Nat.lt_irrefl m ((seen m).mp (rg L j C rfl m (by omega)))
    have seen' (v : ℕ) : v ∈ L ++ [j] ↔ v < max m (j+1) := by
      simp only [List.mem_append, List.mem_singleton, seen]
      omega
    obtain ⟨he,hb⟩ := ih _ _ seen' (by simpa using rg)
    rw [List.length_cons, words]
    refine ⟨List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨C,he,rfl⟩⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    · have := hb x h
      omega

theorem complete {C : List ℕ} {k : ℕ} (rg : RG C) (len : C.length = k) :
    C ∈ words k 0 ∧ (∀ i ∈ C, i < k) := by
  subst k
  simpa using complete_aux C [] 0 (by simp) (by simpa)

def ordered : List ℕ → List ℕ → Bool
  | a::a'::A, b::b'::B =>
    (a != a' || decide (b ≤ b')) && ordered (a'::A) (b'::B)
  | _, _ => true

theorem ord {A B : List ℕ}
    (h : (A.zip B).Pairwise (fun x y => x.1 = y.1 → x.2 ≤ y.2)) :
    ordered A B = true := by
  induction A generalizing B with
  | nil => simp [ordered]
  | cons a A ih =>
    cases A with
    | nil => cases B <;> simp [ordered]
    | cons u A =>
      match B with
      | [] => rfl
      | [b] => rfl
      | b::v::B =>
        rw [List.zip_cons_cons, List.pairwise_cons] at h
        have h' : a = u → b ≤ v := h.1 (u,v) (by simp)
        rw [ordered, Bool.and_eq_true]
        exact ⟨by by_cases e : a = u <;> simp_all, ih h.2⟩

def first (k : ℕ) := (words k 0).filter fun A =>
  decide (A.Pairwise (· ≤ ·)) && A.all (· < 6) &&
    (List.range 5).all (fun i => decide (A.count (i+1) ≤ A.count i))

def second (k : ℕ) (A : List ℕ) := (words k 0).filter (ordered A)

def Closed (k : ℕ) (A : List ℕ) := Done k A (second k A)
def All (k : ℕ) := ∀ A ∈ first k, Closed k A

theorem assembled {k : ℕ} {A : List ℕ} {l : List (List ℕ)}
    (h : Done k A l) (e : (second k A == l) = true) : Closed k A := by
  unfold Closed
  rwa [beq_iff_eq.mp e]

theorem exclude {k a b c : ℕ} (cert : All k) (pos : 0 < k) (ha : k-3 ≤ a)
    (hb : k-3 ≤ b) (hc : k-3 ≤ c) (cap : a ≤ 6 ∨ k ≤ 6)
    (S : Finset (Point a b c)) (he : Equalizes S) (hk : S.card = k) : False := by
  obtain ⟨A,B,C,la,lb,lc,⟨rg,sorted,cnt⟩,rb,rc,order,ba,bb,bc,good⟩ :=
    normalize_sorted S he hk pos
  have h : A ∈ first k := by
    refine List.mem_filter.mpr ⟨(complete rg la).1, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
    refine ⟨⟨sorted, ?_⟩, fun i _ => cnt i _ (by omega)⟩
    intro i hi
    have := ba i hi
    have := (complete rg la).2 i hi
    omega
  have h' : B ∈ second k A := List.mem_filter.mpr ⟨(complete rb lb).1,ord order⟩
  obtain ⟨_,ok⟩ := cert A h B h'
  exact check_sound ha hb hc ba bb bc lc rc good ok
end Hamming.Mask
