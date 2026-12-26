module
public import Hamming.Mask

@[expose] public section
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
