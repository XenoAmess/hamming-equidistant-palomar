module
public import Hamming.EqualityMask

@[expose] public section
namespace Hamming.Equality
open Mask

variable {a b c k bit : ℕ} {A B C : Word}

theorem coinc_iff (k r s n bit : ℕ) :
    (coinc k r s n).testBit bit = true ↔
      ∃ v < n, (plane k r v).testBit bit = true ∧ (plane k s v).testBit bit = true := by
  induction n with
  | zero => simp [coinc]
  | succ n ih =>
    simp only [coinc, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true, ih]
    constructor
    · rintro (h | ⟨v,hv,h⟩)
      · exact ⟨n, Nat.lt_succ_self _, h⟩
      · exact ⟨v, by omega, h⟩
    · rintro ⟨v,hv,h⟩
      by_cases e : v = n
      · subst v; exact .inl h
      · exact .inr ⟨v, by omega, h⟩

def Ref (k bit p x : ℕ) (C : Word) : Prop :=
  ∀ r : ℕ, r < k → ∀ d, C[r]? = some d →
    ((ready k r p).testBit bit = true ↔ d = x)

theorem ref_exists {p : ℕ} (h : Models k bit C) (len : C.length = k)
    (rg : RG C) (bd : ∀ v ∈ C, v < c) (hc : k-4 ≤ c)
    (hp : legal k p = true) : ∃ x < c, Ref k bit p x C := by
  unfold legal at hp
  split at hp
  next hf =>
    refine ⟨p, Nat.lt_of_lt_of_le (of_decide_eq_true hp) hc, ?_⟩
    intro r hr d hd
    rw [ready_eq, choosePlane, ite_eq_left hf, h.2 _ hr, hd, Option.some.injEq]
  next hf =>
    have hs : p - 9 < k := of_decide_eq_true hp
    let x := C[p-9]'(by omega)
    have he : C[p-9]? = some x := List.getElem?_eq_getElem (by omega)
    have hx := List.mem_of_getElem? he
    refine ⟨x, bd _ hx, ?_⟩
    intro r hr d hd
    simp only [ready_eq, choosePlane, ite_eq_right hf, coinc_iff, h.2 r hr, h.2 _ hs,
      he, hd, Option.some.injEq]
    exact ⟨fun ⟨_,_,h₁,h₂⟩ => h₁.trans h₂.symm,
      fun e => ⟨x,(complete rg len).2 x hx,e,rfl⟩⟩

theorem row_sound {X Y d i j u v : ℕ}
    (hb : bit < width k)
    (hi : X.testBit bit = true ↔ d = i)
    (hj : Y.testBit bit = true ↔ d = j)
    (h : (acceptRow (full k) X Y u v).testBit bit = true) :
    (u + miss i d ≠ 0) ∧ (v + miss j d ≠ 0) ∧
      (u + miss i d ≠ v + miss j d) := by
  have hf : (full k).testBit bit = true := by simp [full, Nat.testBit_two_pow_sub_one, hb]
  have ei : X.testBit bit = decide (d = i) := by rw [Bool.eq_iff_iff, hi, decide_eq_true_iff]
  have ej : Y.testBit bit = decide (d = j) := by rw [Bool.eq_iff_iff, hj, decide_eq_true_iff]
  unfold acceptRow at h
  split_ifs at h <;> by_cases di : d = i <;> by_cases dj : d = j <;>
    simp [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, hf, ei, ej, di, dj] at h <;>
    unfold miss <;> split_ifs <;> omega

theorem sieve_sound {x y z w i j u v r : ℕ} (hb : bit < width k)
    (hc : r + C.length = k)
    (hp : ∀ s : ℕ, s < C.length → ∀ d, C[s]? = some d →
      ((ready k (r+s) i).testBit bit = true ↔ d = u) ∧
      ((ready k (r+s) j).testBit bit = true ↔ d = v))
    (t : (sieve k x y z w i j A B r).testBit bit = true) :
    ∀ e ∈ rows A B C, ¬ ((x,y,u) = e ∨ (z,w,v) = e ∨ D (x,y,u) e = D (z,w,v) e) := by
  unfold rows
  induction A generalizing B C r with
  | nil => simp
  | cons a A ih =>
    cases B with
    | nil => simp
    | cons b B =>
      cases C with
      | nil => simp
      | cons d C =>
        rw [sieve, Nat.testBit_and, Bool.and_eq_true] at t
        have p := hp 0 (by simp) d rfl
        have hd := row_sound hb p.1 p.2 t.1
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
          · intro s hs d he
            rw [show r+1+s = r+(s+1) by omega]
            exact hp (s+1) (by simpa) d he

theorem has_sound {x : ℕ} (ha : k-4 ≤ a) (ba : ∀ i ∈ A, i < a)
    (t : has k A x = true) : x < a := by
  simp [has] at t
  exact t.elim (fun h => by omega) (ba x)

theorem query_sound (h : Models k bit C) (ha : k-4 ≤ a) (hb : k-4 ≤ b) (hc : k-4 ≤ c)
    (ba : ∀ i ∈ A, i < a) (bb : ∀ i ∈ B, i < b) (bc : ∀ i ∈ C, i < c)
    (len : C.length = k) (rg : RG C) (good : EqualList a b c (rows A B C))
    (t : ℕ) (ht : (query k A B t).testBit bit = true) : False := by
  unfold query at ht
  dsimp only at ht
  split at ht
  next oks =>
    simp only [Bool.and_eq_true] at oks
    obtain ⟨⟨⟨⟨⟨ox,oy⟩,oz⟩,ow⟩,oi⟩,oj⟩ := oks
    obtain ⟨u,iu,pu⟩ := ref_exists h len rg bc hc oi
    obtain ⟨v,iv,pv⟩ := ref_exists h len rg bc hc oj
    obtain ⟨e,he,hw⟩ := good (_,_,_) (_,_,_)
      ⟨has_sound ha ba ox, has_sound hb bb oy, iu⟩
      ⟨has_sound ha ba oz, has_sound hb bb ow, iv⟩
    apply sieve_sound (C := C) h.1 (by simpa only [Nat.zero_add] using len) _ ht e he hw
    intro s hs d hd
    rw [Nat.zero_add]
    exact ⟨pu _ (by omega) _ hd, pv _ (by omega) _ hd⟩
  next => simp at ht

theorem union_mem {n t : ℕ} (h : (unionQueries k A B n t).testBit bit = true) :
    ∃ v, (query k A B v).testBit bit = true := by
  induction n generalizing t with
  | zero => simp [unionQueries] at h
  | succ n ih =>
    rw [unionQueries, Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (fun p => ⟨_,p⟩) fun p => ih p

theorem selects_eq {L : Word} {r : ℕ} (h : Models k bit C)
    (len : C.length = k) (len' : r + L.length = k)
    (hit : (selects k L r).testBit bit = true) : L = C.drop r := by
  induction L generalizing r with
  | nil =>
    have : C.length ≤ r := by simp at len'; omega
    simp [List.drop_eq_nil_of_le this]
  | cons d L ih =>
    rw [selects, Nat.testBit_and, Bool.and_eq_true] at hit
    rw [List.length_cons] at len'
    have hd := (h.2 r (by omega) d).mp hit.1
    rw [ih (r := r+1) (by omega) hit.2]
    rw [List.drop_eq_getElem_cons (by omega : r < C.length)]
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hd
    rw [hd]

theorem positive_sound {cs : List Word} (h : Models k bit C) (len : C.length = k)
    (hit : (positive k cs).testBit bit = true) : C ∈ cs := by
  induction cs with
  | nil => simp [positive] at hit
  | cons d cs ih =>
    rw [positive, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with t | t
    · split at t
      next hl =>
        have := selects_eq h len (by simpa using hl : 0 + d.length = k) t
        simp [this]
      next => simp at t
    · exact List.mem_cons_of_mem _ (ih t)

theorem verified {qs : Batch} (cert : Checked k A qs)
    (hbmem : B ∈ qs.map Prod.fst)
    (ha : k-4 ≤ a) (hb : k-4 ≤ b) (hc : k-4 ≤ c)
    (ba : ∀ i ∈ A, i < a) (bb : ∀ i ∈ B, i < b) (bc : ∀ i ∈ C, i < c)
    (len : C.length = k) (rg : RG C) (good : EqualList a b c (rows A B C)) :
    rows A B C ∈ output A qs := by
  obtain ⟨bit,lim,ph⟩ := cover_plane C len rg
  have h : Models k bit C := ⟨lim, ph⟩
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hbmem
  have chk := cert q hq
  unfold verify at chk
  dsimp only at chk
  have e := congrArg (fun t : ℕ => t.testBit bit) (beq_iff_eq.mp chk)
  simp only [Nat.testBit_or, full, Nat.testBit_two_pow_sub_one,
    decide_eq_true lim, Bool.or_eq_true] at e
  rcases e with bad | ok
  · obtain ⟨t,ht⟩ := union_mem bad
    exact (query_sound h ha hb hc ba bb bc len rg good t ht).elim
  · exact List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨C,positive_sound h len ok,rfl⟩⟩

end Hamming.Equality

