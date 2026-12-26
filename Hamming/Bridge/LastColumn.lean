module
public import Hamming.Normalize

@[expose] public section
/-!
After a reordering of the first two columns, the third column may no longer
be a restricted growth word. Minimize just that column while keeping both
the row order and the first two columns fixed.
-/

namespace Hamming.Equality

variable {a b c : ℕ} {S : Finset (Point a b c)}

private theorem recover {L : List Row} (he : Equalizes S) (pos : 0 < S.card)
    (src : Renamed S L) :
    (∀ z ∈ L, Inside a b c z) ∧ L.Nodup ∧ EqualList a b c L := by
  obtain ⟨f,g,h,hf,hg,hh,p⟩ := src
  let row (z : Point a b c) : Row := (f z.1.val, g z.2.1.val, h z.2.2.val)
  have inj : Function.Injective row := by
    intro x y eq
    simpa only [row, Prod.ext_iff, Equiv.apply_eq_iff_eq, Fin.val_eq_val] using eq
  have mem (z : Point a b c) (hz : z ∈ S) : row z ∈ L :=
    p.mem_iff.mpr (List.mem_map_of_mem (Finset.mem_toList.mpr hz))
  refine ⟨?_, p.nodup_iff.mpr (S.nodup_toList.map inj), ?_⟩
  · intro z hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp (p.mem_iff.mp hz)
    exact ⟨(hf _).mpr w.1.isLt, (hg _).mpr w.2.1.isLt, (hh _).mpr w.2.2.isLt⟩
  · have pre (x : Row) (hx : Inside a b c x) : ∃ u, row u = x := by
      refine ⟨(⟨f.symm x.1, (hf _).mp (by simpa using hx.1)⟩,
        ⟨g.symm x.2.1, (hg _).mp (by simpa using hx.2.1)⟩,
        ⟨h.symm x.2.2, (hh _).mp (by simpa using hx.2.2)⟩), ?_⟩
      simp [row]
    intro x y hx hy
    obtain ⟨u, rfl⟩ := pre x hx
    obtain ⟨v, rfl⟩ := pre y hy
    by_cases hu : u ∈ S
    · exact ⟨_, mem u hu, .inl rfl⟩
    by_cases hv : v ∈ S
    · exact ⟨_, mem v hv, .inr (.inl rfl)⟩
    by_cases eq : u = v
    · obtain ⟨z,hz⟩ := Finset.card_pos.mp pos
      exact ⟨_, mem z hz, .inr (.inr (by rw [eq]))⟩
    obtain ⟨z,hz,w⟩ := he _ hu _ hv eq
    refine ⟨_, mem z hz, .inr (.inr ?_)⟩
    simpa only [row, D, dist, Equiv.apply_eq_iff_eq, Fin.val_eq_val] using w

private theorem last_bounds {A B D : List ℕ} (ab : A.length = B.length)
    (bd : B.length = D.length)
    (fit : ∀ z ∈ A.zip (B.zip D), Inside a b c z) :
    (∀ i ∈ A, i < a) ∧ (∀ i ∈ B, i < b) ∧ (∀ i ∈ D, i < c) := by
  let L := A.zip (B.zip D)
  have projA : L.map Prod.fst = A := List.map_fst_zip (by simp [ab, bd])
  have pair : L.map Prod.snd = B.zip D := List.map_snd_zip (by simp [ab, bd])
  have projB : (L.map Prod.snd).map Prod.fst = B := by
    rw [pair, List.map_fst_zip bd.le]
  have projD : (L.map Prod.snd).map Prod.snd = D := by
    rw [pair, List.map_snd_zip bd.ge]
  rw [List.map_map] at projB projD
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [← projA] at hi
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    exact (fit _ hz).1
  · intro i hi
    rw [← projB] at hi
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    exact (fit _ hz).2.1
  · intro i hi
    rw [← projD] at hi
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    exact (fit _ hz).2.2

private theorem swap_last {A B D : List ℕ} {x y : ℕ}
    (src : Renamed S (A.zip (B.zip D))) (hx : x < c) (hy : y < c) :
    Renamed S (A.zip (B.zip (D.map (Equiv.swap x y)))) := by
  obtain ⟨f,g,h,hf,hg,hh,p⟩ := src
  refine ⟨f,g,h.trans (Equiv.swap x y),hf,hg,?_,?_⟩
  · intro i
    rw [Equiv.trans_apply, Equiv.swap_apply_def, ← hh i]
    split_ifs <;> simp_all only [iff_self]
  · rw [List.zip_map_right, List.zip_map_right]
    have q := p.map (Prod.map id (Prod.map id (Equiv.swap x y)))
    rw [List.map_map] at q
    exact q

-- The same fixed-length minimization and transposition argument as in Normalize.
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

theorem finish {a b c : ℕ} {S : Finset (Point a b c)}
    (he : Equalizes S) (pos : 0 < S.card) {A B C : List ℕ}
    (ab : A.length = B.length) (bc : B.length = C.length)
    (src : Renamed S (A.zip (B.zip C))) :
    ∃ D : List ℕ, D.length = C.length ∧ RG D ∧
      (∀ i ∈ A, i < a) ∧ (∀ i ∈ B, i < b) ∧ (∀ i ∈ D, i < c) ∧
      Renamed S (A.zip (B.zip D)) ∧ (A.zip (B.zip D)).Nodup ∧
      EqualList a b c (A.zip (B.zip D)) := by
  let P := fun D : List ℕ => D.length = C.length ∧ Renamed S (A.zip (B.zip D))
  obtain ⟨D,⟨len,ren⟩,optimal⟩ := leastWord C.length P ⟨C, rfl, src⟩ (fun _ p => p.1)
  obtain ⟨fit,nd,eq⟩ := recover he pos ren
  obtain ⟨ha,hb,hc⟩ := last_bounds ab (bc.trans len.symm) fit
  refine ⟨D,len,restricted hc ?_,ha,hb,hc,ren,nd,eq⟩
  intro x y lt hx
  exact optimal _ ⟨by rw [List.length_map, len], swap_last ren hx (lt.trans hx)⟩

end Hamming.Equality
