module
public import Hamming.EqualityLinks

@[expose] public section
namespace Hamming.Equality
open Mask

variable {a b c k : ℕ} {A B C : Word} {S : Finset (Point a b c)}

theorem Tree.pick_mem (t : Tree) (n : ℕ) : t.pick n ∈ t.all := by
  induction t generalizing n with
  | leaf v => simp [Tree.pick, Tree.all]
  | node l r hl hr =>
    rw [Tree.pick, Tree.all, List.mem_append]
    split
    · exact .inl (hl _)
    · exact .inr (hr _)

private theorem perm_of_usable {r z : ℕ} (ba : ∀ i ∈ A, i < a)
    (ok : usable A r z = true) :
    ∃ f : Equiv.Perm ℕ, (∀ i, f i < a ↔ i < a) ∧ (⇑f = applyMoves r z) := by
  induction r generalizing z with
  | zero => exact ⟨.refl _, fun _ => Iff.rfl, rfl⟩
  | succ r ih =>
    simp only [usable, Bool.and_eq_true, List.contains_iff_mem] at ok
    obtain ⟨f,hf,ef⟩ := ih ok.2
    let x := z &&& 15
    let y := (z >>> 4) &&& 15
    have hx : x < a := ba x ok.1.1
    have hy : y < a := ba y ok.1.2
    refine ⟨(Equiv.swap x y).trans f, ?_, ?_⟩
    · intro i
      rw [Equiv.trans_apply, hf, Equiv.swap_apply_def]
      split_ifs <;> omega
    · funext i
      rw [Equiv.trans_apply, ef, Equiv.swap_apply_def]
      rfl

/-- Lift a permutation of the first two coordinates to a permutation of the
whole rows, including repeated pairs in the projection. -/
private theorem lift_perm {α β : Type} {f : α → β} {L : List α} {M : List β}
    (perm : (L.map f).Perm M) : ∃ T : List α, T.Perm L ∧ T.map f = M := by
  induction M generalizing L with
  | nil =>
    have : L = [] := List.length_eq_zero_iff.mp (by simpa using perm.length_eq)
    exact ⟨[],by simp [this],rfl⟩
  | cons t M ih =>
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_cons_self ..))
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hu
    have h : (l ++ u :: r).Perm (u :: (l ++ r)) := List.perm_middle
    have p := (h.symm.map f).trans perm
    rw [List.map_cons] at p
    obtain ⟨T,hT,e⟩ := ih p.cons_inv
    exact ⟨u::T,(List.Perm.cons u hT).trans h.symm,by rw [List.map_cons,e]⟩

private theorem permuted {U : Word} (la : A.length = k) (lb : B.length = k)
    (lc : C.length = k) (lu : U.length = k) (src : Renamed S (rows A B C))
    {f g : Equiv.Perm ℕ} (hf : ∀ i, f i < a ↔ i < a) (hg : ∀ i, g i < b ↔ i < b)
    (p : ((A.map f).zip (B.map g)).Perm (A.zip U)) :
    ∃ C' : Word, C'.length = k ∧ Renamed S (rows A U C') := by
  let L := rows A B C
  let h : Row → Row := fun z => (f z.1,g z.2.1,z.2.2)
  let fst : Row → ℕ := fun z => z.1
  let snd : Row → ℕ := fun z => z.2.1
  let trd : Row → ℕ := fun z => z.2.2
  let pr : Row → ℕ × ℕ := fun z => (fst z, snd z)
  have ae : L.map fst = A := List.map_fst_zip (by simp [la,lb,lc])
  have be : L.map snd = B := by
    change L.map (Prod.fst ∘ Prod.snd) = B
    rw [← List.map_map]
    unfold L rows
    rw [List.map_snd_zip (by simp [la,lb,lc]),List.map_fst_zip (by simp [lb,lc])]
  have pq : ((L.map h).map pr).Perm (A.zip U) := by
    have e : (L.map h).map pr = ((L.map fst).map f).zip ((L.map snd).map g) := by
      rw [List.map_map, List.map_map, List.map_map, List.zip_map']
      rfl
    rw [e,ae,be]
    exact p
  obtain ⟨T,hT,eT⟩ := lift_perm pq
  have a' : T.map fst = A := by
    have e := congrArg (List.map Prod.fst) eT
    rw [List.map_map,List.map_fst_zip (by simp [la,lu])] at e
    exact e
  have u' : T.map snd = U := by
    have e := congrArg (List.map Prod.snd) eT
    rw [List.map_map,List.map_snd_zip (by simp [la,lu])] at e
    exact e
  have e : rows A U (T.map trd) = T := by
    rw [← a',← u',rows,List.zip_map',List.zip_map']
    exact List.map_id' T
  refine ⟨T.map trd,by simp [hT.length_eq,L,rows,la,lb,lc],?_⟩
  rw [e]
  obtain ⟨f₀,g₀,h₀,hf₀,hg₀,hh₀,p₀⟩ := src
  refine ⟨f₀.trans f,g₀.trans g,h₀,fun i => (hf _).trans (hf₀ i),
    fun i => (hg _).trans (hg₀ i),hh₀,?_⟩
  have v := hT.trans (p₀.map h)
  rw [List.map_map] at v
  exact v

theorem project {tree : Tree} {codes : List ℕ}
    (links : Linked k A tree codes)
    (width : tree.all.all (fun U => U.length == k) = true)
    (mem : B ∈ codes.map (decode k))
    (la : A.length = k) (lb : B.length = k) (lc : C.length = k)
    (ba : ∀ i ∈ A, i < a) (bb : ∀ i ∈ B, i < b) (src : Renamed S (rows A B C)) :
    ∃ U ∈ tree.all, U.length = k ∧ ∃ C' : Word, C'.length = k ∧ Renamed S (rows A U C') := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
  have l := links q hq
  simp only [link, Bool.and_eq_true, decide_eq_true_iff] at l
  obtain ⟨⟨hx,hy⟩,perm⟩ := l
  obtain ⟨f,hf,ef⟩ := perm_of_usable ba hx
  obtain ⟨g,hg,eg⟩ := perm_of_usable bb hy
  have h := tree.pick_mem (q >>> 172)
  have lu := beq_iff_eq.mp (List.all_eq_true.mp width _ h)
  rw [← ef, ← eg] at perm
  exact ⟨_,h,lu,permuted la lb lc lu src hf hg perm⟩
end Hamming.Equality
