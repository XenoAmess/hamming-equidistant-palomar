module
public import Hamming.Cross
public import Hamming.Formula.Zero

@[expose] public section
namespace Hamming.Formula

open Orbit Assembly
open Changes (Profile fixed)
open scoped Classical
noncomputable section

variable {s u v : Row} {k : ℕ}

/-- The three coordinate conditions used by the two enumerations agree. -/
theorem full_iff (s : Row) (S : Finset (Pt s)) :
    Cross.Full S ↔ Embedding.FullSupport s S := by
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨fun i => ?_,fun j => ?_,fun l => ?_⟩
    · obtain ⟨j,l,h⟩ := a i
      exact ⟨(i,j,l),h,rfl⟩
    · obtain ⟨i,l,h⟩ := b j
      exact ⟨(i,j,l),h,rfl⟩
    · obtain ⟨i,j,h⟩ := c l
      exact ⟨(i,j,l),h,rfl⟩
  · rintro ⟨a,b,c⟩
    refine ⟨fun i => ?_,fun j => ?_,fun l => ?_⟩
    · obtain ⟨x,h,rfl⟩ := a i
      exact ⟨x.2.1,x.2.2,h⟩
    · obtain ⟨x,h,rfl⟩ := b j
      exact ⟨x.1,x.2.2,h⟩
    · obtain ⟨x,h,rfl⟩ := c l
      exact ⟨x.1,x.2.1,h⟩

private theorem change_letters {a b c x y z : ℕ} (S : Finset (Point a b c))
    (i i' : Fin a ↪ Fin x) (j j' : Fin b ↪ Fin y) (l l' : Fin c ↪ Fin z) :
    Cross.tested i j l S → Cross.tested i' j' l' S := by
  intro test
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair i i' i.injective i'.injective
  obtain ⟨q,hq⟩ := Equiv.Perm.exists_extending_pair j j' j.injective j'.injective
  obtain ⟨r,hr⟩ := Equiv.Perm.exists_extending_pair l l' l.injective l'.injective
  unfold Cross.tested at test ⊢
  simpa only [Cross.rename, Finset.image_image, Function.comp_def, hp, hq, hr] using
    Cross.stable_equalizes p q r _ test

/-- Prescribing any three injections gives the same count as prescribing
the three initial letter sets. -/
theorem cross_count (k : ℕ) (h : Extends s v)
    (i : Fin s.1 ↪ Fin v.1) (j : Fin s.2.1 ↪ Fin v.2.1) (l : Fin s.2.2 ↪ Fin v.2.2) :
    Cross.census k (Cross.tested i j l) =
      Fintype.card {S : Finset (Pt s) //
        S.card = k ∧ Equalizes (S.image (incl h)) ∧ Embedding.FullSupport s S} := by
  rw [← Cross.equalizer_enumeration]
  refine Fintype.card_congr (Equiv.subtypeEquivRight ?_)
  intro S
  have e : Cross.tested i j l S ↔ Equalizes (S.image (incl h)) :=
    ⟨change_letters S i (Fin.castLEEmb h.1) j (Fin.castLEEmb h.2.1) l (Fin.castLEEmb h.2.2),
      change_letters S (Fin.castLEEmb h.1) i (Fin.castLEEmb h.2.1) j (Fin.castLEEmb h.2.2) l⟩
  rw [full_iff s, e]
  exact and_congr_right fun _ => and_comm

/-- The second enumeration and the template sum agree on each individual
support. Both sides refer to k rows even if the ambient dimension changes. -/
theorem cross_sum (h : Extends s u) (hv : Extends u v)
    (lo : 3 ≤ minSide u) (hi : minSide u ≤ 6) (hk : size u = k)
    (i : Fin s.1 ↪ Fin v.1) (j : Fin s.2.1 ↪ Fin v.2.1) (l : Fin s.2.2 ↪ Fin v.2.2) :
    scale * Cross.census k (Cross.tested i j l) =
      (Realize.table.map fun t =>
        if t.rows.length = k then scale / t.group * prescribed t s v else 0).sum := by
  have hs : Extends s v :=
    ⟨h.1.trans hv.1, h.2.1.trans hv.2.1, h.2.2.trans hv.2.2⟩
  rw [cross_count k hs, scaled_family h hv hs lo hi hk, source, sum_prescribed]

/-- Specializing the second enumeration at the 137 test boxes yields the
recorded values for arbitrary choices of prescribed letters. -/
theorem profile_census (p : Profile) (hp : p ∈ fixed) {e n : ℕ} (he : (e,n) ∈ p.2.2)
    (i : Fin p.2.1.1 ↪ Fin (ambient p e).1)
    (j : Fin p.2.1.2.1 ↪ Fin (ambient p e).2.1)
    (l : Fin p.2.1.2.2 ↪ Fin (ambient p e).2.2) :
    Cross.census p.1 (Cross.tested i j l) = n :=
  (cross_count p.1 (in_box p e) i j l).trans (profile_count p hp he)

/-- The same entry applies to any larger box with the same spare-letter flags. -/
theorem census_same_flags (p : Profile) (hp : p ∈ fixed) {e n : ℕ} (he : (e,n) ∈ p.2.2)
    (hv : Extends (leastBox p.1 p.2.1) v)
    (hf : spare v p.2.1 = spare (ambient p e) p.2.1)
    (i : Fin p.2.1.1 ↪ Fin v.1) (j : Fin p.2.1.2.1 ↪ Fin v.2.1)
    (l : Fin p.2.1.2.2 ↪ Fin v.2.2) :
    Cross.census p.1 (Cross.tested i j l) = n := by
  obtain ⟨lo,hi,hk,_⟩ := profile_data p hp
  apply Nat.eq_of_mul_eq_mul_left (show 0 < scale by decide)
  rw [cross_sum (smaller p) hv lo hi hk, ← sum_prescribed, ← source, hf, profile_coeff p hp he]

theorem unlisted_census_zero (sort : s.1 ≤ s.2.1 ∧ s.2.1 ≤ s.2.2)
    (range : (k = 7 ∧ s.1 ≤ 3) ∨ (k = 8 ∧ s.1 ≤ 4) ∨ (k = 9 ∧ s.1 ≤ 6))
    (absent : ¬ ∃ p ∈ fixed, p.1 = k ∧ p.2.1 = s)
    (hv : Extends (leastBox k s) v)
    (i : Fin s.1 ↪ Fin v.1) (j : Fin s.2.1 ↪ Fin v.2.1) (l : Fin s.2.2 ↪ Fin v.2.2) :
    Cross.census k (Cross.tested i j l) = 0 := by
  have h : Extends s v :=
    ⟨(le_max_right ..).trans hv.1,(le_max_right ..).trans hv.2.1,
      (le_max_right ..).trans hv.2.2⟩
  exact (cross_count k h i j l).trans (unlisted_zero sort range absent hv h)

end
end Hamming.Formula
