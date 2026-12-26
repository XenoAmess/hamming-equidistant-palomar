module
public import Hamming.Assembly
public import Hamming.EmbeddingFixed
public import Hamming.Formula.Prescribed
public import Hamming.Formula.Census

@[expose] public section
namespace Hamming.Formula

open Assembly Orbit Realize Embedding
open scoped Classical
noncomputable section

variable {s u v : Row} {k : ℕ}

private theorem card_congr {A B : Type} {i : Fintype A} {j : Fintype B} (e : A ≃ B) :
    @Fintype.card A i = @Fintype.card B j := @Fintype.card_congr A B i j e

private def Represented (k : ℕ) (s v : Row) (t : Entry) (S : Finset (Pt s)) : Prop :=
  t.rows.length = k ∧ (Survives (n:=s) v S ∧ FullSupport s S) ∧
    ∃ p : Presentation t.rows s, image p = S

private theorem at_support (h : Extends s u) (hv : Extends u v)
    (hs : Extends s v) (lo : 3 ≤ minSide u) (hi : minSide u ≤ 6)
    (hk : size u = k) (S : Finset (Pt s)) :
    (S.card = k ∧ Equalizes (S.image (incl hs)) ∧ FullSupport s S) ↔
      ∃ t ∈ table, Represented k s v t S := by
  have pos : 0 < k := by
    rw [← hk]
    unfold size value
    split_ifs <;> omega
  have ne (hc : S.card = k) := Finset.card_pos.mp (show 0 < S.card by omega)
  constructor
  · rintro ⟨hc,eq,prop⟩
    have sv := (Assembly.survives_iff hs S (ne hc)).mpr eq
    have su : Survives (n:=s) u S := by
      have larger (x : Row) (hx : Inside u.1 u.2.1 u.2.2 x) :
          Inside v.1 v.2.1 v.2.2 x :=
        ⟨hx.1.trans_le hv.1, hx.2.1.trans_le hv.2.1, hx.2.2.trans_le hv.2.2⟩
      exact fun x y hx hy => sv x y (larger x hx) (larger y hy)
    have small := (Assembly.survives_iff h S (ne hc)).mp su
    obtain ⟨t,ht,p,ep,et⟩ := complete_smaller complete lo hi h S small (hc.trans hk.symm)
    exact ⟨t,ht,et.trans hk,⟨sv,prop⟩,p,ep⟩
  · rintro ⟨t,ht,et,⟨sv,prop⟩,p,ep⟩
    have hc : S.card = k := by rw [← ep, image_card p (verified t ht).rows.1, et]
    exact ⟨hc,(Assembly.survives_iff hs S (ne hc)).mp sv,prop⟩

private theorem classes (k : ℕ) (s v : Row) :
    table.Pairwise (fun t r => ∀ S, Represented k s v t S → Represented k s v r S → False) := by
  refine Realize.distinct.imp_of_mem ?_
  rintro t r ht hr diff S ⟨_,_,p,ep⟩ ⟨_,_,q,eq⟩
  exact diff (same_of_image_eq p q (verified t ht).rows.1 (verified r hr).rows.1
    (ep.trans eq.symm))

private theorem scaled_sum {α : Type} (f : α → ℕ) (T : List α) :
    scale * (T.map f).sum = (T.map fun t => scale * f t).sum := by
  induction T with
  | nil => simp
  | cons t T ih => simp [Nat.mul_add, ih]

/-- The set S uses all the letters in the prescribed support box s,
and equalizes the ambient box v. The intermediate box u has dimension k. -/
theorem scaled_family (h : Extends s u) (hv : Extends u v)
    (hs : Extends s v) (lo : 3 ≤ minSide u) (hi : minSide u ≤ 6)
    (hk : size u = k) :
    scale * Fintype.card {S : Finset (Pt s) //
        S.card = k ∧ Equalizes (S.image (incl hs)) ∧ FullSupport s S} =
      totalCoeff (source k) s (spare v s) := by
  have partition := Equiv.subtypeEquivRight (at_support h hv hs lo hi hk)
  rw [Fintype.card_congr partition, disjoint_count _ _ (classes k s v), scaled_sum,
    source, sum_prescribed]
  apply congrArg List.sum
  refine List.map_congr_left fun t ht => ?_
  by_cases len : t.rows.length = k
  · have card := orbit_count t.rows s (fun S => Survives (n:=s) v S ∧ FullSupport s S)
      (verified t ht).rows.1
    rw [Automorph.table_card t ht] at card
    rw [ite_eq_left len, prescribed_perm, ← fixed_card (verified t ht) hs.1 hs.2.1 hs.2.2]
    refine Eq.trans ?_ (congrArg (scale / t.group * ·)
      (card.symm.trans (card_congr (Equiv.refl _))))
    rw [Nat.mul_comm _ t.group, ← Nat.mul_assoc, Nat.div_mul_cancel (denominators t ht)]
    apply congrArg (scale * ·)
    exact card_congr (Equiv.subtypeEquivRight (fun _ => and_iff_right len))
  · have z : Fintype.card {S // Represented k s v t S} = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_,hh⟩ => len hh.1⟩
    rw [z, Nat.mul_zero, ite_eq_right len]

open Changes (Profile fixed)

theorem smaller (p : Profile) : Extends p.2.1 (leastBox p.1 p.2.1) :=
  ⟨le_max_right .., le_max_right .., le_max_right ..⟩

theorem larger (p : Profile) (e : ℕ) : Extends (leastBox p.1 p.2.1) (ambient p e) := by
  simp only [Extends, ambient, leastBox]
  omega

theorem in_box (p : Profile) (e : ℕ) : Extends p.2.1 (ambient p e) :=
  ⟨(smaller p).1.trans (larger p e).1, (smaller p).2.1.trans (larger p e).2.1,
    (smaller p).2.2.trans (larger p e).2.2⟩

/-- Each of the 137 entries counts equalizers on the indicated initial
letter sets, even when the larger box has a different minimum size. -/
theorem profile_count (p : Profile) (hp : p ∈ fixed) {e n : ℕ} (he : (e,n) ∈ p.2.2) :
    Fintype.card {S : Finset (Pt p.2.1) //
      S.card = p.1 ∧ Equalizes (S.image (incl (in_box p e))) ∧ FullSupport p.2.1 S} = n := by
  obtain ⟨lo,hi,hk,_⟩ := profile_data p hp
  apply Nat.eq_of_mul_eq_mul_left (show 0 < scale by decide)
  exact (scaled_family (smaller p) (larger p e) (in_box p e) lo hi hk).trans
    (profile_coeff p hp he)

end
end Hamming.Formula
