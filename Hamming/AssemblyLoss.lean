module
public import Hamming.Assembly

@[expose] public section
namespace Hamming.Assembly
open Formula Orbit
open Loss (E)
open scoped Classical
noncomputable section

variable {u v : Row} {x y n : ℕ}

/-- Increasing the minimum order from three eliminates all the old bases. -/
theorem three_to_four (hu : minSide u = 3) (hv : 4 ≤ minSide v) (h : Extends u v) :
    ∀ S : Finset (Pt u), Basis S → ¬ Equalizes (S.image (incl h)) :=
  (none_survive_iff h).mp ((nonbinary_survival (by omega) h).trans (Loss.three_to_four hu hv))

theorem four_to_five (hu : minSide u = 4) (hv : 5 ≤ minSide v) (h : Extends u v) :
    ∀ S : Finset (Pt u), Basis S → ¬ Equalizes (S.image (incl h)) :=
  (none_survive_iff h).mp ((nonbinary_survival (by omega) h).trans (Loss.four_to_five hu hv))

theorem six_or_more (hu : 6 ≤ minSide u) (h : Extends u v) :
    ∀ S : Finset (Pt u), Basis S → Equalizes (S.image (incl h)) := by
  apply (all_survive_iff h).mp
  have lo : 3 ≤ minSide u := by omega
  exact (nonbinary_survival lo h).trans
    ((Loss.six_to_seven hu v).trans (nonbinary_count lo).symm)

theorem six_to_seven (hu : minSide u = 6) (hv : 7 ≤ minSide v) (h : Extends u v)
    (S : Finset (Pt u)) (hs : Basis S) :
    Equalizes (S.image (incl h)) ∧ ¬ Basis (S.image (incl h)) := by
  refine ⟨six_or_more hu.ge h S hs,?_⟩
  intro hb
  have old := ((basis_iff (exact_min (u:=u) (by omega)) S).mp hs).2
  have new := ((basis_iff (exact_min (u:=v) (by omega)) _).mp hb).2
  rw [Finset.card_image_of_injective _ (incl_injective h),old] at new
  unfold size value at new
  split_ifs at new <;> omega

theorem lost_count (lo : 3 ≤ min (min x y) n) :
    lost (step x y n) = Loss.lost x y n := by
  rw [lost_eq, nonbinary_survival (u:=(x,y,n)) lo]
  change N x y n - _ = _
  rw [nonbinary_count lo]
  rfl

theorem fresh_count (lo : 3 ≤ min (min x y) n)
    (same : size (x,y,n) = size (x,y,n+1)) :
    fresh (step x y n) = Loss.fresh x y n := by
  have lo' : 3 ≤ min (min x y) (n+1) := by omega
  have old := exact_min (u:=(x,y,n)) lo
  rw [same] at old
  rw [fresh_eq _ old (exact_min (u:=(x,y,n+1)) lo'),nonbinary_survival (u:=(x,y,n)) lo]
  change N x y (n+1) - _ = _
  rw [nonbinary_count lo']
  rfl

theorem lost_terms (lo : 3 ≤ min (min x y) n) :
    lost (step x y n) =
      (((Changes.table (min (min x y) n)).filter (Loss.endsAt n)).map (Loss.coeff x y)).sum :=
  (lost_count lo).trans (Loss.lost_eq x y n)

/-- The dimension changes precisely at these three increases of the unique minimum. -/
theorem changes_iff (lo : 3 ≤ min (min x y) n) :
    size (x,y,n) ≠ size (x,y,n+1) ↔ n < min x y ∧ (n = 3 ∨ n = 4 ∨ n = 6) := by
  simp only [size,minSide]
  by_cases hl : n < min x y
  · rw [min_eq_right hl.le,min_eq_right (show n+1 ≤ min x y by omega)]
    rcases show n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n by omega with rfl|rfl|rfl|rfl|hn
    · simp [value,hl]
    · simp [value,hl]
    · simp [value]
    · simp [value,hl]
    simp [value, show n ≠ 2 by omega,show n+1 ≠ 2 by omega,show ¬ n ≤ 4 by omega,
      show ¬ n+1 ≤ 4 by omega,show ¬ n ≤ 6 by omega,show ¬ n+1 ≤ 6 by omega]
    omega
  rw [min_eq_left (show min x y ≤ n by omega),min_eq_left (show min x y ≤ n+1 by omega)]
  simp [hl]

theorem fresh_terms (lo : 3 ≤ min (min x y) n)
    (same : size (x,y,n) = size (x,y,n+1)) :
    fresh (step x y n) = ((Changes.table (min (min x y) n)).map fun t =>
      Loss.coeff x y t * Loss.gain n t.2.2.2).sum := by
  rw [fresh_count lo same]
  apply Loss.fresh_eq
  by_cases hl : n < min x y
  · rw [min_eq_right hl.le,min_eq_right (show n+1 ≤ min x y by omega)]
    have fixed := mt (changes_iff lo).mpr (not_not.mpr same)
    rcases (show n = 5 ∨ 7 ≤ n by omega) with rfl|hn
    · rfl
    unfold Changes.table
    split_ifs <;> first | omega | rfl
  rw [min_eq_left (show min x y ≤ n by omega),min_eq_left (show min x y ≤ n+1 by omega)]

theorem examples :
    N 3 3 3 = 120042 ∧ N 3 3 4 = 110844 ∧ N 3 4 4 = 11664 ∧
    N 3 3 5 = 277020 ∧ N 3 3 6 = 554040 ∧ N 3 3 7 = 969570 ∧
    R (show Extends (3,3,4) (3,4,4) from ⟨by decide,by decide,by decide⟩) = 2916 ∧
    fresh (show Extends (3,3,4) (3,4,4) from ⟨by decide,by decide,by decide⟩) = 8748 ∧
    lost (step 3 3 4) = 36 ∧ fresh (step 3 3 4) = 166212 ∧
    R (step 3 3 4) = 110808 := by
  have old := exact_min (u:=(3,3,4)) (by decide)
  have new := exact_min (u:=(3,4,4)) (by decide)
  rw [lost_count (by decide),fresh_count (by decide) (by decide),fresh_eq _ old new]
  simp only [nonbinary_count (show 3 ≤ min (min 3 3) 3 by decide),
    nonbinary_count (show 3 ≤ min (min 3 3) 4 by decide),
    nonbinary_count (show 3 ≤ min (min 3 4) 4 by decide),
    nonbinary_count (show 3 ≤ min (min 3 3) 5 by decide),
    nonbinary_count (show 3 ≤ min (min 3 3) 6 by decide),
    nonbinary_count (show 3 ≤ min (min 3 3) 7 by decide),
    nonbinary_survival (u:=(3,3,4)) (by decide)]
  exact Loss.examples

theorem three_loss {x y : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) :
    lost (step x y 3) =
      729*x.choose 3*y.choose 3 +
      26244*(x.choose 3*E y 3 + E x 3*y.choose 3) +
      39123*E x 3*E y 3 +
      36*(E x 3*E y 4 + E x 4*E y 3) +
      48600*x.choose 5*y.choose 5 := by
  rw [lost_count (by omega)]
  exact Loss.three_loss hx hy

theorem four_loss {x y : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y) :
    lost (step x y 4) = 2304*x.choose 3*y.choose 3 + 153600*x.choose 5*y.choose 5 := by
  rw [lost_count (by omega)]
  exact Loss.four_loss hx hy

theorem five_loss {x y : ℕ} (hx : 5 ≤ x) (hy : 5 ≤ y) :
    lost (step x y 5) =
      6165*x.choose 3*y.choose 3 + 411000*x.choose 5*y.choose 5 +
      10800*(E x 5*y.choose 3 + x.choose 3*E y 5) + 54000*E x 5*E y 5 := by
  rw [lost_count (by omega)]
  exact Loss.five_loss hx hy

theorem four_tied {y : ℕ} (hy : 4 ≤ y) : lost (step 4 y 4) = 9216*y.choose 3 := by
  rw [lost_count (by omega)]
  exact Loss.four_tied hy

theorem nonminimum {x y n : ℕ} (h : 3 ≤ min x y) (hn : min x y < n) :
    lost (step x y n) = if x = 3 ∧ y = 3 ∧ n = 4 then 36 else 0 := by
  rw [lost_count (by omega)]
  exact Loss.nonminimum h hn

theorem counts_33 {y : ℕ} (hy : 3 ≤ y) :
    N 3 y 3 = 27702*y.choose 3 + 92340*E y 3 + 36*E y 4 ∧
    N 3 y 4 = 2916*y.choose 3 + 107928*E y 3 ∧
    R (step 3 y 3) = 729*y.choose 3 + 26973*E y 3 := by
  rw [nonbinary_count (by omega),
    nonbinary_count (by omega),
    nonbinary_survival (u:=(3,y,3)) (by unfold minSide; simp only; omega)]
  exact Loss.counts_33 hy

theorem three_tied {y : ℕ} (hy : 3 ≤ y) :
    lost (step 3 y 3) = 26973*y.choose 3 + 65367*E y 3 + 36*E y 4 ∧
    fresh (step 3 y 3) = 2187*y.choose 3 + 80955*E y 3 := by
  rw [lost_count (by omega),
    fresh_count (by omega) (not_not.mp (mt (changes_iff (by omega)).mp (by omega)))]
  exact Loss.three_tied hy

theorem three_net {y : ℕ} (hy : 3 ≤ y) :
    N 3 y 4 + 24786*y.choose 3 + 36*E y 4 =
      N 3 y 3 + 15588*E y 3 ∧ N 3 y 4 < N 3 y 3 := by
  rw [nonbinary_count (by omega),
    nonbinary_count (by omega)]
  exact Loss.three_net hy

theorem four_gain {y : ℕ} (hy : 4 ≤ y) :
    2304 * 6 * y.choose 3 ≤ fresh (step 4 y 4) := by
  rw [fresh_count (by omega) (not_not.mp (mt (changes_iff (by omega)).mp (by omega)))]
  exact Loss.four_gain hy

theorem five_gain {x y : ℕ} (hx : 5 ≤ x) (hy : 5 ≤ y) :
    208440*x.choose 3*y.choose 3 ≤ fresh (step x y 5) := by
  rw [fresh_count (by omega) (not_not.mp (mt (changes_iff (by omega)).mp (by omega)))]
  exact Loss.five_gain hx hy

theorem five_gain_tied {y : ℕ} (hy : 5 ≤ y) :
    208440*10*y.choose 3 + 5*411000*y.choose 5 ≤ fresh (step 5 y 5) := by
  rw [fresh_count (by omega) (not_not.mp (mt (changes_iff (by omega)).mp (by omega)))]
  exact Loss.five_gain_tied hy

theorem five_gain_large {x y : ℕ} (hx : 6 ≤ x) (hy : 7 ≤ y) :
    208440*x.choose 3*y.choose 3 + 362880000*x.choose 6*y.choose 7 ≤ fresh (step x y 5) := by
  rw [fresh_count (by omega) (not_not.mp (mt (changes_iff (by omega)).mp (by omega)))]
  exact Loss.five_gain_large hx hy

theorem four_more {y : ℕ} (hy : 4 ≤ y) : lost (step 4 y 4) < fresh (step 4 y 4) := by
  rw [lost_count (by omega),
    fresh_count (by omega) (not_not.mp (mt (changes_iff (by omega)).mp (by omega)))]
  exact Loss.four_more hy

theorem five_first {x y : ℕ} (hx : 5 ≤ x) (hy : 5 ≤ y) :
    lost (step x y 5) < 208440*x.choose 3*y.choose 3 + 411000*x.choose 5*y.choose 5 := by
  rw [lost_count (by omega)]
  exact Loss.five_first hx hy

theorem five_more {x y : ℕ} (hx : 5 ≤ x) (hxy : x ≤ y) : lost (step x y 5) < fresh (step x y 5) := by
  rw [lost_count (by omega),
    fresh_count (by omega) (not_not.mp (mt (changes_iff (by omega)).mp (by omega)))]
  exact Loss.five_more hx hxy

theorem positive_iff {x y n : ℕ} (hx : 3 ≤ x) (hxy : x ≤ y) (hn : 3 ≤ n) :
    0 < lost (step x y n) ↔ n = 3 ∨ (n = 4 ∧ (4 ≤ x ∨ x = 3 ∧ y = 3)) ∨
      (n = 5 ∧ 5 ≤ x) := by
  rw [lost_count (by omega)]
  exact Loss.positive_iff hx hxy hn

theorem change_three {x y : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y) :
    N x y 3 = 729*x.choose 3*y.choose 3 + 48600*x.choose 5*y.choose 5 ∧
    2304*x.choose 3*y.choose 3 + 153600*x.choose 5*y.choose 5 ≤ N x y 4 := by
  rw [nonbinary_count (by omega),
    nonbinary_count (by omega)]
  exact Loss.change_three hx hy

theorem change_four {x y : ℕ} (hx : 5 ≤ x) (hy : 5 ≤ y) :
    N x y 4 = 2304*x.choose 3*y.choose 3 + 153600*x.choose 5*y.choose 5 ∧
    208440*x.choose 3*y.choose 3 + 411000*x.choose 5*y.choose 5 ≤ N x y 5 := by
  rw [nonbinary_count (by omega),
    nonbinary_count (by omega)]
  exact Loss.change_four hx hy

theorem change_six {x y : ℕ} (hx : 7 ≤ x) (hy : 7 ≤ y) :
    30989952000*x.choose 7*y.choose 7 ≤ N x y 6 ∧
    N x y 7 = 25401600*x.choose 7*y.choose 7 := by
  rw [nonbinary_count (by omega),
    nonbinary_count (by omega)]
  exact Loss.change_six hx hy

theorem large_side (h : 3 ≤ min x y) (hn : 6 ≤ n) : lost (step x y n) = 0 := by
  rw [lost_count (by omega)]
  exact Loss.large_side hn x y

end
end Hamming.Assembly
