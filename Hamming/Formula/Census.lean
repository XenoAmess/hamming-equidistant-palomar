module
public import Hamming.Formula

@[expose] public section
namespace Hamming.Formula

open Changes (Profile fixed)

/-- The smallest permitted box with k rows and prescribed supports s. -/
def leastBox (k : ℕ) (s : Row) : Row :=
  (max (k-4) s.1, max (k-4) s.2.1, max (k-4) s.2.2)

/-- Enlarge each unexhausted column to leave at least one spare letter. -/
def ambient (p : Profile) (e : ℕ) : Row :=
  let s := p.2.1
  leastBox p.1 (s.1 + (!e.testBit 0).toNat, s.2.1 + (!e.testBit 1).toNat,
    s.2.2 + (!e.testBit 2).toNat)

def fullMask (p : Profile) : ℕ :=
  let m := p.1 - 4
  let s := p.2.1
  Realize.mask (decide (m ≤ s.1)) (decide (m ≤ s.2.1)) (decide (m ≤ s.2.2))

def valueAt (p : Profile) (e : ℕ) : ℕ :=
  ((p.2.2.filter fun q => q.1 == e).map Prod.snd).sum

def census (k : ℕ) : ℕ × ℕ × ℕ :=
  let P := fixed.filter fun p => p.1 == k
  (P.length, (P.map fun p => p.2.2.length).sum,
    (P.map fun p => valueAt p (fullMask p)).sum)

/-- One profile per sorted support, with nonzero count in its smallest box. -/
theorem census_totals :
    (fixed.map fun p => (p.1,p.2.1)).Nodup ∧
    (∀ p ∈ fixed, p.2.1.1 ≤ p.2.1.2.1 ∧ p.2.1.2.1 ≤ p.2.1.2.2 ∧
      (fullMask p, valueAt p (fullMask p)) ∈ p.2.2 ∧ 0 < valueAt p (fullMask p)) ∧
    census 7 = (3,24,168678) ∧ census 8 = (2,10,155904) ∧
    census 9 = (17,103,1678470096969) ∧
    ((fixed.flatMap fun p => p.2.2).filter fun q => q.2 == 0).length = 19 := by
  decide +kernel

theorem example333 :
    (7,(3,3,3),[(0,0),(1,729),(2,729),(3,27702),(4,729),(5,27702),(6,27702),(7,120042)])
      ∈ fixed := by decide +kernel

theorem profile_data :
    ∀ p ∈ fixed,
      let w := leastBox p.1 p.2.1
      3 ≤ minSide w ∧ minSide w ≤ 6 ∧ value (minSide w) (minSide w) (minSide w) = p.1 ∧
      p.2.1 ∈ Changes.termSupports p.1 ∧
      ∀ q ∈ p.2.2,
        let f := spare (ambient p q.1) p.2.1
        f = (!q.1.testBit 0,!q.1.testBit 1,!q.1.testBit 2) ∧
        totalCoeff (target p.1) p.2.1 f = scale * q.2 := by
  decide +kernel

theorem profile_coeff (p : Profile) (hp : p ∈ fixed) {e n : ℕ} (he : (e,n) ∈ p.2.2) :
    totalCoeff (source p.1) p.2.1 (spare (ambient p e) p.2.1) = scale * n := by
  obtain ⟨lo,hi,hk,hs,hf⟩ := profile_data p hp
  have a := (dimension lo hi).1
  rw [hk] at a
  have h := of_decide_eq_true
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp a).2 _ hs)
  have low : p.1 - 4 ≤ minSide (ambient p e) := by
    unfold ambient leastBox minSide
    exact le_min (le_min (le_max_left ..) (le_max_left ..)) (le_max_left ..)
  refine Eq.trans ?_ (hf _ he).2
  unfold minSide at low
  unfold spare
  apply h <;> simp only [decide_eq_true_eq] <;> omega

end Hamming.Formula
