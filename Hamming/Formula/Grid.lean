module
public import Hamming.AssemblyLoss

@[expose] public section
namespace Hamming.Formula

open Assembly

/-- The five starting orders use one difference index at 3,4,5,6 and ten at 7. -/
theorem difference_grid :
    (Changes.sides.map fun x => (Changes.orders x).length).sum ^ 3 = (4+10)^3 ∧
    (4+10)^3 = 2744 ∧ Changes.sides.all Changes.slice = true := by
  refine ⟨by decide, by decide, ?_⟩
  simp [Changes.sides, Changes.slice3, Changes.slice4, Changes.slice5,
    Changes.slice6, Changes.slice7]

def testBoxes : List Row :=
  let sizes := List.range' 3 8
  sizes.flatMap fun a => sizes.flatMap fun b =>
    (sizes.filter fun c => a ≤ b && b ≤ c).map fun c => (a,b,c)

/-- Keep repeated orders as different choices of the enlarged axis. -/
def steps : List Row :=
  (testBoxes.flatMap fun (a,b,c) => [(b,c,a),(a,c,b),(a,b,c)]).filter fun r => r.2.2 < 10

def down (r : Row) : Bool := Changes.falls r.1 r.2.1 r.2.2

def sameDim (r : Row) : Bool := size r == size (r.1,r.2.1,r.2.2+1)

def loses (r : Row) : Bool :=
  let (x,y,n) := r
  decide (n = 3 ∨ (n = 4 ∧ (4 ≤ x ∨ x = 3 ∧ y = 3)) ∨ (n = 5 ∧ 5 ≤ x))

theorem test_sizes :
    testBoxes.length = 120 ∧ steps.length = 315 ∧
    (steps.filter down).length = 27 ∧ (steps.filter fun r => !down r).length = 288 ∧
    (steps.filter sameDim).length = 256 ∧ (steps.filter fun r => !sameDim r).length = 59 ∧
    ((steps.filter sameDim).filter loses).length = 61 := by decide +kernel

theorem test_meaning {x y n : ℕ} (h : (x,y,n) ∈ steps) :
    (down (x,y,n) = true ↔ N x y (n+1) < N x y n) ∧
    (down (x,y,n) = false ↔ N x y n < N x y (n+1)) ∧
    (loses (x,y,n) = true ↔ 0 < lost (step x y n)) := by
  have ranges : ∀ r ∈ steps, 3 ≤ r.1 ∧ r.1 ≤ r.2.1 ∧ 3 ≤ r.2.2 := by decide +kernel
  obtain ⟨hx,hy,hn⟩ := ranges _ h
  change 3 ≤ x at hx
  change x ≤ y at hy
  change 3 ≤ n at hn
  obtain ⟨fall,_,rise⟩ := sign_iff (by omega : 2 ≤ x) hy (by omega : 2 ≤ n)
  simp [down, Changes.falls, fall, rise, Changes.decline, min_eq_left hy,
    loses, positive_iff hx hy hn, show n ≠ 2 by omega, show x ≠ 2 by omega]

end Hamming.Formula
