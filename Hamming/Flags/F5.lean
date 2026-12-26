module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t51 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 1, 1), (1, 2, 1), (2, 1, 0)]
theorem rows51 : t51.Nodup ∧ t51.length = 7 ∧
    (∀ r ∈ t51, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag51_2 : EqualList 3 4 3 t51 := certified (by decide +kernel)
theorem flag51_0 : EqualList 3 3 3 t51 := restrict flag51_2 (by decide) (by decide) (by decide)
theorem flag51_1 : ¬ EqualList 4 3 3 t51 := rejected (x := (3, 0, 0)) (y := (1, 1, 0)) (by decide +kernel)
theorem flag51_3 : ¬ EqualList 4 4 3 t51 := rejected (x := (3, 0, 0)) (y := (1, 1, 0)) (by decide +kernel)
theorem flag51_4 : ¬ EqualList 3 3 4 t51 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag51_5 : ¬ EqualList 4 3 4 t51 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag51_6 : ¬ EqualList 3 4 4 t51 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag51_7 : ¬ EqualList 4 4 4 t51 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)

def t52 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 1, 1), (1, 2, 1), (2, 1, 1)]
theorem rows52 : t52.Nodup ∧ t52.length = 7 ∧
    (∀ r ∈ t52, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag52_2 : EqualList 3 4 3 t52 := certified (by decide +kernel)
theorem flag52_0 : EqualList 3 3 3 t52 := restrict flag52_2 (by decide) (by decide) (by decide)
theorem flag52_1 : ¬ EqualList 4 3 3 t52 := rejected (x := (3, 0, 0)) (y := (1, 1, 0)) (by decide +kernel)
theorem flag52_3 : ¬ EqualList 4 4 3 t52 := rejected (x := (3, 0, 0)) (y := (1, 1, 0)) (by decide +kernel)
theorem flag52_4 : ¬ EqualList 3 3 4 t52 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag52_5 : ¬ EqualList 4 3 4 t52 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag52_6 : ¬ EqualList 3 4 4 t52 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag52_7 : ¬ EqualList 4 4 4 t52 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)

def t53 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 1, 1), (1, 2, 1), (2, 1, 2)]
theorem rows53 : t53.Nodup ∧ t53.length = 7 ∧
    (∀ r ∈ t53, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag53_2 : EqualList 3 4 3 t53 := certified (by decide +kernel)
theorem flag53_0 : EqualList 3 3 3 t53 := restrict flag53_2 (by decide) (by decide) (by decide)
theorem flag53_1 : ¬ EqualList 4 3 3 t53 := rejected (x := (3, 0, 0)) (y := (1, 1, 0)) (by decide +kernel)
theorem flag53_3 : ¬ EqualList 4 4 3 t53 := rejected (x := (3, 0, 0)) (y := (1, 1, 0)) (by decide +kernel)
theorem flag53_4 : ¬ EqualList 3 3 4 t53 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag53_5 : ¬ EqualList 4 3 4 t53 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag53_6 : ¬ EqualList 3 4 4 t53 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag53_7 : ¬ EqualList 4 4 4 t53 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)

def t54 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 1, 1), (1, 2, 2), (2, 1, 0)]
theorem rows54 : t54.Nodup ∧ t54.length = 7 ∧
    (∀ r ∈ t54, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag54_2 : EqualList 3 4 3 t54 := certified (by decide +kernel)
theorem flag54_0 : EqualList 3 3 3 t54 := restrict flag54_2 (by decide) (by decide) (by decide)
theorem flag54_1 : ¬ EqualList 4 3 3 t54 := rejected (x := (3, 0, 0)) (y := (1, 1, 0)) (by decide +kernel)
theorem flag54_3 : ¬ EqualList 4 4 3 t54 := rejected (x := (3, 0, 0)) (y := (1, 1, 0)) (by decide +kernel)
theorem flag54_4 : ¬ EqualList 3 3 4 t54 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag54_5 : ¬ EqualList 4 3 4 t54 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag54_6 : ¬ EqualList 3 4 4 t54 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag54_7 : ¬ EqualList 4 4 4 t54 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)

def t55 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 1, 1), (1, 2, 2), (2, 1, 1)]
theorem rows55 : t55.Nodup ∧ t55.length = 7 ∧
    (∀ r ∈ t55, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag55_2 : EqualList 3 4 3 t55 := certified (by decide +kernel)
theorem flag55_0 : EqualList 3 3 3 t55 := restrict flag55_2 (by decide) (by decide) (by decide)
theorem flag55_1 : ¬ EqualList 4 3 3 t55 := rejected (x := (3, 0, 0)) (y := (1, 1, 0)) (by decide +kernel)
theorem flag55_3 : ¬ EqualList 4 4 3 t55 := rejected (x := (3, 0, 0)) (y := (1, 1, 0)) (by decide +kernel)
theorem flag55_4 : ¬ EqualList 3 3 4 t55 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag55_5 : ¬ EqualList 4 3 4 t55 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag55_6 : ¬ EqualList 3 4 4 t55 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag55_7 : ¬ EqualList 4 4 4 t55 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)

def t56 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 1, 1), (1, 2, 2), (2, 1, 2)]
theorem rows56 : t56.Nodup ∧ t56.length = 7 ∧
    (∀ r ∈ t56, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag56_2 : EqualList 3 4 3 t56 := certified (by decide +kernel)
theorem flag56_0 : EqualList 3 3 3 t56 := restrict flag56_2 (by decide) (by decide) (by decide)
theorem flag56_1 : ¬ EqualList 4 3 3 t56 := rejected (x := (3, 0, 0)) (y := (1, 1, 0)) (by decide +kernel)
theorem flag56_3 : ¬ EqualList 4 4 3 t56 := rejected (x := (3, 0, 0)) (y := (1, 1, 0)) (by decide +kernel)
theorem flag56_4 : ¬ EqualList 3 3 4 t56 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag56_5 : ¬ EqualList 4 3 4 t56 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag56_6 : ¬ EqualList 3 4 4 t56 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag56_7 : ¬ EqualList 4 4 4 t56 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)

def t57 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (1, 1, 0), (1, 2, 0), (2, 1, 1), (2, 2, 2)]
theorem rows57 : t57.Nodup ∧ t57.length = 7 ∧
    (∀ r ∈ t57, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag57_0 : EqualList 3 3 3 t57 := certified (by decide +kernel)
theorem flag57_1 : ¬ EqualList 4 3 3 t57 := rejected (x := (3, 1, 0)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag57_2 : ¬ EqualList 3 4 3 t57 := rejected (x := (2, 0, 0)) (y := (1, 3, 0)) (by decide +kernel)
theorem flag57_3 : ¬ EqualList 4 4 3 t57 := rejected (x := (2, 0, 0)) (y := (1, 3, 0)) (by decide +kernel)
theorem flag57_4 : ¬ EqualList 3 3 4 t57 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag57_5 : ¬ EqualList 4 3 4 t57 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag57_6 : ¬ EqualList 3 4 4 t57 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag57_7 : ¬ EqualList 4 4 4 t57 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t58 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (1, 1, 0), (1, 2, 1), (2, 1, 1), (2, 2, 2)]
theorem rows58 : t58.Nodup ∧ t58.length = 7 ∧
    (∀ r ∈ t58, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag58_0 : EqualList 3 3 3 t58 := certified (by decide +kernel)
theorem flag58_1 : ¬ EqualList 4 3 3 t58 := rejected (x := (3, 1, 0)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag58_2 : ¬ EqualList 3 4 3 t58 := rejected (x := (2, 0, 0)) (y := (1, 3, 0)) (by decide +kernel)
theorem flag58_3 : ¬ EqualList 4 4 3 t58 := rejected (x := (2, 0, 0)) (y := (1, 3, 0)) (by decide +kernel)
theorem flag58_4 : ¬ EqualList 3 3 4 t58 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag58_5 : ¬ EqualList 4 3 4 t58 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag58_6 : ¬ EqualList 3 4 4 t58 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag58_7 : ¬ EqualList 4 4 4 t58 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t59 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (1, 1, 3), (1, 2, 3), (2, 1, 3), (2, 2, 3)]
theorem rows59 : t59.Nodup ∧ t59.length = 7 ∧
    (∀ r ∈ t59, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 4) := by decide +kernel
theorem flag59_0 : EqualList 3 3 4 t59 := certified (by decide +kernel)
theorem flag59_1 : ¬ EqualList 4 3 4 t59 := rejected (x := (3, 1, 0)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag59_2 : ¬ EqualList 3 4 4 t59 := rejected (x := (1, 3, 3)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag59_3 : ¬ EqualList 4 4 4 t59 := rejected (x := (1, 3, 3)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag59_4 : ¬ EqualList 3 3 5 t59 := rejected (x := (0, 1, 3)) (y := (0, 0, 4)) (by decide +kernel)
theorem flag59_5 : ¬ EqualList 4 3 5 t59 := rejected (x := (0, 1, 3)) (y := (0, 0, 4)) (by decide +kernel)
theorem flag59_6 : ¬ EqualList 3 4 5 t59 := rejected (x := (0, 1, 3)) (y := (0, 0, 4)) (by decide +kernel)
theorem flag59_7 : ¬ EqualList 4 4 5 t59 := rejected (x := (0, 1, 3)) (y := (0, 0, 4)) (by decide +kernel)

def t60 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 2), (1, 0, 0), (2, 0, 0)]
theorem rows60 : t60.Nodup ∧ t60.length = 7 ∧
    (∀ r ∈ t60, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag60_1 : EqualList 4 3 3 t60 := certified (by decide +kernel)
theorem flag60_0 : EqualList 3 3 3 t60 := restrict flag60_1 (by decide) (by decide) (by decide)
theorem flag60_2 : ¬ EqualList 3 4 3 t60 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag60_3 : ¬ EqualList 4 4 3 t60 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag60_4 : ¬ EqualList 3 3 4 t60 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag60_5 : ¬ EqualList 4 3 4 t60 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag60_6 : ¬ EqualList 3 4 4 t60 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag60_7 : ¬ EqualList 4 4 4 t60 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
end Hamming.Flags
