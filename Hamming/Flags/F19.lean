module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t191 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 0), (1, 2, 2), (2, 0, 3), (2, 3, 0), (3, 4, 4), (4, 5, 5), (5, 6, 6)]
theorem rows191 : t191.Nodup ∧ t191.length = 9 ∧
    (∀ r ∈ t191, r.1 < 6 ∧ r.2.1 < 7 ∧ r.2.2 < 7) := by decide +kernel
theorem flag191_7 : EqualList 7 8 8 t191 := certified (by decide +kernel)
theorem flag191_0 : EqualList 6 7 7 t191 := restrict flag191_7 (by decide) (by decide) (by decide)
theorem flag191_1 : EqualList 7 7 7 t191 := restrict flag191_7 (by decide) (by decide) (by decide)
theorem flag191_2 : EqualList 6 8 7 t191 := restrict flag191_7 (by decide) (by decide) (by decide)
theorem flag191_3 : EqualList 7 8 7 t191 := restrict flag191_7 (by decide) (by decide) (by decide)
theorem flag191_4 : EqualList 6 7 8 t191 := restrict flag191_7 (by decide) (by decide) (by decide)
theorem flag191_5 : EqualList 7 7 8 t191 := restrict flag191_7 (by decide) (by decide) (by decide)
theorem flag191_6 : EqualList 6 8 8 t191 := restrict flag191_7 (by decide) (by decide) (by decide)

def t192 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 0), (1, 2, 2), (2, 0, 3), (2, 3, 4), (3, 4, 5), (4, 5, 6), (5, 6, 7)]
theorem rows192 : t192.Nodup ∧ t192.length = 9 ∧
    (∀ r ∈ t192, r.1 < 6 ∧ r.2.1 < 7 ∧ r.2.2 < 8) := by decide +kernel
theorem flag192_7 : EqualList 7 8 9 t192 := certified (by decide +kernel)
theorem flag192_0 : EqualList 6 7 8 t192 := restrict flag192_7 (by decide) (by decide) (by decide)
theorem flag192_1 : EqualList 7 7 8 t192 := restrict flag192_7 (by decide) (by decide) (by decide)
theorem flag192_2 : EqualList 6 8 8 t192 := restrict flag192_7 (by decide) (by decide) (by decide)
theorem flag192_3 : EqualList 7 8 8 t192 := restrict flag192_7 (by decide) (by decide) (by decide)
theorem flag192_4 : EqualList 6 7 9 t192 := restrict flag192_7 (by decide) (by decide) (by decide)
theorem flag192_5 : EqualList 7 7 9 t192 := restrict flag192_7 (by decide) (by decide) (by decide)
theorem flag192_6 : EqualList 6 8 9 t192 := restrict flag192_7 (by decide) (by decide) (by decide)

def t193 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 0), (1, 2, 2), (2, 1, 1), (2, 3, 3), (3, 4, 4), (4, 5, 5), (5, 6, 6)]
theorem rows193 : t193.Nodup ∧ t193.length = 9 ∧
    (∀ r ∈ t193, r.1 < 6 ∧ r.2.1 < 7 ∧ r.2.2 < 7) := by decide +kernel
theorem flag193_7 : EqualList 7 8 8 t193 := certified (by decide +kernel)
theorem flag193_0 : EqualList 6 7 7 t193 := restrict flag193_7 (by decide) (by decide) (by decide)
theorem flag193_1 : EqualList 7 7 7 t193 := restrict flag193_7 (by decide) (by decide) (by decide)
theorem flag193_2 : EqualList 6 8 7 t193 := restrict flag193_7 (by decide) (by decide) (by decide)
theorem flag193_3 : EqualList 7 8 7 t193 := restrict flag193_7 (by decide) (by decide) (by decide)
theorem flag193_4 : EqualList 6 7 8 t193 := restrict flag193_7 (by decide) (by decide) (by decide)
theorem flag193_5 : EqualList 7 7 8 t193 := restrict flag193_7 (by decide) (by decide) (by decide)
theorem flag193_6 : EqualList 6 8 8 t193 := restrict flag193_7 (by decide) (by decide) (by decide)

def t194 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 0), (1, 2, 2), (2, 1, 2), (2, 3, 3), (3, 4, 4), (4, 5, 5), (5, 6, 6)]
theorem rows194 : t194.Nodup ∧ t194.length = 9 ∧
    (∀ r ∈ t194, r.1 < 6 ∧ r.2.1 < 7 ∧ r.2.2 < 7) := by decide +kernel
theorem flag194_7 : EqualList 7 8 8 t194 := certified (by decide +kernel)
theorem flag194_0 : EqualList 6 7 7 t194 := restrict flag194_7 (by decide) (by decide) (by decide)
theorem flag194_1 : EqualList 7 7 7 t194 := restrict flag194_7 (by decide) (by decide) (by decide)
theorem flag194_2 : EqualList 6 8 7 t194 := restrict flag194_7 (by decide) (by decide) (by decide)
theorem flag194_3 : EqualList 7 8 7 t194 := restrict flag194_7 (by decide) (by decide) (by decide)
theorem flag194_4 : EqualList 6 7 8 t194 := restrict flag194_7 (by decide) (by decide) (by decide)
theorem flag194_5 : EqualList 7 7 8 t194 := restrict flag194_7 (by decide) (by decide) (by decide)
theorem flag194_6 : EqualList 6 8 8 t194 := restrict flag194_7 (by decide) (by decide) (by decide)

def t195 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 0), (1, 2, 2), (2, 1, 3), (2, 3, 1), (3, 4, 4), (4, 5, 5), (5, 6, 6)]
theorem rows195 : t195.Nodup ∧ t195.length = 9 ∧
    (∀ r ∈ t195, r.1 < 6 ∧ r.2.1 < 7 ∧ r.2.2 < 7) := by decide +kernel
theorem flag195_7 : EqualList 7 8 8 t195 := certified (by decide +kernel)
theorem flag195_0 : EqualList 6 7 7 t195 := restrict flag195_7 (by decide) (by decide) (by decide)
theorem flag195_1 : EqualList 7 7 7 t195 := restrict flag195_7 (by decide) (by decide) (by decide)
theorem flag195_2 : EqualList 6 8 7 t195 := restrict flag195_7 (by decide) (by decide) (by decide)
theorem flag195_3 : EqualList 7 8 7 t195 := restrict flag195_7 (by decide) (by decide) (by decide)
theorem flag195_4 : EqualList 6 7 8 t195 := restrict flag195_7 (by decide) (by decide) (by decide)
theorem flag195_5 : EqualList 7 7 8 t195 := restrict flag195_7 (by decide) (by decide) (by decide)
theorem flag195_6 : EqualList 6 8 8 t195 := restrict flag195_7 (by decide) (by decide) (by decide)

def t196 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 0), (1, 2, 2), (2, 1, 3), (2, 3, 4), (3, 4, 5), (4, 5, 6), (5, 6, 7)]
theorem rows196 : t196.Nodup ∧ t196.length = 9 ∧
    (∀ r ∈ t196, r.1 < 6 ∧ r.2.1 < 7 ∧ r.2.2 < 8) := by decide +kernel
theorem flag196_7 : EqualList 7 8 9 t196 := certified (by decide +kernel)
theorem flag196_0 : EqualList 6 7 8 t196 := restrict flag196_7 (by decide) (by decide) (by decide)
theorem flag196_1 : EqualList 7 7 8 t196 := restrict flag196_7 (by decide) (by decide) (by decide)
theorem flag196_2 : EqualList 6 8 8 t196 := restrict flag196_7 (by decide) (by decide) (by decide)
theorem flag196_3 : EqualList 7 8 8 t196 := restrict flag196_7 (by decide) (by decide) (by decide)
theorem flag196_4 : EqualList 6 7 9 t196 := restrict flag196_7 (by decide) (by decide) (by decide)
theorem flag196_5 : EqualList 7 7 9 t196 := restrict flag196_7 (by decide) (by decide) (by decide)
theorem flag196_6 : EqualList 6 8 9 t196 := restrict flag196_7 (by decide) (by decide) (by decide)

def t197 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 0), (1, 2, 2), (2, 3, 3), (2, 4, 4), (3, 5, 5), (4, 6, 6), (5, 7, 7)]
theorem rows197 : t197.Nodup ∧ t197.length = 9 ∧
    (∀ r ∈ t197, r.1 < 6 ∧ r.2.1 < 8 ∧ r.2.2 < 8) := by decide +kernel
theorem flag197_7 : EqualList 7 9 9 t197 := certified (by decide +kernel)
theorem flag197_0 : EqualList 6 8 8 t197 := restrict flag197_7 (by decide) (by decide) (by decide)
theorem flag197_1 : EqualList 7 8 8 t197 := restrict flag197_7 (by decide) (by decide) (by decide)
theorem flag197_2 : EqualList 6 9 8 t197 := restrict flag197_7 (by decide) (by decide) (by decide)
theorem flag197_3 : EqualList 7 9 8 t197 := restrict flag197_7 (by decide) (by decide) (by decide)
theorem flag197_4 : EqualList 6 8 9 t197 := restrict flag197_7 (by decide) (by decide) (by decide)
theorem flag197_5 : EqualList 7 8 9 t197 := restrict flag197_7 (by decide) (by decide) (by decide)
theorem flag197_6 : EqualList 6 9 9 t197 := restrict flag197_7 (by decide) (by decide) (by decide)

def t198 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0), (2, 2, 2), (2, 3, 3), (3, 2, 3), (3, 3, 2), (4, 4, 4)]
theorem rows198 : t198.Nodup ∧ t198.length = 9 ∧
    (∀ r ∈ t198, r.1 < 5 ∧ r.2.1 < 5 ∧ r.2.2 < 5) := by decide +kernel
theorem flag198_0 : EqualList 5 5 5 t198 := certified (by decide +kernel)
theorem flag198_1 : ¬ EqualList 6 5 5 t198 := rejected (x := (5, 0, 2)) (y := (4, 1, 3)) (by decide +kernel)
theorem flag198_2 : ¬ EqualList 5 6 5 t198 := rejected (x := (1, 4, 2)) (y := (0, 5, 3)) (by decide +kernel)
theorem flag198_3 : ¬ EqualList 6 6 5 t198 := rejected (x := (1, 4, 2)) (y := (0, 5, 3)) (by decide +kernel)
theorem flag198_4 : ¬ EqualList 5 5 6 t198 := rejected (x := (1, 2, 4)) (y := (0, 3, 5)) (by decide +kernel)
theorem flag198_5 : ¬ EqualList 6 5 6 t198 := rejected (x := (1, 2, 4)) (y := (0, 3, 5)) (by decide +kernel)
theorem flag198_6 : ¬ EqualList 5 6 6 t198 := rejected (x := (1, 2, 4)) (y := (0, 3, 5)) (by decide +kernel)
theorem flag198_7 : ¬ EqualList 6 6 6 t198 := rejected (x := (1, 2, 4)) (y := (0, 3, 5)) (by decide +kernel)

def t199 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 2, 2), (2, 0, 2), (2, 3, 3), (3, 4, 4), (4, 5, 5), (5, 6, 6)]
theorem rows199 : t199.Nodup ∧ t199.length = 9 ∧
    (∀ r ∈ t199, r.1 < 6 ∧ r.2.1 < 7 ∧ r.2.2 < 7) := by decide +kernel
theorem flag199_7 : EqualList 7 8 8 t199 := certified (by decide +kernel)
theorem flag199_0 : EqualList 6 7 7 t199 := restrict flag199_7 (by decide) (by decide) (by decide)
theorem flag199_1 : EqualList 7 7 7 t199 := restrict flag199_7 (by decide) (by decide) (by decide)
theorem flag199_2 : EqualList 6 8 7 t199 := restrict flag199_7 (by decide) (by decide) (by decide)
theorem flag199_3 : EqualList 7 8 7 t199 := restrict flag199_7 (by decide) (by decide) (by decide)
theorem flag199_4 : EqualList 6 7 8 t199 := restrict flag199_7 (by decide) (by decide) (by decide)
theorem flag199_5 : EqualList 7 7 8 t199 := restrict flag199_7 (by decide) (by decide) (by decide)
theorem flag199_6 : EqualList 6 8 8 t199 := restrict flag199_7 (by decide) (by decide) (by decide)

def t200 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 2, 2), (2, 0, 3), (2, 3, 4), (3, 4, 5), (4, 5, 6), (5, 6, 7)]
theorem rows200 : t200.Nodup ∧ t200.length = 9 ∧
    (∀ r ∈ t200, r.1 < 6 ∧ r.2.1 < 7 ∧ r.2.2 < 8) := by decide +kernel
theorem flag200_7 : EqualList 7 8 9 t200 := certified (by decide +kernel)
theorem flag200_0 : EqualList 6 7 8 t200 := restrict flag200_7 (by decide) (by decide) (by decide)
theorem flag200_1 : EqualList 7 7 8 t200 := restrict flag200_7 (by decide) (by decide) (by decide)
theorem flag200_2 : EqualList 6 8 8 t200 := restrict flag200_7 (by decide) (by decide) (by decide)
theorem flag200_3 : EqualList 7 8 8 t200 := restrict flag200_7 (by decide) (by decide) (by decide)
theorem flag200_4 : EqualList 6 7 9 t200 := restrict flag200_7 (by decide) (by decide) (by decide)
theorem flag200_5 : EqualList 7 7 9 t200 := restrict flag200_7 (by decide) (by decide) (by decide)
theorem flag200_6 : EqualList 6 8 9 t200 := restrict flag200_7 (by decide) (by decide) (by decide)
end Hamming.Flags
