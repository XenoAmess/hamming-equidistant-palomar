module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t21 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 0, 2), (2, 1, 1)]
theorem rows21 : t21.Nodup ∧ t21.length = 7 ∧
    (∀ r ∈ t21, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag21_1 : EqualList 4 3 3 t21 := certified (by decide +kernel)
theorem flag21_0 : EqualList 3 3 3 t21 := restrict flag21_1 (by decide) (by decide) (by decide)
theorem flag21_2 : ¬ EqualList 3 4 3 t21 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag21_3 : ¬ EqualList 4 4 3 t21 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag21_4 : ¬ EqualList 3 3 4 t21 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag21_5 : ¬ EqualList 4 3 4 t21 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag21_6 : ¬ EqualList 3 4 4 t21 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag21_7 : ¬ EqualList 4 4 4 t21 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)

def t22 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 0, 2), (2, 1, 2)]
theorem rows22 : t22.Nodup ∧ t22.length = 7 ∧
    (∀ r ∈ t22, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag22_1 : EqualList 4 3 3 t22 := certified (by decide +kernel)
theorem flag22_0 : EqualList 3 3 3 t22 := restrict flag22_1 (by decide) (by decide) (by decide)
theorem flag22_2 : ¬ EqualList 3 4 3 t22 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag22_3 : ¬ EqualList 4 4 3 t22 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag22_4 : ¬ EqualList 3 3 4 t22 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag22_5 : ¬ EqualList 4 3 4 t22 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag22_6 : ¬ EqualList 3 4 4 t22 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag22_7 : ¬ EqualList 4 4 4 t22 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)

def t23 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 1, 0), (2, 1, 0)]
theorem rows23 : t23.Nodup ∧ t23.length = 7 ∧
    (∀ r ∈ t23, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag23_1 : EqualList 4 3 3 t23 := certified (by decide +kernel)
theorem flag23_2 : EqualList 3 4 3 t23 := certified (by decide +kernel)
theorem flag23_0 : EqualList 3 3 3 t23 := restrict flag23_1 (by decide) (by decide) (by decide)
theorem flag23_3 : ¬ EqualList 4 4 3 t23 := rejected (x := (3, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag23_4 : ¬ EqualList 3 3 4 t23 := rejected (x := (1, 1, 3)) (y := (1, 0, 1)) (by decide +kernel)
theorem flag23_5 : ¬ EqualList 4 3 4 t23 := rejected (x := (1, 1, 3)) (y := (1, 0, 1)) (by decide +kernel)
theorem flag23_6 : ¬ EqualList 3 4 4 t23 := rejected (x := (1, 1, 3)) (y := (1, 0, 1)) (by decide +kernel)
theorem flag23_7 : ¬ EqualList 4 4 4 t23 := rejected (x := (1, 1, 3)) (y := (1, 0, 1)) (by decide +kernel)

def t24 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 1, 0), (2, 1, 1)]
theorem rows24 : t24.Nodup ∧ t24.length = 7 ∧
    (∀ r ∈ t24, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag24_1 : EqualList 4 3 3 t24 := certified (by decide +kernel)
theorem flag24_2 : EqualList 3 4 3 t24 := certified (by decide +kernel)
theorem flag24_0 : EqualList 3 3 3 t24 := restrict flag24_1 (by decide) (by decide) (by decide)
theorem flag24_3 : ¬ EqualList 4 4 3 t24 := rejected (x := (3, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag24_4 : ¬ EqualList 3 3 4 t24 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag24_5 : ¬ EqualList 4 3 4 t24 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag24_6 : ¬ EqualList 3 4 4 t24 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag24_7 : ¬ EqualList 4 4 4 t24 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)

def t25 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 1, 0), (2, 1, 2)]
theorem rows25 : t25.Nodup ∧ t25.length = 7 ∧
    (∀ r ∈ t25, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag25_1 : EqualList 4 3 3 t25 := certified (by decide +kernel)
theorem flag25_2 : EqualList 3 4 3 t25 := certified (by decide +kernel)
theorem flag25_0 : EqualList 3 3 3 t25 := restrict flag25_1 (by decide) (by decide) (by decide)
theorem flag25_3 : ¬ EqualList 4 4 3 t25 := rejected (x := (3, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag25_4 : ¬ EqualList 3 3 4 t25 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag25_5 : ¬ EqualList 4 3 4 t25 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag25_6 : ¬ EqualList 3 4 4 t25 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag25_7 : ¬ EqualList 4 4 4 t25 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)

def t26 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 1, 0), (2, 2, 0)]
theorem rows26 : t26.Nodup ∧ t26.length = 7 ∧
    (∀ r ∈ t26, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag26_1 : EqualList 4 3 3 t26 := certified (by decide +kernel)
theorem flag26_0 : EqualList 3 3 3 t26 := restrict flag26_1 (by decide) (by decide) (by decide)
theorem flag26_2 : ¬ EqualList 3 4 3 t26 := rejected (x := (1, 3, 0)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag26_3 : ¬ EqualList 4 4 3 t26 := rejected (x := (1, 3, 0)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag26_4 : ¬ EqualList 3 3 4 t26 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag26_5 : ¬ EqualList 4 3 4 t26 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag26_6 : ¬ EqualList 3 4 4 t26 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag26_7 : ¬ EqualList 4 4 4 t26 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)

def t27 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 1, 0), (2, 2, 1)]
theorem rows27 : t27.Nodup ∧ t27.length = 7 ∧
    (∀ r ∈ t27, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag27_1 : EqualList 4 3 3 t27 := certified (by decide +kernel)
theorem flag27_0 : EqualList 3 3 3 t27 := restrict flag27_1 (by decide) (by decide) (by decide)
theorem flag27_2 : ¬ EqualList 3 4 3 t27 := rejected (x := (1, 3, 0)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag27_3 : ¬ EqualList 4 4 3 t27 := rejected (x := (1, 3, 0)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag27_4 : ¬ EqualList 3 3 4 t27 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag27_5 : ¬ EqualList 4 3 4 t27 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag27_6 : ¬ EqualList 3 4 4 t27 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag27_7 : ¬ EqualList 4 4 4 t27 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)

def t28 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 1, 0), (2, 2, 2)]
theorem rows28 : t28.Nodup ∧ t28.length = 7 ∧
    (∀ r ∈ t28, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag28_1 : EqualList 4 3 3 t28 := certified (by decide +kernel)
theorem flag28_0 : EqualList 3 3 3 t28 := restrict flag28_1 (by decide) (by decide) (by decide)
theorem flag28_2 : ¬ EqualList 3 4 3 t28 := rejected (x := (1, 3, 0)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag28_3 : ¬ EqualList 4 4 3 t28 := rejected (x := (1, 3, 0)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag28_4 : ¬ EqualList 3 3 4 t28 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag28_5 : ¬ EqualList 4 3 4 t28 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag28_6 : ¬ EqualList 3 4 4 t28 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag28_7 : ¬ EqualList 4 4 4 t28 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)

def t29 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 1, 1), (2, 1, 1)]
theorem rows29 : t29.Nodup ∧ t29.length = 7 ∧
    (∀ r ∈ t29, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag29_1 : EqualList 4 3 3 t29 := certified (by decide +kernel)
theorem flag29_2 : EqualList 3 4 3 t29 := certified (by decide +kernel)
theorem flag29_0 : EqualList 3 3 3 t29 := restrict flag29_1 (by decide) (by decide) (by decide)
theorem flag29_3 : ¬ EqualList 4 4 3 t29 := rejected (x := (3, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag29_4 : ¬ EqualList 3 3 4 t29 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag29_5 : ¬ EqualList 4 3 4 t29 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag29_6 : ¬ EqualList 3 4 4 t29 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag29_7 : ¬ EqualList 4 4 4 t29 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)

def t30 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 1, 1), (2, 1, 2)]
theorem rows30 : t30.Nodup ∧ t30.length = 7 ∧
    (∀ r ∈ t30, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag30_1 : EqualList 4 3 3 t30 := certified (by decide +kernel)
theorem flag30_2 : EqualList 3 4 3 t30 := certified (by decide +kernel)
theorem flag30_0 : EqualList 3 3 3 t30 := restrict flag30_1 (by decide) (by decide) (by decide)
theorem flag30_3 : ¬ EqualList 4 4 3 t30 := rejected (x := (3, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag30_4 : ¬ EqualList 3 3 4 t30 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag30_5 : ¬ EqualList 4 3 4 t30 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag30_6 : ¬ EqualList 3 4 4 t30 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag30_7 : ¬ EqualList 4 4 4 t30 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
end Hamming.Flags
