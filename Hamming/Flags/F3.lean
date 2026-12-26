module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t31 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 1, 1), (2, 2, 0)]
theorem rows31 : t31.Nodup ∧ t31.length = 7 ∧
    (∀ r ∈ t31, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag31_1 : EqualList 4 3 3 t31 := certified (by decide +kernel)
theorem flag31_0 : EqualList 3 3 3 t31 := restrict flag31_1 (by decide) (by decide) (by decide)
theorem flag31_2 : ¬ EqualList 3 4 3 t31 := rejected (x := (1, 3, 0)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag31_3 : ¬ EqualList 4 4 3 t31 := rejected (x := (1, 3, 0)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag31_4 : ¬ EqualList 3 3 4 t31 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag31_5 : ¬ EqualList 4 3 4 t31 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag31_6 : ¬ EqualList 3 4 4 t31 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag31_7 : ¬ EqualList 4 4 4 t31 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)

def t32 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 1, 1), (2, 2, 2)]
theorem rows32 : t32.Nodup ∧ t32.length = 7 ∧
    (∀ r ∈ t32, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag32_1 : EqualList 4 3 3 t32 := certified (by decide +kernel)
theorem flag32_0 : EqualList 3 3 3 t32 := restrict flag32_1 (by decide) (by decide) (by decide)
theorem flag32_2 : ¬ EqualList 3 4 3 t32 := rejected (x := (1, 3, 0)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag32_3 : ¬ EqualList 4 4 3 t32 := rejected (x := (1, 3, 0)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag32_4 : ¬ EqualList 3 3 4 t32 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag32_5 : ¬ EqualList 4 3 4 t32 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag32_6 : ¬ EqualList 3 4 4 t32 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag32_7 : ¬ EqualList 4 4 4 t32 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)

def t33 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 1, 2), (2, 1, 2)]
theorem rows33 : t33.Nodup ∧ t33.length = 7 ∧
    (∀ r ∈ t33, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag33_1 : EqualList 4 3 3 t33 := certified (by decide +kernel)
theorem flag33_2 : EqualList 3 4 3 t33 := certified (by decide +kernel)
theorem flag33_0 : EqualList 3 3 3 t33 := restrict flag33_1 (by decide) (by decide) (by decide)
theorem flag33_3 : ¬ EqualList 4 4 3 t33 := rejected (x := (3, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag33_4 : ¬ EqualList 3 3 4 t33 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag33_5 : ¬ EqualList 4 3 4 t33 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag33_6 : ¬ EqualList 3 4 4 t33 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag33_7 : ¬ EqualList 4 4 4 t33 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)

def t34 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 1, 2), (2, 2, 2)]
theorem rows34 : t34.Nodup ∧ t34.length = 7 ∧
    (∀ r ∈ t34, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag34_1 : EqualList 4 3 3 t34 := certified (by decide +kernel)
theorem flag34_0 : EqualList 3 3 3 t34 := restrict flag34_1 (by decide) (by decide) (by decide)
theorem flag34_2 : ¬ EqualList 3 4 3 t34 := rejected (x := (1, 3, 0)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag34_3 : ¬ EqualList 4 4 3 t34 := rejected (x := (1, 3, 0)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag34_4 : ¬ EqualList 3 3 4 t34 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag34_5 : ¬ EqualList 4 3 4 t34 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag34_6 : ¬ EqualList 3 4 4 t34 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag34_7 : ¬ EqualList 4 4 4 t34 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)

def t35 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 0, 0), (1, 1, 0), (2, 2, 1)]
theorem rows35 : t35.Nodup ∧ t35.length = 7 ∧
    (∀ r ∈ t35, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag35_0 : EqualList 3 3 3 t35 := certified (by decide +kernel)
theorem flag35_1 : ¬ EqualList 4 3 3 t35 := rejected (x := (3, 0, 0)) (y := (2, 1, 0)) (by decide +kernel)
theorem flag35_2 : ¬ EqualList 3 4 3 t35 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag35_3 : ¬ EqualList 4 4 3 t35 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag35_4 : ¬ EqualList 3 3 4 t35 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag35_5 : ¬ EqualList 4 3 4 t35 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag35_6 : ¬ EqualList 3 4 4 t35 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag35_7 : ¬ EqualList 4 4 4 t35 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)

def t36 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 0, 0), (1, 1, 1), (2, 2, 0)]
theorem rows36 : t36.Nodup ∧ t36.length = 7 ∧
    (∀ r ∈ t36, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag36_0 : EqualList 3 3 3 t36 := certified (by decide +kernel)
theorem flag36_1 : ¬ EqualList 4 3 3 t36 := rejected (x := (3, 0, 0)) (y := (2, 1, 0)) (by decide +kernel)
theorem flag36_2 : ¬ EqualList 3 4 3 t36 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag36_3 : ¬ EqualList 4 4 3 t36 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag36_4 : ¬ EqualList 3 3 4 t36 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag36_5 : ¬ EqualList 4 3 4 t36 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag36_6 : ¬ EqualList 3 4 4 t36 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag36_7 : ¬ EqualList 4 4 4 t36 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)

def t37 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 0, 0), (1, 1, 1), (2, 2, 1)]
theorem rows37 : t37.Nodup ∧ t37.length = 7 ∧
    (∀ r ∈ t37, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag37_4 : EqualList 3 3 4 t37 := certified (by decide +kernel)
theorem flag37_0 : EqualList 3 3 3 t37 := restrict flag37_4 (by decide) (by decide) (by decide)
theorem flag37_1 : ¬ EqualList 4 3 3 t37 := rejected (x := (3, 0, 0)) (y := (2, 1, 0)) (by decide +kernel)
theorem flag37_2 : ¬ EqualList 3 4 3 t37 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag37_3 : ¬ EqualList 4 4 3 t37 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag37_5 : ¬ EqualList 4 3 4 t37 := rejected (x := (3, 0, 0)) (y := (1, 2, 3)) (by decide +kernel)
theorem flag37_6 : ¬ EqualList 3 4 4 t37 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag37_7 : ¬ EqualList 4 4 4 t37 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)

def t38 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 0, 0), (1, 1, 1), (2, 2, 2)]
theorem rows38 : t38.Nodup ∧ t38.length = 7 ∧
    (∀ r ∈ t38, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag38_0 : EqualList 3 3 3 t38 := certified (by decide +kernel)
theorem flag38_1 : ¬ EqualList 4 3 3 t38 := rejected (x := (3, 0, 0)) (y := (2, 1, 0)) (by decide +kernel)
theorem flag38_2 : ¬ EqualList 3 4 3 t38 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag38_3 : ¬ EqualList 4 4 3 t38 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag38_4 : ¬ EqualList 3 3 4 t38 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag38_5 : ¬ EqualList 4 3 4 t38 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag38_6 : ¬ EqualList 3 4 4 t38 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag38_7 : ¬ EqualList 4 4 4 t38 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)

def t39 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 0, 1), (1, 1, 0), (2, 2, 0)]
theorem rows39 : t39.Nodup ∧ t39.length = 7 ∧
    (∀ r ∈ t39, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag39_0 : EqualList 3 3 3 t39 := certified (by decide +kernel)
theorem flag39_1 : ¬ EqualList 4 3 3 t39 := rejected (x := (3, 0, 0)) (y := (2, 1, 0)) (by decide +kernel)
theorem flag39_2 : ¬ EqualList 3 4 3 t39 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag39_3 : ¬ EqualList 4 4 3 t39 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag39_4 : ¬ EqualList 3 3 4 t39 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag39_5 : ¬ EqualList 4 3 4 t39 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag39_6 : ¬ EqualList 3 4 4 t39 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag39_7 : ¬ EqualList 4 4 4 t39 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)

def t40 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 0, 1), (1, 1, 0), (2, 2, 1)]
theorem rows40 : t40.Nodup ∧ t40.length = 7 ∧
    (∀ r ∈ t40, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag40_0 : EqualList 3 3 3 t40 := certified (by decide +kernel)
theorem flag40_1 : ¬ EqualList 4 3 3 t40 := rejected (x := (3, 0, 0)) (y := (2, 1, 0)) (by decide +kernel)
theorem flag40_2 : ¬ EqualList 3 4 3 t40 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag40_3 : ¬ EqualList 4 4 3 t40 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag40_4 : ¬ EqualList 3 3 4 t40 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag40_5 : ¬ EqualList 4 3 4 t40 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag40_6 : ¬ EqualList 3 4 4 t40 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag40_7 : ¬ EqualList 4 4 4 t40 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
end Hamming.Flags
