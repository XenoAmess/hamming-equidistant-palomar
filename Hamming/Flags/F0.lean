module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t1 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 0), (1, 0, 0), (2, 0, 0)]
theorem rows1 : t1.Nodup ∧ t1.length = 7 ∧
    (∀ r ∈ t1, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag1_3 : EqualList 4 4 3 t1 := certified (by decide +kernel)
theorem flag1_5 : EqualList 4 3 4 t1 := certified (by decide +kernel)
theorem flag1_6 : EqualList 3 4 4 t1 := certified (by decide +kernel)
theorem flag1_0 : EqualList 3 3 3 t1 := restrict flag1_3 (by decide) (by decide) (by decide)
theorem flag1_1 : EqualList 4 3 3 t1 := restrict flag1_3 (by decide) (by decide) (by decide)
theorem flag1_2 : EqualList 3 4 3 t1 := restrict flag1_3 (by decide) (by decide) (by decide)
theorem flag1_4 : EqualList 3 3 4 t1 := restrict flag1_5 (by decide) (by decide) (by decide)
theorem flag1_7 : ¬ EqualList 4 4 4 t1 := rejected (x := (3, 0, 0)) (y := (1, 3, 3)) (by decide +kernel)

def t2 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 0), (1, 0, 0), (2, 0, 1)]
theorem rows2 : t2.Nodup ∧ t2.length = 7 ∧
    (∀ r ∈ t2, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag2_3 : EqualList 4 4 3 t2 := certified (by decide +kernel)
theorem flag2_0 : EqualList 3 3 3 t2 := restrict flag2_3 (by decide) (by decide) (by decide)
theorem flag2_1 : EqualList 4 3 3 t2 := restrict flag2_3 (by decide) (by decide) (by decide)
theorem flag2_2 : EqualList 3 4 3 t2 := restrict flag2_3 (by decide) (by decide) (by decide)
theorem flag2_4 : ¬ EqualList 3 3 4 t2 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag2_5 : ¬ EqualList 4 3 4 t2 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag2_6 : ¬ EqualList 3 4 4 t2 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag2_7 : ¬ EqualList 4 4 4 t2 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)

def t3 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 0), (1, 0, 0), (2, 1, 1)]
theorem rows3 : t3.Nodup ∧ t3.length = 7 ∧
    (∀ r ∈ t3, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag3_1 : EqualList 4 3 3 t3 := certified (by decide +kernel)
theorem flag3_0 : EqualList 3 3 3 t3 := restrict flag3_1 (by decide) (by decide) (by decide)
theorem flag3_2 : ¬ EqualList 3 4 3 t3 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag3_3 : ¬ EqualList 4 4 3 t3 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag3_4 : ¬ EqualList 3 3 4 t3 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag3_5 : ¬ EqualList 4 3 4 t3 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag3_6 : ¬ EqualList 3 4 4 t3 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag3_7 : ¬ EqualList 4 4 4 t3 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)

def t4 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 0), (1, 0, 1), (2, 0, 1)]
theorem rows4 : t4.Nodup ∧ t4.length = 7 ∧
    (∀ r ∈ t4, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag4_3 : EqualList 4 4 3 t4 := certified (by decide +kernel)
theorem flag4_4 : EqualList 3 3 4 t4 := certified (by decide +kernel)
theorem flag4_0 : EqualList 3 3 3 t4 := restrict flag4_3 (by decide) (by decide) (by decide)
theorem flag4_1 : EqualList 4 3 3 t4 := restrict flag4_3 (by decide) (by decide) (by decide)
theorem flag4_2 : EqualList 3 4 3 t4 := restrict flag4_3 (by decide) (by decide) (by decide)
theorem flag4_5 : ¬ EqualList 4 3 4 t4 := rejected (x := (3, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag4_6 : ¬ EqualList 3 4 4 t4 := rejected (x := (1, 3, 3)) (y := (1, 0, 0)) (by decide +kernel)
theorem flag4_7 : ¬ EqualList 4 4 4 t4 := rejected (x := (1, 3, 3)) (y := (1, 0, 0)) (by decide +kernel)

def t5 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 0), (1, 0, 1), (2, 0, 2)]
theorem rows5 : t5.Nodup ∧ t5.length = 7 ∧
    (∀ r ∈ t5, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag5_3 : EqualList 4 4 3 t5 := certified (by decide +kernel)
theorem flag5_0 : EqualList 3 3 3 t5 := restrict flag5_3 (by decide) (by decide) (by decide)
theorem flag5_1 : EqualList 4 3 3 t5 := restrict flag5_3 (by decide) (by decide) (by decide)
theorem flag5_2 : EqualList 3 4 3 t5 := restrict flag5_3 (by decide) (by decide) (by decide)
theorem flag5_4 : ¬ EqualList 3 3 4 t5 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag5_5 : ¬ EqualList 4 3 4 t5 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag5_6 : ¬ EqualList 3 4 4 t5 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag5_7 : ¬ EqualList 4 4 4 t5 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)

def t6 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 0), (1, 0, 1), (2, 1, 0)]
theorem rows6 : t6.Nodup ∧ t6.length = 7 ∧
    (∀ r ∈ t6, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag6_1 : EqualList 4 3 3 t6 := certified (by decide +kernel)
theorem flag6_0 : EqualList 3 3 3 t6 := restrict flag6_1 (by decide) (by decide) (by decide)
theorem flag6_2 : ¬ EqualList 3 4 3 t6 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag6_3 : ¬ EqualList 4 4 3 t6 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag6_4 : ¬ EqualList 3 3 4 t6 := rejected (x := (2, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag6_5 : ¬ EqualList 4 3 4 t6 := rejected (x := (2, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag6_6 : ¬ EqualList 3 4 4 t6 := rejected (x := (1, 2, 3)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag6_7 : ¬ EqualList 4 4 4 t6 := rejected (x := (1, 2, 3)) (y := (0, 3, 0)) (by decide +kernel)

def t7 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 0), (1, 0, 1), (2, 1, 1)]
theorem rows7 : t7.Nodup ∧ t7.length = 7 ∧
    (∀ r ∈ t7, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag7_1 : EqualList 4 3 3 t7 := certified (by decide +kernel)
theorem flag7_4 : EqualList 3 3 4 t7 := certified (by decide +kernel)
theorem flag7_0 : EqualList 3 3 3 t7 := restrict flag7_1 (by decide) (by decide) (by decide)
theorem flag7_2 : ¬ EqualList 3 4 3 t7 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag7_3 : ¬ EqualList 4 4 3 t7 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag7_5 : ¬ EqualList 4 3 4 t7 := rejected (x := (3, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag7_6 : ¬ EqualList 3 4 4 t7 := rejected (x := (1, 1, 3)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag7_7 : ¬ EqualList 4 4 4 t7 := rejected (x := (1, 1, 3)) (y := (0, 3, 0)) (by decide +kernel)

def t8 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 0), (1, 0, 1), (2, 1, 2)]
theorem rows8 : t8.Nodup ∧ t8.length = 7 ∧
    (∀ r ∈ t8, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag8_1 : EqualList 4 3 3 t8 := certified (by decide +kernel)
theorem flag8_0 : EqualList 3 3 3 t8 := restrict flag8_1 (by decide) (by decide) (by decide)
theorem flag8_2 : ¬ EqualList 3 4 3 t8 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag8_3 : ¬ EqualList 4 4 3 t8 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag8_4 : ¬ EqualList 3 3 4 t8 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag8_5 : ¬ EqualList 4 3 4 t8 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag8_6 : ¬ EqualList 3 4 4 t8 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag8_7 : ¬ EqualList 4 4 4 t8 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)

def t9 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 0), (1, 1, 1), (2, 1, 1)]
theorem rows9 : t9.Nodup ∧ t9.length = 7 ∧
    (∀ r ∈ t9, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag9_1 : EqualList 4 3 3 t9 := certified (by decide +kernel)
theorem flag9_2 : EqualList 3 4 3 t9 := certified (by decide +kernel)
theorem flag9_4 : EqualList 3 3 4 t9 := certified (by decide +kernel)
theorem flag9_0 : EqualList 3 3 3 t9 := restrict flag9_1 (by decide) (by decide) (by decide)
theorem flag9_3 : ¬ EqualList 4 4 3 t9 := rejected (x := (3, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag9_5 : ¬ EqualList 4 3 4 t9 := rejected (x := (3, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag9_6 : ¬ EqualList 3 4 4 t9 := rejected (x := (1, 1, 3)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag9_7 : ¬ EqualList 4 4 4 t9 := rejected (x := (1, 1, 3)) (y := (0, 3, 0)) (by decide +kernel)

def t10 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 0), (1, 1, 1), (2, 1, 2)]
theorem rows10 : t10.Nodup ∧ t10.length = 7 ∧
    (∀ r ∈ t10, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag10_1 : EqualList 4 3 3 t10 := certified (by decide +kernel)
theorem flag10_2 : EqualList 3 4 3 t10 := certified (by decide +kernel)
theorem flag10_0 : EqualList 3 3 3 t10 := restrict flag10_1 (by decide) (by decide) (by decide)
theorem flag10_3 : ¬ EqualList 4 4 3 t10 := rejected (x := (3, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag10_4 : ¬ EqualList 3 3 4 t10 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag10_5 : ¬ EqualList 4 3 4 t10 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag10_6 : ¬ EqualList 3 4 4 t10 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag10_7 : ¬ EqualList 4 4 4 t10 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
end Hamming.Flags
