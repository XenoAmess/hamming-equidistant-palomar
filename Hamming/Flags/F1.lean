module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t11 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 0), (1, 1, 1), (2, 2, 2)]
theorem rows11 : t11.Nodup ∧ t11.length = 7 ∧
    (∀ r ∈ t11, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag11_1 : EqualList 4 3 3 t11 := certified (by decide +kernel)
theorem flag11_0 : EqualList 3 3 3 t11 := restrict flag11_1 (by decide) (by decide) (by decide)
theorem flag11_2 : ¬ EqualList 3 4 3 t11 := rejected (x := (1, 3, 1)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag11_3 : ¬ EqualList 4 4 3 t11 := rejected (x := (1, 3, 1)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag11_4 : ¬ EqualList 3 3 4 t11 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag11_5 : ¬ EqualList 4 3 4 t11 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag11_6 : ¬ EqualList 3 4 4 t11 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag11_7 : ¬ EqualList 4 4 4 t11 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)

def t12 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 0, 0), (2, 0, 1)]
theorem rows12 : t12.Nodup ∧ t12.length = 7 ∧
    (∀ r ∈ t12, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag12_3 : EqualList 4 4 3 t12 := certified (by decide +kernel)
theorem flag12_0 : EqualList 3 3 3 t12 := restrict flag12_3 (by decide) (by decide) (by decide)
theorem flag12_1 : EqualList 4 3 3 t12 := restrict flag12_3 (by decide) (by decide) (by decide)
theorem flag12_2 : EqualList 3 4 3 t12 := restrict flag12_3 (by decide) (by decide) (by decide)
theorem flag12_4 : ¬ EqualList 3 3 4 t12 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag12_5 : ¬ EqualList 4 3 4 t12 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag12_6 : ¬ EqualList 3 4 4 t12 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag12_7 : ¬ EqualList 4 4 4 t12 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)

def t13 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 0, 0), (2, 0, 2)]
theorem rows13 : t13.Nodup ∧ t13.length = 7 ∧
    (∀ r ∈ t13, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag13_3 : EqualList 4 4 3 t13 := certified (by decide +kernel)
theorem flag13_0 : EqualList 3 3 3 t13 := restrict flag13_3 (by decide) (by decide) (by decide)
theorem flag13_1 : EqualList 4 3 3 t13 := restrict flag13_3 (by decide) (by decide) (by decide)
theorem flag13_2 : EqualList 3 4 3 t13 := restrict flag13_3 (by decide) (by decide) (by decide)
theorem flag13_4 : ¬ EqualList 3 3 4 t13 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag13_5 : ¬ EqualList 4 3 4 t13 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag13_6 : ¬ EqualList 3 4 4 t13 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag13_7 : ¬ EqualList 4 4 4 t13 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)

def t14 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 0, 0), (2, 1, 0)]
theorem rows14 : t14.Nodup ∧ t14.length = 7 ∧
    (∀ r ∈ t14, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag14_1 : EqualList 4 3 3 t14 := certified (by decide +kernel)
theorem flag14_0 : EqualList 3 3 3 t14 := restrict flag14_1 (by decide) (by decide) (by decide)
theorem flag14_2 : ¬ EqualList 3 4 3 t14 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag14_3 : ¬ EqualList 4 4 3 t14 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag14_4 : ¬ EqualList 3 3 4 t14 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag14_5 : ¬ EqualList 4 3 4 t14 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag14_6 : ¬ EqualList 3 4 4 t14 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag14_7 : ¬ EqualList 4 4 4 t14 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)

def t15 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 0, 0), (2, 1, 1)]
theorem rows15 : t15.Nodup ∧ t15.length = 7 ∧
    (∀ r ∈ t15, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag15_1 : EqualList 4 3 3 t15 := certified (by decide +kernel)
theorem flag15_0 : EqualList 3 3 3 t15 := restrict flag15_1 (by decide) (by decide) (by decide)
theorem flag15_2 : ¬ EqualList 3 4 3 t15 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag15_3 : ¬ EqualList 4 4 3 t15 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag15_4 : ¬ EqualList 3 3 4 t15 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag15_5 : ¬ EqualList 4 3 4 t15 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag15_6 : ¬ EqualList 3 4 4 t15 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag15_7 : ¬ EqualList 4 4 4 t15 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)

def t16 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 0, 0), (2, 1, 2)]
theorem rows16 : t16.Nodup ∧ t16.length = 7 ∧
    (∀ r ∈ t16, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag16_1 : EqualList 4 3 3 t16 := certified (by decide +kernel)
theorem flag16_0 : EqualList 3 3 3 t16 := restrict flag16_1 (by decide) (by decide) (by decide)
theorem flag16_2 : ¬ EqualList 3 4 3 t16 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag16_3 : ¬ EqualList 4 4 3 t16 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag16_4 : ¬ EqualList 3 3 4 t16 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag16_5 : ¬ EqualList 4 3 4 t16 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag16_6 : ¬ EqualList 3 4 4 t16 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag16_7 : ¬ EqualList 4 4 4 t16 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)

def t17 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 0, 1), (2, 1, 0)]
theorem rows17 : t17.Nodup ∧ t17.length = 7 ∧
    (∀ r ∈ t17, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag17_1 : EqualList 4 3 3 t17 := certified (by decide +kernel)
theorem flag17_0 : EqualList 3 3 3 t17 := restrict flag17_1 (by decide) (by decide) (by decide)
theorem flag17_2 : ¬ EqualList 3 4 3 t17 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag17_3 : ¬ EqualList 4 4 3 t17 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag17_4 : ¬ EqualList 3 3 4 t17 := rejected (x := (1, 2, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag17_5 : ¬ EqualList 4 3 4 t17 := rejected (x := (1, 2, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag17_6 : ¬ EqualList 3 4 4 t17 := rejected (x := (1, 2, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag17_7 : ¬ EqualList 4 4 4 t17 := rejected (x := (1, 2, 3)) (y := (0, 2, 0)) (by decide +kernel)

def t18 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 0, 1), (2, 1, 1)]
theorem rows18 : t18.Nodup ∧ t18.length = 7 ∧
    (∀ r ∈ t18, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag18_1 : EqualList 4 3 3 t18 := certified (by decide +kernel)
theorem flag18_0 : EqualList 3 3 3 t18 := restrict flag18_1 (by decide) (by decide) (by decide)
theorem flag18_2 : ¬ EqualList 3 4 3 t18 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag18_3 : ¬ EqualList 4 4 3 t18 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag18_4 : ¬ EqualList 3 3 4 t18 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag18_5 : ¬ EqualList 4 3 4 t18 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag18_6 : ¬ EqualList 3 4 4 t18 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag18_7 : ¬ EqualList 4 4 4 t18 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)

def t19 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 0, 1), (2, 1, 2)]
theorem rows19 : t19.Nodup ∧ t19.length = 7 ∧
    (∀ r ∈ t19, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag19_1 : EqualList 4 3 3 t19 := certified (by decide +kernel)
theorem flag19_0 : EqualList 3 3 3 t19 := restrict flag19_1 (by decide) (by decide) (by decide)
theorem flag19_2 : ¬ EqualList 3 4 3 t19 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag19_3 : ¬ EqualList 4 4 3 t19 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag19_4 : ¬ EqualList 3 3 4 t19 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag19_5 : ¬ EqualList 4 3 4 t19 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag19_6 : ¬ EqualList 3 4 4 t19 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag19_7 : ¬ EqualList 4 4 4 t19 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)

def t20 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 0, 2), (2, 1, 0)]
theorem rows20 : t20.Nodup ∧ t20.length = 7 ∧
    (∀ r ∈ t20, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag20_1 : EqualList 4 3 3 t20 := certified (by decide +kernel)
theorem flag20_0 : EqualList 3 3 3 t20 := restrict flag20_1 (by decide) (by decide) (by decide)
theorem flag20_2 : ¬ EqualList 3 4 3 t20 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag20_3 : ¬ EqualList 4 4 3 t20 := rejected (x := (1, 3, 1)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag20_4 : ¬ EqualList 3 3 4 t20 := rejected (x := (1, 1, 3)) (y := (1, 0, 1)) (by decide +kernel)
theorem flag20_5 : ¬ EqualList 4 3 4 t20 := rejected (x := (1, 1, 3)) (y := (1, 0, 1)) (by decide +kernel)
theorem flag20_6 : ¬ EqualList 3 4 4 t20 := rejected (x := (1, 1, 3)) (y := (1, 0, 1)) (by decide +kernel)
theorem flag20_7 : ¬ EqualList 4 4 4 t20 := rejected (x := (1, 1, 3)) (y := (1, 0, 1)) (by decide +kernel)
end Hamming.Flags
