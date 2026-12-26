module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t151 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 1, 0), (0, 2, 0), (1, 0, 1), (2, 0, 1)]
theorem rows151 : t151.Nodup ∧ t151.length = 9 ∧
    (∀ r ∈ t151, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 5) := by decide +kernel
theorem flag151_3 : EqualList 4 4 5 t151 := certified (by decide +kernel)
theorem flag151_4 : EqualList 3 3 6 t151 := certified (by decide +kernel)
theorem flag151_0 : EqualList 3 3 5 t151 := restrict flag151_3 (by decide) (by decide) (by decide)
theorem flag151_1 : EqualList 4 3 5 t151 := restrict flag151_3 (by decide) (by decide) (by decide)
theorem flag151_2 : EqualList 3 4 5 t151 := restrict flag151_3 (by decide) (by decide) (by decide)
theorem flag151_5 : ¬ EqualList 4 3 6 t151 := rejected (x := (3, 1, 5)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag151_6 : ¬ EqualList 3 4 6 t151 := rejected (x := (1, 3, 5)) (y := (1, 0, 0)) (by decide +kernel)
theorem flag151_7 : ¬ EqualList 4 4 6 t151 := rejected (x := (1, 3, 5)) (y := (1, 0, 0)) (by decide +kernel)

def t152 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 1, 0), (0, 2, 0), (1, 0, 1), (2, 0, 2)]
theorem rows152 : t152.Nodup ∧ t152.length = 9 ∧
    (∀ r ∈ t152, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 5) := by decide +kernel
theorem flag152_3 : EqualList 4 4 5 t152 := certified (by decide +kernel)
theorem flag152_0 : EqualList 3 3 5 t152 := restrict flag152_3 (by decide) (by decide) (by decide)
theorem flag152_1 : EqualList 4 3 5 t152 := restrict flag152_3 (by decide) (by decide) (by decide)
theorem flag152_2 : EqualList 3 4 5 t152 := restrict flag152_3 (by decide) (by decide) (by decide)
theorem flag152_4 : ¬ EqualList 3 3 6 t152 := rejected (x := (1, 1, 5)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag152_5 : ¬ EqualList 4 3 6 t152 := rejected (x := (1, 1, 5)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag152_6 : ¬ EqualList 3 4 6 t152 := rejected (x := (1, 1, 5)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag152_7 : ¬ EqualList 4 4 6 t152 := rejected (x := (1, 1, 5)) (y := (0, 1, 2)) (by decide +kernel)

def t153 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 1, 0), (0, 2, 1), (1, 0, 0), (2, 0, 1)]
theorem rows153 : t153.Nodup ∧ t153.length = 9 ∧
    (∀ r ∈ t153, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 5) := by decide +kernel
theorem flag153_3 : EqualList 4 4 5 t153 := certified (by decide +kernel)
theorem flag153_0 : EqualList 3 3 5 t153 := restrict flag153_3 (by decide) (by decide) (by decide)
theorem flag153_1 : EqualList 4 3 5 t153 := restrict flag153_3 (by decide) (by decide) (by decide)
theorem flag153_2 : EqualList 3 4 5 t153 := restrict flag153_3 (by decide) (by decide) (by decide)
theorem flag153_4 : ¬ EqualList 3 3 6 t153 := rejected (x := (1, 1, 0)) (y := (0, 0, 5)) (by decide +kernel)
theorem flag153_5 : ¬ EqualList 4 3 6 t153 := rejected (x := (1, 1, 0)) (y := (0, 0, 5)) (by decide +kernel)
theorem flag153_6 : ¬ EqualList 3 4 6 t153 := rejected (x := (1, 1, 0)) (y := (0, 0, 5)) (by decide +kernel)
theorem flag153_7 : ¬ EqualList 4 4 6 t153 := rejected (x := (1, 1, 0)) (y := (0, 0, 5)) (by decide +kernel)

def t154 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 1, 0), (0, 2, 1), (1, 0, 0), (2, 0, 2)]
theorem rows154 : t154.Nodup ∧ t154.length = 9 ∧
    (∀ r ∈ t154, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 5) := by decide +kernel
theorem flag154_3 : EqualList 4 4 5 t154 := certified (by decide +kernel)
theorem flag154_0 : EqualList 3 3 5 t154 := restrict flag154_3 (by decide) (by decide) (by decide)
theorem flag154_1 : EqualList 4 3 5 t154 := restrict flag154_3 (by decide) (by decide) (by decide)
theorem flag154_2 : EqualList 3 4 5 t154 := restrict flag154_3 (by decide) (by decide) (by decide)
theorem flag154_4 : ¬ EqualList 3 3 6 t154 := rejected (x := (1, 1, 0)) (y := (0, 0, 5)) (by decide +kernel)
theorem flag154_5 : ¬ EqualList 4 3 6 t154 := rejected (x := (1, 1, 0)) (y := (0, 0, 5)) (by decide +kernel)
theorem flag154_6 : ¬ EqualList 3 4 6 t154 := rejected (x := (1, 1, 0)) (y := (0, 0, 5)) (by decide +kernel)
theorem flag154_7 : ¬ EqualList 4 4 6 t154 := rejected (x := (1, 1, 0)) (y := (0, 0, 5)) (by decide +kernel)

def t155 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 1, 0), (0, 2, 1), (1, 0, 2), (2, 0, 3)]
theorem rows155 : t155.Nodup ∧ t155.length = 9 ∧
    (∀ r ∈ t155, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 5) := by decide +kernel
theorem flag155_3 : EqualList 4 4 5 t155 := certified (by decide +kernel)
theorem flag155_0 : EqualList 3 3 5 t155 := restrict flag155_3 (by decide) (by decide) (by decide)
theorem flag155_1 : EqualList 4 3 5 t155 := restrict flag155_3 (by decide) (by decide) (by decide)
theorem flag155_2 : EqualList 3 4 5 t155 := restrict flag155_3 (by decide) (by decide) (by decide)
theorem flag155_4 : ¬ EqualList 3 3 6 t155 := rejected (x := (1, 1, 5)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag155_5 : ¬ EqualList 4 3 6 t155 := rejected (x := (1, 1, 5)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag155_6 : ¬ EqualList 3 4 6 t155 := rejected (x := (1, 1, 5)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag155_7 : ¬ EqualList 4 4 6 t155 := rejected (x := (1, 1, 5)) (y := (0, 1, 3)) (by decide +kernel)

def t156 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (1, 1, 0), (2, 2, 0), (3, 3, 0), (4, 4, 0)]
theorem rows156 : t156.Nodup ∧ t156.length = 9 ∧
    (∀ r ∈ t156, r.1 < 5 ∧ r.2.1 < 5 ∧ r.2.2 < 5) := by decide +kernel
theorem flag156_3 : EqualList 6 6 5 t156 := certified (by decide +kernel)
theorem flag156_0 : EqualList 5 5 5 t156 := restrict flag156_3 (by decide) (by decide) (by decide)
theorem flag156_1 : EqualList 6 5 5 t156 := restrict flag156_3 (by decide) (by decide) (by decide)
theorem flag156_2 : EqualList 5 6 5 t156 := restrict flag156_3 (by decide) (by decide) (by decide)
theorem flag156_4 : ¬ EqualList 5 5 6 t156 := rejected (x := (1, 1, 5)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag156_5 : ¬ EqualList 6 5 6 t156 := rejected (x := (1, 1, 5)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag156_6 : ¬ EqualList 5 6 6 t156 := rejected (x := (1, 1, 5)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag156_7 : ¬ EqualList 6 6 6 t156 := rejected (x := (1, 1, 5)) (y := (0, 2, 0)) (by decide +kernel)

def t157 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (1, 1, 0), (2, 2, 0), (3, 3, 0), (4, 4, 1)]
theorem rows157 : t157.Nodup ∧ t157.length = 9 ∧
    (∀ r ∈ t157, r.1 < 5 ∧ r.2.1 < 5 ∧ r.2.2 < 5) := by decide +kernel
theorem flag157_3 : EqualList 6 6 5 t157 := certified (by decide +kernel)
theorem flag157_0 : EqualList 5 5 5 t157 := restrict flag157_3 (by decide) (by decide) (by decide)
theorem flag157_1 : EqualList 6 5 5 t157 := restrict flag157_3 (by decide) (by decide) (by decide)
theorem flag157_2 : EqualList 5 6 5 t157 := restrict flag157_3 (by decide) (by decide) (by decide)
theorem flag157_4 : ¬ EqualList 5 5 6 t157 := rejected (x := (1, 1, 5)) (y := (0, 4, 0)) (by decide +kernel)
theorem flag157_5 : ¬ EqualList 6 5 6 t157 := rejected (x := (1, 1, 5)) (y := (0, 4, 0)) (by decide +kernel)
theorem flag157_6 : ¬ EqualList 5 6 6 t157 := rejected (x := (1, 1, 5)) (y := (0, 4, 0)) (by decide +kernel)
theorem flag157_7 : ¬ EqualList 6 6 6 t157 := rejected (x := (1, 1, 5)) (y := (0, 4, 0)) (by decide +kernel)

def t158 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (1, 1, 0), (2, 2, 0), (3, 3, 1), (4, 4, 1)]
theorem rows158 : t158.Nodup ∧ t158.length = 9 ∧
    (∀ r ∈ t158, r.1 < 5 ∧ r.2.1 < 5 ∧ r.2.2 < 5) := by decide +kernel
theorem flag158_3 : EqualList 6 6 5 t158 := certified (by decide +kernel)
theorem flag158_0 : EqualList 5 5 5 t158 := restrict flag158_3 (by decide) (by decide) (by decide)
theorem flag158_1 : EqualList 6 5 5 t158 := restrict flag158_3 (by decide) (by decide) (by decide)
theorem flag158_2 : EqualList 5 6 5 t158 := restrict flag158_3 (by decide) (by decide) (by decide)
theorem flag158_4 : ¬ EqualList 5 5 6 t158 := rejected (x := (1, 1, 5)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag158_5 : ¬ EqualList 6 5 6 t158 := rejected (x := (1, 1, 5)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag158_6 : ¬ EqualList 5 6 6 t158 := rejected (x := (1, 1, 5)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag158_7 : ¬ EqualList 6 6 6 t158 := rejected (x := (1, 1, 5)) (y := (0, 2, 1)) (by decide +kernel)

def t159 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (1, 1, 0), (2, 2, 0), (3, 3, 1), (4, 4, 2)]
theorem rows159 : t159.Nodup ∧ t159.length = 9 ∧
    (∀ r ∈ t159, r.1 < 5 ∧ r.2.1 < 5 ∧ r.2.2 < 5) := by decide +kernel
theorem flag159_3 : EqualList 6 6 5 t159 := certified (by decide +kernel)
theorem flag159_0 : EqualList 5 5 5 t159 := restrict flag159_3 (by decide) (by decide) (by decide)
theorem flag159_1 : EqualList 6 5 5 t159 := restrict flag159_3 (by decide) (by decide) (by decide)
theorem flag159_2 : EqualList 5 6 5 t159 := restrict flag159_3 (by decide) (by decide) (by decide)
theorem flag159_4 : ¬ EqualList 5 5 6 t159 := rejected (x := (1, 2, 5)) (y := (0, 3, 2)) (by decide +kernel)
theorem flag159_5 : ¬ EqualList 6 5 6 t159 := rejected (x := (1, 2, 5)) (y := (0, 3, 2)) (by decide +kernel)
theorem flag159_6 : ¬ EqualList 5 6 6 t159 := rejected (x := (1, 2, 5)) (y := (0, 3, 2)) (by decide +kernel)
theorem flag159_7 : ¬ EqualList 6 6 6 t159 := rejected (x := (1, 2, 5)) (y := (0, 3, 2)) (by decide +kernel)

def t160 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (1, 1, 0), (2, 2, 1), (3, 3, 2), (4, 4, 3)]
theorem rows160 : t160.Nodup ∧ t160.length = 9 ∧
    (∀ r ∈ t160, r.1 < 5 ∧ r.2.1 < 5 ∧ r.2.2 < 5) := by decide +kernel
theorem flag160_3 : EqualList 6 6 5 t160 := certified (by decide +kernel)
theorem flag160_0 : EqualList 5 5 5 t160 := restrict flag160_3 (by decide) (by decide) (by decide)
theorem flag160_1 : EqualList 6 5 5 t160 := restrict flag160_3 (by decide) (by decide) (by decide)
theorem flag160_2 : EqualList 5 6 5 t160 := restrict flag160_3 (by decide) (by decide) (by decide)
theorem flag160_4 : ¬ EqualList 5 5 6 t160 := rejected (x := (1, 2, 5)) (y := (0, 3, 3)) (by decide +kernel)
theorem flag160_5 : ¬ EqualList 6 5 6 t160 := rejected (x := (1, 2, 5)) (y := (0, 3, 3)) (by decide +kernel)
theorem flag160_6 : ¬ EqualList 5 6 6 t160 := rejected (x := (1, 2, 5)) (y := (0, 3, 3)) (by decide +kernel)
theorem flag160_7 : ¬ EqualList 6 6 6 t160 := rejected (x := (1, 2, 5)) (y := (0, 3, 3)) (by decide +kernel)
end Hamming.Flags
