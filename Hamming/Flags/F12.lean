module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t121 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (0, 2, 2), (1, 0, 0), (1, 1, 0), (2, 1, 1)]
theorem rows121 : t121.Nodup ∧ t121.length = 7 ∧
    (∀ r ∈ t121, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag121_2 : EqualList 3 4 3 t121 := certified (by decide +kernel)
theorem flag121_0 : EqualList 3 3 3 t121 := restrict flag121_2 (by decide) (by decide) (by decide)
theorem flag121_1 : ¬ EqualList 4 3 3 t121 := rejected (x := (3, 0, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag121_3 : ¬ EqualList 4 4 3 t121 := rejected (x := (3, 0, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag121_4 : ¬ EqualList 3 3 4 t121 := rejected (x := (1, 1, 2)) (y := (0, 2, 3)) (by decide +kernel)
theorem flag121_5 : ¬ EqualList 4 3 4 t121 := rejected (x := (1, 1, 2)) (y := (0, 2, 3)) (by decide +kernel)
theorem flag121_6 : ¬ EqualList 3 4 4 t121 := rejected (x := (1, 1, 2)) (y := (0, 2, 3)) (by decide +kernel)
theorem flag121_7 : ¬ EqualList 4 4 4 t121 := rejected (x := (1, 1, 2)) (y := (0, 2, 3)) (by decide +kernel)

def t122 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (0, 2, 2), (1, 1, 0), (1, 1, 1), (2, 2, 2)]
theorem rows122 : t122.Nodup ∧ t122.length = 7 ∧
    (∀ r ∈ t122, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag122_0 : EqualList 3 3 3 t122 := certified (by decide +kernel)
theorem flag122_1 : ¬ EqualList 4 3 3 t122 := rejected (x := (3, 0, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag122_2 : ¬ EqualList 3 4 3 t122 := rejected (x := (1, 3, 0)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag122_3 : ¬ EqualList 4 4 3 t122 := rejected (x := (1, 3, 0)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag122_4 : ¬ EqualList 3 3 4 t122 := rejected (x := (1, 0, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag122_5 : ¬ EqualList 4 3 4 t122 := rejected (x := (1, 0, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag122_6 : ¬ EqualList 3 4 4 t122 := rejected (x := (1, 0, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag122_7 : ¬ EqualList 4 4 4 t122 := rejected (x := (1, 0, 3)) (y := (0, 0, 2)) (by decide +kernel)

def t123 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (1, 0, 0), (1, 1, 2), (1, 2, 0), (2, 2, 1)]
theorem rows123 : t123.Nodup ∧ t123.length = 7 ∧
    (∀ r ∈ t123, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag123_0 : EqualList 3 3 3 t123 := certified (by decide +kernel)
theorem flag123_1 : ¬ EqualList 4 3 3 t123 := rejected (x := (3, 0, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag123_2 : ¬ EqualList 3 4 3 t123 := rejected (x := (0, 3, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag123_3 : ¬ EqualList 4 4 3 t123 := rejected (x := (0, 3, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag123_4 : ¬ EqualList 3 3 4 t123 := rejected (x := (0, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag123_5 : ¬ EqualList 4 3 4 t123 := rejected (x := (0, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag123_6 : ¬ EqualList 3 4 4 t123 := rejected (x := (0, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag123_7 : ¬ EqualList 4 4 4 t123 := rejected (x := (0, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t124 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (1, 0, 2), (1, 1, 0), (1, 1, 1), (2, 2, 2)]
theorem rows124 : t124.Nodup ∧ t124.length = 7 ∧
    (∀ r ∈ t124, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag124_0 : EqualList 3 3 3 t124 := certified (by decide +kernel)
theorem flag124_1 : ¬ EqualList 4 3 3 t124 := rejected (x := (3, 0, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag124_2 : ¬ EqualList 3 4 3 t124 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag124_3 : ¬ EqualList 4 4 3 t124 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag124_4 : ¬ EqualList 3 3 4 t124 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag124_5 : ¬ EqualList 4 3 4 t124 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag124_6 : ¬ EqualList 3 4 4 t124 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag124_7 : ¬ EqualList 4 4 4 t124 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t125 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (1, 0, 2), (1, 1, 2), (2, 2, 0), (2, 2, 1)]
theorem rows125 : t125.Nodup ∧ t125.length = 7 ∧
    (∀ r ∈ t125, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag125_0 : EqualList 3 3 3 t125 := certified (by decide +kernel)
theorem flag125_1 : ¬ EqualList 4 3 3 t125 := rejected (x := (3, 0, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag125_2 : ¬ EqualList 3 4 3 t125 := rejected (x := (1, 0, 0)) (y := (0, 3, 1)) (by decide +kernel)
theorem flag125_3 : ¬ EqualList 4 4 3 t125 := rejected (x := (1, 0, 0)) (y := (0, 3, 1)) (by decide +kernel)
theorem flag125_4 : ¬ EqualList 3 3 4 t125 := rejected (x := (0, 2, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag125_5 : ¬ EqualList 4 3 4 t125 := rejected (x := (0, 2, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag125_6 : ¬ EqualList 3 4 4 t125 := rejected (x := (0, 2, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag125_7 : ¬ EqualList 4 4 4 t125 := rejected (x := (0, 2, 3)) (y := (0, 0, 2)) (by decide +kernel)

def t126 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (1, 1, 0), (1, 2, 1), (1, 2, 2), (2, 1, 1)]
theorem rows126 : t126.Nodup ∧ t126.length = 7 ∧
    (∀ r ∈ t126, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag126_0 : EqualList 3 3 3 t126 := certified (by decide +kernel)
theorem flag126_1 : ¬ EqualList 4 3 3 t126 := rejected (x := (3, 0, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag126_2 : ¬ EqualList 3 4 3 t126 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag126_3 : ¬ EqualList 4 4 3 t126 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag126_4 : ¬ EqualList 3 3 4 t126 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag126_5 : ¬ EqualList 4 3 4 t126 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag126_6 : ¬ EqualList 3 4 4 t126 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag126_7 : ¬ EqualList 4 4 4 t126 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t127 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (1, 1, 0), (1, 2, 2), (2, 1, 1), (2, 2, 2)]
theorem rows127 : t127.Nodup ∧ t127.length = 7 ∧
    (∀ r ∈ t127, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag127_0 : EqualList 3 3 3 t127 := certified (by decide +kernel)
theorem flag127_1 : ¬ EqualList 4 3 3 t127 := rejected (x := (3, 0, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag127_2 : ¬ EqualList 3 4 3 t127 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag127_3 : ¬ EqualList 4 4 3 t127 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag127_4 : ¬ EqualList 3 3 4 t127 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag127_5 : ¬ EqualList 4 3 4 t127 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag127_6 : ¬ EqualList 3 4 4 t127 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag127_7 : ¬ EqualList 4 4 4 t127 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t128 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (1, 1, 2), (1, 2, 0), (1, 2, 1), (2, 1, 2)]
theorem rows128 : t128.Nodup ∧ t128.length = 7 ∧
    (∀ r ∈ t128, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag128_0 : EqualList 3 3 3 t128 := certified (by decide +kernel)
theorem flag128_1 : ¬ EqualList 4 3 3 t128 := rejected (x := (3, 0, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag128_2 : ¬ EqualList 3 4 3 t128 := rejected (x := (0, 3, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag128_3 : ¬ EqualList 4 4 3 t128 := rejected (x := (0, 3, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag128_4 : ¬ EqualList 3 3 4 t128 := rejected (x := (0, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag128_5 : ¬ EqualList 4 3 4 t128 := rejected (x := (0, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag128_6 : ¬ EqualList 3 4 4 t128 := rejected (x := (0, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag128_7 : ¬ EqualList 4 4 4 t128 := rejected (x := (0, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t129 : List Row := [(0, 0, 0), (0, 1, 1), (0, 2, 2), (0, 3, 3), (0, 4, 4), (1, 0, 0), (2, 0, 0)]
theorem rows129 : t129.Nodup ∧ t129.length = 7 ∧
    (∀ r ∈ t129, r.1 < 3 ∧ r.2.1 < 5 ∧ r.2.2 < 5) := by decide +kernel
theorem flag129_6 : EqualList 3 6 6 t129 := certified (by decide +kernel)
theorem flag129_0 : EqualList 3 5 5 t129 := restrict flag129_6 (by decide) (by decide) (by decide)
theorem flag129_1 : ¬ EqualList 4 5 5 t129 := rejected (x := (3, 0, 0)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag129_2 : EqualList 3 6 5 t129 := restrict flag129_6 (by decide) (by decide) (by decide)
theorem flag129_3 : ¬ EqualList 4 6 5 t129 := rejected (x := (3, 0, 0)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag129_4 : EqualList 3 5 6 t129 := restrict flag129_6 (by decide) (by decide) (by decide)
theorem flag129_5 : ¬ EqualList 4 5 6 t129 := rejected (x := (3, 0, 0)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag129_7 : ¬ EqualList 4 6 6 t129 := rejected (x := (3, 0, 0)) (y := (0, 1, 2)) (by decide +kernel)

def t130 : List Row := [(0, 0, 0), (0, 1, 1), (0, 2, 2), (0, 3, 3), (1, 0, 0), (1, 4, 4), (2, 0, 0)]
theorem rows130 : t130.Nodup ∧ t130.length = 7 ∧
    (∀ r ∈ t130, r.1 < 3 ∧ r.2.1 < 5 ∧ r.2.2 < 5) := by decide +kernel
theorem flag130_6 : EqualList 3 6 6 t130 := certified (by decide +kernel)
theorem flag130_0 : EqualList 3 5 5 t130 := restrict flag130_6 (by decide) (by decide) (by decide)
theorem flag130_1 : ¬ EqualList 4 5 5 t130 := rejected (x := (3, 0, 0)) (y := (0, 1, 4)) (by decide +kernel)
theorem flag130_2 : EqualList 3 6 5 t130 := restrict flag130_6 (by decide) (by decide) (by decide)
theorem flag130_3 : ¬ EqualList 4 6 5 t130 := rejected (x := (3, 0, 0)) (y := (0, 1, 4)) (by decide +kernel)
theorem flag130_4 : EqualList 3 5 6 t130 := restrict flag130_6 (by decide) (by decide) (by decide)
theorem flag130_5 : ¬ EqualList 4 5 6 t130 := rejected (x := (3, 0, 0)) (y := (0, 1, 4)) (by decide +kernel)
theorem flag130_7 : ¬ EqualList 4 6 6 t130 := rejected (x := (3, 0, 0)) (y := (0, 1, 4)) (by decide +kernel)
end Hamming.Flags
