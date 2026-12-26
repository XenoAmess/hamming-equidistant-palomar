module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t111 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (0, 2, 0), (1, 0, 1), (1, 1, 1), (2, 1, 0)]
theorem rows111 : t111.Nodup ∧ t111.length = 7 ∧
    (∀ r ∈ t111, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag111_2 : EqualList 3 4 3 t111 := certified (by decide +kernel)
theorem flag111_0 : EqualList 3 3 3 t111 := restrict flag111_2 (by decide) (by decide) (by decide)
theorem flag111_1 : ¬ EqualList 4 3 3 t111 := rejected (x := (3, 0, 0)) (y := (2, 1, 2)) (by decide +kernel)
theorem flag111_3 : ¬ EqualList 4 4 3 t111 := rejected (x := (3, 0, 0)) (y := (2, 1, 2)) (by decide +kernel)
theorem flag111_4 : ¬ EqualList 3 3 4 t111 := rejected (x := (1, 1, 2)) (y := (0, 2, 3)) (by decide +kernel)
theorem flag111_5 : ¬ EqualList 4 3 4 t111 := rejected (x := (1, 1, 2)) (y := (0, 2, 3)) (by decide +kernel)
theorem flag111_6 : ¬ EqualList 3 4 4 t111 := rejected (x := (1, 1, 2)) (y := (0, 2, 3)) (by decide +kernel)
theorem flag111_7 : ¬ EqualList 4 4 4 t111 := rejected (x := (1, 1, 2)) (y := (0, 2, 3)) (by decide +kernel)

def t112 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (0, 2, 0), (1, 0, 1), (1, 1, 1), (2, 2, 1)]
theorem rows112 : t112.Nodup ∧ t112.length = 7 ∧
    (∀ r ∈ t112, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag112_0 : EqualList 3 3 3 t112 := certified (by decide +kernel)
theorem flag112_1 : ¬ EqualList 4 3 3 t112 := rejected (x := (3, 0, 0)) (y := (2, 1, 2)) (by decide +kernel)
theorem flag112_2 : ¬ EqualList 3 4 3 t112 := rejected (x := (0, 3, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag112_3 : ¬ EqualList 4 4 3 t112 := rejected (x := (0, 3, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag112_4 : ¬ EqualList 3 3 4 t112 := rejected (x := (1, 1, 2)) (y := (0, 2, 3)) (by decide +kernel)
theorem flag112_5 : ¬ EqualList 4 3 4 t112 := rejected (x := (1, 1, 2)) (y := (0, 2, 3)) (by decide +kernel)
theorem flag112_6 : ¬ EqualList 3 4 4 t112 := rejected (x := (0, 3, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag112_7 : ¬ EqualList 4 4 4 t112 := rejected (x := (0, 3, 0)) (y := (0, 1, 1)) (by decide +kernel)

def t113 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (0, 2, 0), (1, 0, 2), (1, 1, 1), (2, 0, 0)]
theorem rows113 : t113.Nodup ∧ t113.length = 7 ∧
    (∀ r ∈ t113, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag113_0 : EqualList 3 3 3 t113 := certified (by decide +kernel)
theorem flag113_1 : ¬ EqualList 4 3 3 t113 := rejected (x := (3, 0, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag113_2 : ¬ EqualList 3 4 3 t113 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag113_3 : ¬ EqualList 4 4 3 t113 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag113_4 : ¬ EqualList 3 3 4 t113 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag113_5 : ¬ EqualList 4 3 4 t113 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag113_6 : ¬ EqualList 3 4 4 t113 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag113_7 : ¬ EqualList 4 4 4 t113 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t114 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (0, 2, 0), (1, 0, 2), (1, 1, 1), (2, 1, 1)]
theorem rows114 : t114.Nodup ∧ t114.length = 7 ∧
    (∀ r ∈ t114, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag114_0 : EqualList 3 3 3 t114 := certified (by decide +kernel)
theorem flag114_1 : ¬ EqualList 4 3 3 t114 := rejected (x := (3, 0, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag114_2 : ¬ EqualList 3 4 3 t114 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag114_3 : ¬ EqualList 4 4 3 t114 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag114_4 : ¬ EqualList 3 3 4 t114 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag114_5 : ¬ EqualList 4 3 4 t114 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag114_6 : ¬ EqualList 3 4 4 t114 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag114_7 : ¬ EqualList 4 4 4 t114 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)

def t115 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (0, 2, 0), (1, 0, 2), (1, 1, 1), (2, 2, 2)]
theorem rows115 : t115.Nodup ∧ t115.length = 7 ∧
    (∀ r ∈ t115, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag115_0 : EqualList 3 3 3 t115 := certified (by decide +kernel)
theorem flag115_1 : ¬ EqualList 4 3 3 t115 := rejected (x := (3, 0, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag115_2 : ¬ EqualList 3 4 3 t115 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag115_3 : ¬ EqualList 4 4 3 t115 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag115_4 : ¬ EqualList 3 3 4 t115 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag115_5 : ¬ EqualList 4 3 4 t115 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag115_6 : ¬ EqualList 3 4 4 t115 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag115_7 : ¬ EqualList 4 4 4 t115 := rejected (x := (1, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t116 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (0, 2, 0), (1, 0, 2), (1, 1, 2), (2, 0, 1)]
theorem rows116 : t116.Nodup ∧ t116.length = 7 ∧
    (∀ r ∈ t116, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag116_0 : EqualList 3 3 3 t116 := certified (by decide +kernel)
theorem flag116_1 : ¬ EqualList 4 3 3 t116 := rejected (x := (3, 0, 1)) (y := (0, 1, 0)) (by decide +kernel)
theorem flag116_2 : ¬ EqualList 3 4 3 t116 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag116_3 : ¬ EqualList 4 4 3 t116 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag116_4 : ¬ EqualList 3 3 4 t116 := rejected (x := (0, 2, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag116_5 : ¬ EqualList 4 3 4 t116 := rejected (x := (0, 2, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag116_6 : ¬ EqualList 3 4 4 t116 := rejected (x := (0, 2, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag116_7 : ¬ EqualList 4 4 4 t116 := rejected (x := (0, 2, 3)) (y := (0, 0, 2)) (by decide +kernel)

def t117 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (0, 2, 0), (1, 0, 2), (1, 1, 2), (2, 2, 0)]
theorem rows117 : t117.Nodup ∧ t117.length = 7 ∧
    (∀ r ∈ t117, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag117_0 : EqualList 3 3 3 t117 := certified (by decide +kernel)
theorem flag117_1 : ¬ EqualList 4 3 3 t117 := rejected (x := (3, 0, 1)) (y := (0, 1, 0)) (by decide +kernel)
theorem flag117_2 : ¬ EqualList 3 4 3 t117 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag117_3 : ¬ EqualList 4 4 3 t117 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag117_4 : ¬ EqualList 3 3 4 t117 := rejected (x := (0, 2, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag117_5 : ¬ EqualList 4 3 4 t117 := rejected (x := (0, 2, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag117_6 : ¬ EqualList 3 4 4 t117 := rejected (x := (0, 2, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag117_7 : ¬ EqualList 4 4 4 t117 := rejected (x := (0, 2, 3)) (y := (0, 0, 2)) (by decide +kernel)

def t118 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (0, 2, 0), (1, 1, 1), (1, 1, 2), (2, 0, 2)]
theorem rows118 : t118.Nodup ∧ t118.length = 7 ∧
    (∀ r ∈ t118, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag118_0 : EqualList 3 3 3 t118 := certified (by decide +kernel)
theorem flag118_1 : ¬ EqualList 4 3 3 t118 := rejected (x := (3, 0, 0)) (y := (2, 1, 2)) (by decide +kernel)
theorem flag118_2 : ¬ EqualList 3 4 3 t118 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag118_3 : ¬ EqualList 4 4 3 t118 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag118_4 : ¬ EqualList 3 3 4 t118 := rejected (x := (1, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag118_5 : ¬ EqualList 4 3 4 t118 := rejected (x := (1, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag118_6 : ¬ EqualList 3 4 4 t118 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag118_7 : ¬ EqualList 4 4 4 t118 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)

def t119 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (0, 2, 0), (1, 1, 1), (1, 1, 2), (2, 2, 1)]
theorem rows119 : t119.Nodup ∧ t119.length = 7 ∧
    (∀ r ∈ t119, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag119_0 : EqualList 3 3 3 t119 := certified (by decide +kernel)
theorem flag119_1 : ¬ EqualList 4 3 3 t119 := rejected (x := (3, 0, 0)) (y := (2, 1, 2)) (by decide +kernel)
theorem flag119_2 : ¬ EqualList 3 4 3 t119 := rejected (x := (0, 3, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag119_3 : ¬ EqualList 4 4 3 t119 := rejected (x := (0, 3, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag119_4 : ¬ EqualList 3 3 4 t119 := rejected (x := (1, 1, 3)) (y := (0, 2, 2)) (by decide +kernel)
theorem flag119_5 : ¬ EqualList 4 3 4 t119 := rejected (x := (1, 1, 3)) (y := (0, 2, 2)) (by decide +kernel)
theorem flag119_6 : ¬ EqualList 3 4 4 t119 := rejected (x := (0, 3, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag119_7 : ¬ EqualList 4 4 4 t119 := rejected (x := (0, 3, 0)) (y := (0, 1, 1)) (by decide +kernel)

def t120 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (0, 2, 0), (1, 1, 2), (1, 2, 1), (2, 1, 2)]
theorem rows120 : t120.Nodup ∧ t120.length = 7 ∧
    (∀ r ∈ t120, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag120_0 : EqualList 3 3 3 t120 := certified (by decide +kernel)
theorem flag120_1 : ¬ EqualList 4 3 3 t120 := rejected (x := (3, 0, 1)) (y := (0, 1, 0)) (by decide +kernel)
theorem flag120_2 : ¬ EqualList 3 4 3 t120 := rejected (x := (0, 3, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag120_3 : ¬ EqualList 4 4 3 t120 := rejected (x := (0, 3, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag120_4 : ¬ EqualList 3 3 4 t120 := rejected (x := (0, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag120_5 : ¬ EqualList 4 3 4 t120 := rejected (x := (0, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag120_6 : ¬ EqualList 3 4 4 t120 := rejected (x := (0, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag120_7 : ¬ EqualList 4 4 4 t120 := rejected (x := (0, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
end Hamming.Flags
