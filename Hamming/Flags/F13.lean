module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t131 : List Row := [(0, 0, 0), (0, 1, 1), (0, 2, 2), (1, 0, 0), (1, 1, 2), (1, 2, 1), (2, 0, 0)]
theorem rows131 : t131.Nodup ∧ t131.length = 7 ∧
    (∀ r ∈ t131, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag131_1 : EqualList 4 3 3 t131 := certified (by decide +kernel)
theorem flag131_0 : EqualList 3 3 3 t131 := restrict flag131_1 (by decide) (by decide) (by decide)
theorem flag131_2 : ¬ EqualList 3 4 3 t131 := rejected (x := (0, 3, 1)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag131_3 : ¬ EqualList 4 4 3 t131 := rejected (x := (0, 3, 1)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag131_4 : ¬ EqualList 3 3 4 t131 := rejected (x := (0, 2, 0)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag131_5 : ¬ EqualList 4 3 4 t131 := rejected (x := (0, 2, 0)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag131_6 : ¬ EqualList 3 4 4 t131 := rejected (x := (0, 2, 0)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag131_7 : ¬ EqualList 4 4 4 t131 := rejected (x := (0, 2, 0)) (y := (0, 1, 3)) (by decide +kernel)

def t132 : List Row := [(0, 0, 0), (0, 1, 1), (0, 2, 2), (1, 0, 0), (1, 1, 2), (1, 2, 1), (2, 0, 1)]
theorem rows132 : t132.Nodup ∧ t132.length = 7 ∧
    (∀ r ∈ t132, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag132_1 : EqualList 4 3 3 t132 := certified (by decide +kernel)
theorem flag132_0 : EqualList 3 3 3 t132 := restrict flag132_1 (by decide) (by decide) (by decide)
theorem flag132_2 : ¬ EqualList 3 4 3 t132 := rejected (x := (0, 3, 2)) (y := (0, 0, 1)) (by decide +kernel)
theorem flag132_3 : ¬ EqualList 4 4 3 t132 := rejected (x := (0, 3, 2)) (y := (0, 0, 1)) (by decide +kernel)
theorem flag132_4 : ¬ EqualList 3 3 4 t132 := rejected (x := (1, 1, 1)) (y := (0, 2, 3)) (by decide +kernel)
theorem flag132_5 : ¬ EqualList 4 3 4 t132 := rejected (x := (1, 1, 1)) (y := (0, 2, 3)) (by decide +kernel)
theorem flag132_6 : ¬ EqualList 3 4 4 t132 := rejected (x := (0, 3, 2)) (y := (0, 0, 1)) (by decide +kernel)
theorem flag132_7 : ¬ EqualList 4 4 4 t132 := rejected (x := (0, 3, 2)) (y := (0, 0, 1)) (by decide +kernel)

def t133 : List Row := [(0, 0, 0), (0, 1, 1), (0, 2, 2), (1, 0, 0), (1, 3, 3), (1, 4, 4), (2, 0, 0)]
theorem rows133 : t133.Nodup ∧ t133.length = 7 ∧
    (∀ r ∈ t133, r.1 < 3 ∧ r.2.1 < 5 ∧ r.2.2 < 5) := by decide +kernel
theorem flag133_6 : EqualList 3 6 6 t133 := certified (by decide +kernel)
theorem flag133_0 : EqualList 3 5 5 t133 := restrict flag133_6 (by decide) (by decide) (by decide)
theorem flag133_1 : ¬ EqualList 4 5 5 t133 := rejected (x := (3, 0, 0)) (y := (0, 3, 4)) (by decide +kernel)
theorem flag133_2 : EqualList 3 6 5 t133 := restrict flag133_6 (by decide) (by decide) (by decide)
theorem flag133_3 : ¬ EqualList 4 6 5 t133 := rejected (x := (3, 0, 0)) (y := (0, 3, 4)) (by decide +kernel)
theorem flag133_4 : EqualList 3 5 6 t133 := restrict flag133_6 (by decide) (by decide) (by decide)
theorem flag133_5 : ¬ EqualList 4 5 6 t133 := rejected (x := (3, 0, 0)) (y := (0, 3, 4)) (by decide +kernel)
theorem flag133_7 : ¬ EqualList 4 6 6 t133 := rejected (x := (3, 0, 0)) (y := (0, 3, 4)) (by decide +kernel)

def t134 : List Row := [(0, 0, 0), (0, 1, 1), (0, 2, 2), (1, 0, 0), (1, 3, 3), (2, 0, 0), (2, 4, 4)]
theorem rows134 : t134.Nodup ∧ t134.length = 7 ∧
    (∀ r ∈ t134, r.1 < 3 ∧ r.2.1 < 5 ∧ r.2.2 < 5) := by decide +kernel
theorem flag134_6 : EqualList 3 6 6 t134 := certified (by decide +kernel)
theorem flag134_0 : EqualList 3 5 5 t134 := restrict flag134_6 (by decide) (by decide) (by decide)
theorem flag134_1 : ¬ EqualList 4 5 5 t134 := rejected (x := (3, 0, 0)) (y := (0, 3, 4)) (by decide +kernel)
theorem flag134_2 : EqualList 3 6 5 t134 := restrict flag134_6 (by decide) (by decide) (by decide)
theorem flag134_3 : ¬ EqualList 4 6 5 t134 := rejected (x := (3, 0, 0)) (y := (0, 3, 4)) (by decide +kernel)
theorem flag134_4 : EqualList 3 5 6 t134 := restrict flag134_6 (by decide) (by decide) (by decide)
theorem flag134_5 : ¬ EqualList 4 5 6 t134 := rejected (x := (3, 0, 0)) (y := (0, 3, 4)) (by decide +kernel)
theorem flag134_7 : ¬ EqualList 4 6 6 t134 := rejected (x := (3, 0, 0)) (y := (0, 3, 4)) (by decide +kernel)

def t135 : List Row := [(0, 0, 0), (0, 1, 1), (0, 2, 2), (1, 0, 1), (1, 1, 0), (1, 2, 2), (2, 0, 0)]
theorem rows135 : t135.Nodup ∧ t135.length = 7 ∧
    (∀ r ∈ t135, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag135_1 : EqualList 4 3 3 t135 := certified (by decide +kernel)
theorem flag135_0 : EqualList 3 3 3 t135 := restrict flag135_1 (by decide) (by decide) (by decide)
theorem flag135_2 : ¬ EqualList 3 4 3 t135 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag135_3 : ¬ EqualList 4 4 3 t135 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag135_4 : ¬ EqualList 3 3 4 t135 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag135_5 : ¬ EqualList 4 3 4 t135 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag135_6 : ¬ EqualList 3 4 4 t135 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag135_7 : ¬ EqualList 4 4 4 t135 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t136 : List Row := [(0, 0, 0), (0, 1, 1), (0, 2, 2), (1, 0, 1), (1, 1, 0), (2, 0, 2), (2, 2, 0)]
theorem rows136 : t136.Nodup ∧ t136.length = 7 ∧
    (∀ r ∈ t136, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag136_0 : EqualList 3 3 3 t136 := certified (by decide +kernel)
theorem flag136_1 : ¬ EqualList 4 3 3 t136 := rejected (x := (3, 0, 1)) (y := (0, 1, 0)) (by decide +kernel)
theorem flag136_2 : ¬ EqualList 3 4 3 t136 := rejected (x := (1, 0, 0)) (y := (0, 3, 1)) (by decide +kernel)
theorem flag136_3 : ¬ EqualList 4 4 3 t136 := rejected (x := (1, 0, 0)) (y := (0, 3, 1)) (by decide +kernel)
theorem flag136_4 : ¬ EqualList 3 3 4 t136 := rejected (x := (1, 0, 0)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag136_5 : ¬ EqualList 4 3 4 t136 := rejected (x := (1, 0, 0)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag136_6 : ¬ EqualList 3 4 4 t136 := rejected (x := (1, 0, 0)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag136_7 : ¬ EqualList 4 4 4 t136 := rejected (x := (1, 0, 0)) (y := (0, 1, 3)) (by decide +kernel)

def t137 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 2, 0), (1, 0, 0), (2, 0, 0)]
theorem rows137 : t137.Nodup ∧ t137.length = 8 ∧
    (∀ r ∈ t137, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 4) := by decide +kernel
theorem flag137_3 : EqualList 4 4 4 t137 := certified (by decide +kernel)
theorem flag137_5 : EqualList 4 3 5 t137 := certified (by decide +kernel)
theorem flag137_6 : EqualList 3 4 5 t137 := certified (by decide +kernel)
theorem flag137_0 : EqualList 3 3 4 t137 := restrict flag137_3 (by decide) (by decide) (by decide)
theorem flag137_1 : EqualList 4 3 4 t137 := restrict flag137_3 (by decide) (by decide) (by decide)
theorem flag137_2 : EqualList 3 4 4 t137 := restrict flag137_3 (by decide) (by decide) (by decide)
theorem flag137_4 : EqualList 3 3 5 t137 := restrict flag137_5 (by decide) (by decide) (by decide)
theorem flag137_7 : ¬ EqualList 4 4 5 t137 := rejected (x := (3, 0, 0)) (y := (1, 3, 4)) (by decide +kernel)

def t138 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 2, 0), (1, 0, 0), (2, 0, 1)]
theorem rows138 : t138.Nodup ∧ t138.length = 8 ∧
    (∀ r ∈ t138, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 4) := by decide +kernel
theorem flag138_3 : EqualList 4 4 4 t138 := certified (by decide +kernel)
theorem flag138_0 : EqualList 3 3 4 t138 := restrict flag138_3 (by decide) (by decide) (by decide)
theorem flag138_1 : EqualList 4 3 4 t138 := restrict flag138_3 (by decide) (by decide) (by decide)
theorem flag138_2 : EqualList 3 4 4 t138 := restrict flag138_3 (by decide) (by decide) (by decide)
theorem flag138_4 : ¬ EqualList 3 3 5 t138 := rejected (x := (1, 1, 4)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag138_5 : ¬ EqualList 4 3 5 t138 := rejected (x := (1, 1, 4)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag138_6 : ¬ EqualList 3 4 5 t138 := rejected (x := (1, 1, 4)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag138_7 : ¬ EqualList 4 4 5 t138 := rejected (x := (1, 1, 4)) (y := (0, 1, 1)) (by decide +kernel)

def t139 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 2, 0), (1, 0, 1), (2, 0, 1)]
theorem rows139 : t139.Nodup ∧ t139.length = 8 ∧
    (∀ r ∈ t139, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 4) := by decide +kernel
theorem flag139_3 : EqualList 4 4 4 t139 := certified (by decide +kernel)
theorem flag139_4 : EqualList 3 3 5 t139 := certified (by decide +kernel)
theorem flag139_0 : EqualList 3 3 4 t139 := restrict flag139_3 (by decide) (by decide) (by decide)
theorem flag139_1 : EqualList 4 3 4 t139 := restrict flag139_3 (by decide) (by decide) (by decide)
theorem flag139_2 : EqualList 3 4 4 t139 := restrict flag139_3 (by decide) (by decide) (by decide)
theorem flag139_5 : ¬ EqualList 4 3 5 t139 := rejected (x := (3, 1, 4)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag139_6 : ¬ EqualList 3 4 5 t139 := rejected (x := (1, 3, 4)) (y := (1, 0, 0)) (by decide +kernel)
theorem flag139_7 : ¬ EqualList 4 4 5 t139 := rejected (x := (1, 3, 4)) (y := (1, 0, 0)) (by decide +kernel)

def t140 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 2, 0), (1, 0, 1), (2, 0, 2)]
theorem rows140 : t140.Nodup ∧ t140.length = 8 ∧
    (∀ r ∈ t140, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 4) := by decide +kernel
theorem flag140_3 : EqualList 4 4 4 t140 := certified (by decide +kernel)
theorem flag140_0 : EqualList 3 3 4 t140 := restrict flag140_3 (by decide) (by decide) (by decide)
theorem flag140_1 : EqualList 4 3 4 t140 := restrict flag140_3 (by decide) (by decide) (by decide)
theorem flag140_2 : EqualList 3 4 4 t140 := restrict flag140_3 (by decide) (by decide) (by decide)
theorem flag140_4 : ¬ EqualList 3 3 5 t140 := rejected (x := (1, 1, 4)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag140_5 : ¬ EqualList 4 3 5 t140 := rejected (x := (1, 1, 4)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag140_6 : ¬ EqualList 3 4 5 t140 := rejected (x := (1, 1, 4)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag140_7 : ¬ EqualList 4 4 5 t140 := rejected (x := (1, 1, 4)) (y := (0, 1, 2)) (by decide +kernel)
end Hamming.Flags
