module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t81 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 2, 2), (1, 0, 0), (1, 1, 1), (2, 1, 2)]
theorem rows81 : t81.Nodup ∧ t81.length = 7 ∧
    (∀ r ∈ t81, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag81_2 : EqualList 3 4 3 t81 := certified (by decide +kernel)
theorem flag81_0 : EqualList 3 3 3 t81 := restrict flag81_2 (by decide) (by decide) (by decide)
theorem flag81_1 : ¬ EqualList 4 3 3 t81 := rejected (x := (3, 0, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag81_3 : ¬ EqualList 4 4 3 t81 := rejected (x := (3, 0, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag81_4 : ¬ EqualList 3 3 4 t81 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag81_5 : ¬ EqualList 4 3 4 t81 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag81_6 : ¬ EqualList 3 4 4 t81 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag81_7 : ¬ EqualList 4 4 4 t81 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t82 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 2, 2), (1, 0, 1), (1, 1, 1), (2, 1, 0)]
theorem rows82 : t82.Nodup ∧ t82.length = 7 ∧
    (∀ r ∈ t82, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag82_0 : EqualList 3 3 3 t82 := certified (by decide +kernel)
theorem flag82_1 : ¬ EqualList 4 3 3 t82 := rejected (x := (3, 0, 1)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag82_2 : ¬ EqualList 3 4 3 t82 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag82_3 : ¬ EqualList 4 4 3 t82 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag82_4 : ¬ EqualList 3 3 4 t82 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag82_5 : ¬ EqualList 4 3 4 t82 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag82_6 : ¬ EqualList 3 4 4 t82 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag82_7 : ¬ EqualList 4 4 4 t82 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t83 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 2, 2), (1, 0, 1), (1, 1, 1), (2, 2, 2)]
theorem rows83 : t83.Nodup ∧ t83.length = 7 ∧
    (∀ r ∈ t83, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag83_0 : EqualList 3 3 3 t83 := certified (by decide +kernel)
theorem flag83_1 : ¬ EqualList 4 3 3 t83 := rejected (x := (3, 0, 1)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag83_2 : ¬ EqualList 3 4 3 t83 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag83_3 : ¬ EqualList 4 4 3 t83 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag83_4 : ¬ EqualList 3 3 4 t83 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag83_5 : ¬ EqualList 4 3 4 t83 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag83_6 : ¬ EqualList 3 4 4 t83 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag83_7 : ¬ EqualList 4 4 4 t83 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t84 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 2, 2), (1, 0, 1), (1, 1, 2), (2, 0, 2)]
theorem rows84 : t84.Nodup ∧ t84.length = 7 ∧
    (∀ r ∈ t84, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag84_0 : EqualList 3 3 3 t84 := certified (by decide +kernel)
theorem flag84_1 : ¬ EqualList 4 3 3 t84 := rejected (x := (3, 0, 0)) (y := (2, 2, 2)) (by decide +kernel)
theorem flag84_2 : ¬ EqualList 3 4 3 t84 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag84_3 : ¬ EqualList 4 4 3 t84 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag84_4 : ¬ EqualList 3 3 4 t84 := rejected (x := (1, 2, 2)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag84_5 : ¬ EqualList 4 3 4 t84 := rejected (x := (1, 2, 2)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag84_6 : ¬ EqualList 3 4 4 t84 := rejected (x := (1, 2, 2)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag84_7 : ¬ EqualList 4 4 4 t84 := rejected (x := (1, 2, 2)) (y := (0, 1, 3)) (by decide +kernel)

def t85 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 2, 2), (1, 0, 1), (1, 1, 2), (2, 1, 1)]
theorem rows85 : t85.Nodup ∧ t85.length = 7 ∧
    (∀ r ∈ t85, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag85_2 : EqualList 3 4 3 t85 := certified (by decide +kernel)
theorem flag85_0 : EqualList 3 3 3 t85 := restrict flag85_2 (by decide) (by decide) (by decide)
theorem flag85_1 : ¬ EqualList 4 3 3 t85 := rejected (x := (3, 0, 0)) (y := (2, 2, 2)) (by decide +kernel)
theorem flag85_3 : ¬ EqualList 4 4 3 t85 := rejected (x := (3, 0, 0)) (y := (2, 2, 2)) (by decide +kernel)
theorem flag85_4 : ¬ EqualList 3 3 4 t85 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag85_5 : ¬ EqualList 4 3 4 t85 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag85_6 : ¬ EqualList 3 4 4 t85 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag85_7 : ¬ EqualList 4 4 4 t85 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t86 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 2, 2), (1, 0, 1), (1, 1, 2), (2, 2, 0)]
theorem rows86 : t86.Nodup ∧ t86.length = 7 ∧
    (∀ r ∈ t86, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag86_0 : EqualList 3 3 3 t86 := certified (by decide +kernel)
theorem flag86_1 : ¬ EqualList 4 3 3 t86 := rejected (x := (3, 0, 0)) (y := (2, 2, 2)) (by decide +kernel)
theorem flag86_2 : ¬ EqualList 3 4 3 t86 := rejected (x := (1, 3, 0)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag86_3 : ¬ EqualList 4 4 3 t86 := rejected (x := (1, 3, 0)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag86_4 : ¬ EqualList 3 3 4 t86 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag86_5 : ¬ EqualList 4 3 4 t86 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag86_6 : ¬ EqualList 3 4 4 t86 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag86_7 : ¬ EqualList 4 4 4 t86 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)

def t87 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 2, 2), (1, 0, 2), (1, 1, 0), (2, 0, 1)]
theorem rows87 : t87.Nodup ∧ t87.length = 7 ∧
    (∀ r ∈ t87, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag87_0 : EqualList 3 3 3 t87 := certified (by decide +kernel)
theorem flag87_1 : ¬ EqualList 4 3 3 t87 := rejected (x := (3, 0, 1)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag87_2 : ¬ EqualList 3 4 3 t87 := rejected (x := (1, 2, 2)) (y := (0, 3, 1)) (by decide +kernel)
theorem flag87_3 : ¬ EqualList 4 4 3 t87 := rejected (x := (1, 2, 2)) (y := (0, 3, 1)) (by decide +kernel)
theorem flag87_4 : ¬ EqualList 3 3 4 t87 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag87_5 : ¬ EqualList 4 3 4 t87 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag87_6 : ¬ EqualList 3 4 4 t87 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag87_7 : ¬ EqualList 4 4 4 t87 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)

def t88 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 2, 2), (1, 0, 2), (1, 1, 2), (2, 0, 0)]
theorem rows88 : t88.Nodup ∧ t88.length = 7 ∧
    (∀ r ∈ t88, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag88_0 : EqualList 3 3 3 t88 := certified (by decide +kernel)
theorem flag88_1 : ¬ EqualList 4 3 3 t88 := rejected (x := (3, 0, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag88_2 : ¬ EqualList 3 4 3 t88 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag88_3 : ¬ EqualList 4 4 3 t88 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag88_4 : ¬ EqualList 3 3 4 t88 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag88_5 : ¬ EqualList 4 3 4 t88 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag88_6 : ¬ EqualList 3 4 4 t88 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag88_7 : ¬ EqualList 4 4 4 t88 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)

def t89 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 2, 2), (1, 0, 2), (1, 1, 2), (2, 1, 2)]
theorem rows89 : t89.Nodup ∧ t89.length = 7 ∧
    (∀ r ∈ t89, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag89_0 : EqualList 3 3 3 t89 := certified (by decide +kernel)
theorem flag89_1 : ¬ EqualList 4 3 3 t89 := rejected (x := (3, 0, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag89_2 : ¬ EqualList 3 4 3 t89 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag89_3 : ¬ EqualList 4 4 3 t89 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag89_4 : ¬ EqualList 3 3 4 t89 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag89_5 : ¬ EqualList 4 3 4 t89 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag89_6 : ¬ EqualList 3 4 4 t89 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag89_7 : ¬ EqualList 4 4 4 t89 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)

def t90 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 2, 2), (1, 0, 2), (1, 1, 2), (2, 2, 1)]
theorem rows90 : t90.Nodup ∧ t90.length = 7 ∧
    (∀ r ∈ t90, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag90_0 : EqualList 3 3 3 t90 := certified (by decide +kernel)
theorem flag90_1 : ¬ EqualList 4 3 3 t90 := rejected (x := (3, 0, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag90_2 : ¬ EqualList 3 4 3 t90 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag90_3 : ¬ EqualList 4 4 3 t90 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag90_4 : ¬ EqualList 3 3 4 t90 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag90_5 : ¬ EqualList 4 3 4 t90 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag90_6 : ¬ EqualList 3 4 4 t90 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag90_7 : ¬ EqualList 4 4 4 t90 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
end Hamming.Flags
