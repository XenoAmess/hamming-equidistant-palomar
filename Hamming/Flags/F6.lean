module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t61 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 2), (1, 0, 0), (2, 0, 1)]
theorem rows61 : t61.Nodup ∧ t61.length = 7 ∧
    (∀ r ∈ t61, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag61_1 : EqualList 4 3 3 t61 := certified (by decide +kernel)
theorem flag61_0 : EqualList 3 3 3 t61 := restrict flag61_1 (by decide) (by decide) (by decide)
theorem flag61_2 : ¬ EqualList 3 4 3 t61 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag61_3 : ¬ EqualList 4 4 3 t61 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag61_4 : ¬ EqualList 3 3 4 t61 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag61_5 : ¬ EqualList 4 3 4 t61 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag61_6 : ¬ EqualList 3 4 4 t61 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag61_7 : ¬ EqualList 4 4 4 t61 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t62 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 2), (1, 0, 0), (2, 0, 2)]
theorem rows62 : t62.Nodup ∧ t62.length = 7 ∧
    (∀ r ∈ t62, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag62_1 : EqualList 4 3 3 t62 := certified (by decide +kernel)
theorem flag62_0 : EqualList 3 3 3 t62 := restrict flag62_1 (by decide) (by decide) (by decide)
theorem flag62_2 : ¬ EqualList 3 4 3 t62 := rejected (x := (1, 2, 2)) (y := (0, 3, 1)) (by decide +kernel)
theorem flag62_3 : ¬ EqualList 4 4 3 t62 := rejected (x := (1, 2, 2)) (y := (0, 3, 1)) (by decide +kernel)
theorem flag62_4 : ¬ EqualList 3 3 4 t62 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag62_5 : ¬ EqualList 4 3 4 t62 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag62_6 : ¬ EqualList 3 4 4 t62 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag62_7 : ¬ EqualList 4 4 4 t62 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)

def t63 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 2), (1, 0, 0), (2, 1, 1)]
theorem rows63 : t63.Nodup ∧ t63.length = 7 ∧
    (∀ r ∈ t63, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag63_1 : EqualList 4 3 3 t63 := certified (by decide +kernel)
theorem flag63_0 : EqualList 3 3 3 t63 := restrict flag63_1 (by decide) (by decide) (by decide)
theorem flag63_2 : ¬ EqualList 3 4 3 t63 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag63_3 : ¬ EqualList 4 4 3 t63 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag63_4 : ¬ EqualList 3 3 4 t63 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag63_5 : ¬ EqualList 4 3 4 t63 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag63_6 : ¬ EqualList 3 4 4 t63 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag63_7 : ¬ EqualList 4 4 4 t63 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t64 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 2), (1, 0, 0), (2, 1, 2)]
theorem rows64 : t64.Nodup ∧ t64.length = 7 ∧
    (∀ r ∈ t64, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag64_1 : EqualList 4 3 3 t64 := certified (by decide +kernel)
theorem flag64_0 : EqualList 3 3 3 t64 := restrict flag64_1 (by decide) (by decide) (by decide)
theorem flag64_2 : ¬ EqualList 3 4 3 t64 := rejected (x := (1, 2, 2)) (y := (0, 3, 1)) (by decide +kernel)
theorem flag64_3 : ¬ EqualList 4 4 3 t64 := rejected (x := (1, 2, 2)) (y := (0, 3, 1)) (by decide +kernel)
theorem flag64_4 : ¬ EqualList 3 3 4 t64 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag64_5 : ¬ EqualList 4 3 4 t64 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag64_6 : ¬ EqualList 3 4 4 t64 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag64_7 : ¬ EqualList 4 4 4 t64 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t65 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 2), (1, 0, 0), (2, 2, 2)]
theorem rows65 : t65.Nodup ∧ t65.length = 7 ∧
    (∀ r ∈ t65, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag65_1 : EqualList 4 3 3 t65 := certified (by decide +kernel)
theorem flag65_0 : EqualList 3 3 3 t65 := restrict flag65_1 (by decide) (by decide) (by decide)
theorem flag65_2 : ¬ EqualList 3 4 3 t65 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag65_3 : ¬ EqualList 4 4 3 t65 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag65_4 : ¬ EqualList 3 3 4 t65 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag65_5 : ¬ EqualList 4 3 4 t65 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag65_6 : ¬ EqualList 3 4 4 t65 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag65_7 : ¬ EqualList 4 4 4 t65 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t66 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 2), (1, 0, 2), (2, 0, 2)]
theorem rows66 : t66.Nodup ∧ t66.length = 7 ∧
    (∀ r ∈ t66, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag66_1 : EqualList 4 3 3 t66 := certified (by decide +kernel)
theorem flag66_0 : EqualList 3 3 3 t66 := restrict flag66_1 (by decide) (by decide) (by decide)
theorem flag66_2 : ¬ EqualList 3 4 3 t66 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag66_3 : ¬ EqualList 4 4 3 t66 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag66_4 : ¬ EqualList 3 3 4 t66 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag66_5 : ¬ EqualList 4 3 4 t66 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag66_6 : ¬ EqualList 3 4 4 t66 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag66_7 : ¬ EqualList 4 4 4 t66 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)

def t67 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 2), (1, 0, 2), (2, 1, 2)]
theorem rows67 : t67.Nodup ∧ t67.length = 7 ∧
    (∀ r ∈ t67, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag67_1 : EqualList 4 3 3 t67 := certified (by decide +kernel)
theorem flag67_0 : EqualList 3 3 3 t67 := restrict flag67_1 (by decide) (by decide) (by decide)
theorem flag67_2 : ¬ EqualList 3 4 3 t67 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag67_3 : ¬ EqualList 4 4 3 t67 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag67_4 : ¬ EqualList 3 3 4 t67 := rejected (x := (1, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag67_5 : ¬ EqualList 4 3 4 t67 := rejected (x := (1, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag67_6 : ¬ EqualList 3 4 4 t67 := rejected (x := (1, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag67_7 : ¬ EqualList 4 4 4 t67 := rejected (x := (1, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t68 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 2), (1, 0, 2), (2, 2, 0)]
theorem rows68 : t68.Nodup ∧ t68.length = 7 ∧
    (∀ r ∈ t68, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag68_1 : EqualList 4 3 3 t68 := certified (by decide +kernel)
theorem flag68_0 : EqualList 3 3 3 t68 := restrict flag68_1 (by decide) (by decide) (by decide)
theorem flag68_2 : ¬ EqualList 3 4 3 t68 := rejected (x := (1, 2, 2)) (y := (0, 3, 1)) (by decide +kernel)
theorem flag68_3 : ¬ EqualList 4 4 3 t68 := rejected (x := (1, 2, 2)) (y := (0, 3, 1)) (by decide +kernel)
theorem flag68_4 : ¬ EqualList 3 3 4 t68 := rejected (x := (1, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag68_5 : ¬ EqualList 4 3 4 t68 := rejected (x := (1, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag68_6 : ¬ EqualList 3 4 4 t68 := rejected (x := (1, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag68_7 : ¬ EqualList 4 4 4 t68 := rejected (x := (1, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t69 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 2), (1, 0, 2), (2, 2, 2)]
theorem rows69 : t69.Nodup ∧ t69.length = 7 ∧
    (∀ r ∈ t69, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag69_1 : EqualList 4 3 3 t69 := certified (by decide +kernel)
theorem flag69_0 : EqualList 3 3 3 t69 := restrict flag69_1 (by decide) (by decide) (by decide)
theorem flag69_2 : ¬ EqualList 3 4 3 t69 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag69_3 : ¬ EqualList 4 4 3 t69 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag69_4 : ¬ EqualList 3 3 4 t69 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag69_5 : ¬ EqualList 4 3 4 t69 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag69_6 : ¬ EqualList 3 4 4 t69 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag69_7 : ¬ EqualList 4 4 4 t69 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)

def t70 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 2), (1, 2, 2), (2, 2, 2)]
theorem rows70 : t70.Nodup ∧ t70.length = 7 ∧
    (∀ r ∈ t70, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag70_1 : EqualList 4 3 3 t70 := certified (by decide +kernel)
theorem flag70_0 : EqualList 3 3 3 t70 := restrict flag70_1 (by decide) (by decide) (by decide)
theorem flag70_2 : ¬ EqualList 3 4 3 t70 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag70_3 : ¬ EqualList 4 4 3 t70 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag70_4 : ¬ EqualList 3 3 4 t70 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag70_5 : ¬ EqualList 4 3 4 t70 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag70_6 : ¬ EqualList 3 4 4 t70 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag70_7 : ¬ EqualList 4 4 4 t70 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
end Hamming.Flags
