module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t91 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 2, 2), (1, 1, 1), (1, 1, 2), (2, 0, 0)]
theorem rows91 : t91.Nodup ∧ t91.length = 7 ∧
    (∀ r ∈ t91, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag91_0 : EqualList 3 3 3 t91 := certified (by decide +kernel)
theorem flag91_1 : ¬ EqualList 4 3 3 t91 := rejected (x := (3, 0, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag91_2 : ¬ EqualList 3 4 3 t91 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag91_3 : ¬ EqualList 4 4 3 t91 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag91_4 : ¬ EqualList 3 3 4 t91 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag91_5 : ¬ EqualList 4 3 4 t91 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag91_6 : ¬ EqualList 3 4 4 t91 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag91_7 : ¬ EqualList 4 4 4 t91 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t92 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 2, 2), (1, 1, 1), (1, 1, 2), (2, 1, 2)]
theorem rows92 : t92.Nodup ∧ t92.length = 7 ∧
    (∀ r ∈ t92, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag92_0 : EqualList 3 3 3 t92 := certified (by decide +kernel)
theorem flag92_1 : ¬ EqualList 4 3 3 t92 := rejected (x := (3, 0, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag92_2 : ¬ EqualList 3 4 3 t92 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag92_3 : ¬ EqualList 4 4 3 t92 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag92_4 : ¬ EqualList 3 3 4 t92 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag92_5 : ¬ EqualList 4 3 4 t92 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag92_6 : ¬ EqualList 3 4 4 t92 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag92_7 : ¬ EqualList 4 4 4 t92 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t93 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 2, 2), (1, 1, 1), (1, 1, 2), (2, 2, 1)]
theorem rows93 : t93.Nodup ∧ t93.length = 7 ∧
    (∀ r ∈ t93, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag93_0 : EqualList 3 3 3 t93 := certified (by decide +kernel)
theorem flag93_1 : ¬ EqualList 4 3 3 t93 := rejected (x := (3, 0, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag93_2 : ¬ EqualList 3 4 3 t93 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag93_3 : ¬ EqualList 4 4 3 t93 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag93_4 : ¬ EqualList 3 3 4 t93 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag93_5 : ¬ EqualList 4 3 4 t93 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag93_6 : ¬ EqualList 3 4 4 t93 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag93_7 : ¬ EqualList 4 4 4 t93 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)

def t94 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 2, 2), (1, 1, 1), (1, 2, 2), (2, 0, 1)]
theorem rows94 : t94.Nodup ∧ t94.length = 7 ∧
    (∀ r ∈ t94, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag94_0 : EqualList 3 3 3 t94 := certified (by decide +kernel)
theorem flag94_1 : ¬ EqualList 4 3 3 t94 := rejected (x := (3, 0, 1)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag94_2 : ¬ EqualList 3 4 3 t94 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag94_3 : ¬ EqualList 4 4 3 t94 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag94_4 : ¬ EqualList 3 3 4 t94 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag94_5 : ¬ EqualList 4 3 4 t94 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag94_6 : ¬ EqualList 3 4 4 t94 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag94_7 : ¬ EqualList 4 4 4 t94 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t95 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 1, 1), (1, 1, 2), (2, 2, 1)]
theorem rows95 : t95.Nodup ∧ t95.length = 7 ∧
    (∀ r ∈ t95, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag95_4 : EqualList 3 3 4 t95 := certified (by decide +kernel)
theorem flag95_0 : EqualList 3 3 3 t95 := restrict flag95_4 (by decide) (by decide) (by decide)
theorem flag95_1 : ¬ EqualList 4 3 3 t95 := rejected (x := (3, 0, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag95_2 : ¬ EqualList 3 4 3 t95 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag95_3 : ¬ EqualList 4 4 3 t95 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag95_5 : ¬ EqualList 4 3 4 t95 := rejected (x := (3, 0, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag95_6 : ¬ EqualList 3 4 4 t95 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag95_7 : ¬ EqualList 4 4 4 t95 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)

def t96 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 1, 1), (1, 2, 2), (2, 1, 2)]
theorem rows96 : t96.Nodup ∧ t96.length = 7 ∧
    (∀ r ∈ t96, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag96_1 : EqualList 4 3 3 t96 := certified (by decide +kernel)
theorem flag96_2 : EqualList 3 4 3 t96 := certified (by decide +kernel)
theorem flag96_0 : EqualList 3 3 3 t96 := restrict flag96_1 (by decide) (by decide) (by decide)
theorem flag96_3 : ¬ EqualList 4 4 3 t96 := rejected (x := (3, 0, 0)) (y := (1, 3, 2)) (by decide +kernel)
theorem flag96_4 : ¬ EqualList 3 3 4 t96 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag96_5 : ¬ EqualList 4 3 4 t96 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag96_6 : ¬ EqualList 3 4 4 t96 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag96_7 : ¬ EqualList 4 4 4 t96 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t97 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 1, 1), (1, 2, 2), (2, 2, 2)]
theorem rows97 : t97.Nodup ∧ t97.length = 7 ∧
    (∀ r ∈ t97, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag97_1 : EqualList 4 3 3 t97 := certified (by decide +kernel)
theorem flag97_0 : EqualList 3 3 3 t97 := restrict flag97_1 (by decide) (by decide) (by decide)
theorem flag97_2 : ¬ EqualList 3 4 3 t97 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag97_3 : ¬ EqualList 4 4 3 t97 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag97_4 : ¬ EqualList 3 3 4 t97 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag97_5 : ¬ EqualList 4 3 4 t97 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag97_6 : ¬ EqualList 3 4 4 t97 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag97_7 : ¬ EqualList 4 4 4 t97 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t98 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 2, 2)]
theorem rows98 : t98.Nodup ∧ t98.length = 7 ∧
    (∀ r ∈ t98, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag98_0 : EqualList 3 3 3 t98 := certified (by decide +kernel)
theorem flag98_1 : ¬ EqualList 4 3 3 t98 := rejected (x := (3, 0, 0)) (y := (2, 0, 1)) (by decide +kernel)
theorem flag98_2 : ¬ EqualList 3 4 3 t98 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag98_3 : ¬ EqualList 4 4 3 t98 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag98_4 : ¬ EqualList 3 3 4 t98 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag98_5 : ¬ EqualList 4 3 4 t98 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag98_6 : ¬ EqualList 3 4 4 t98 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag98_7 : ¬ EqualList 4 4 4 t98 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t99 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 1), (1, 1, 2), (1, 2, 0), (2, 1, 1)]
theorem rows99 : t99.Nodup ∧ t99.length = 7 ∧
    (∀ r ∈ t99, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag99_1 : EqualList 4 3 3 t99 := certified (by decide +kernel)
theorem flag99_2 : EqualList 3 4 3 t99 := certified (by decide +kernel)
theorem flag99_0 : EqualList 3 3 3 t99 := restrict flag99_1 (by decide) (by decide) (by decide)
theorem flag99_3 : ¬ EqualList 4 4 3 t99 := rejected (x := (3, 0, 0)) (y := (2, 3, 2)) (by decide +kernel)
theorem flag99_4 : ¬ EqualList 3 3 4 t99 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag99_5 : ¬ EqualList 4 3 4 t99 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag99_6 : ¬ EqualList 3 4 4 t99 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag99_7 : ¬ EqualList 4 4 4 t99 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)

def t100 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 1), (1, 1, 2), (1, 2, 0), (2, 1, 2)]
theorem rows100 : t100.Nodup ∧ t100.length = 7 ∧
    (∀ r ∈ t100, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag100_1 : EqualList 4 3 3 t100 := certified (by decide +kernel)
theorem flag100_0 : EqualList 3 3 3 t100 := restrict flag100_1 (by decide) (by decide) (by decide)
theorem flag100_2 : ¬ EqualList 3 4 3 t100 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag100_3 : ¬ EqualList 4 4 3 t100 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag100_4 : ¬ EqualList 3 3 4 t100 := rejected (x := (1, 0, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag100_5 : ¬ EqualList 4 3 4 t100 := rejected (x := (1, 0, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag100_6 : ¬ EqualList 3 4 4 t100 := rejected (x := (1, 0, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag100_7 : ¬ EqualList 4 4 4 t100 := rejected (x := (1, 0, 2)) (y := (0, 0, 3)) (by decide +kernel)
end Hamming.Flags
