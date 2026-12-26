module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t71 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 1, 1), (2, 2, 2)]
theorem rows71 : t71.Nodup ∧ t71.length = 7 ∧
    (∀ r ∈ t71, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag71_0 : EqualList 3 3 3 t71 := certified (by decide +kernel)
theorem flag71_1 : ¬ EqualList 4 3 3 t71 := rejected (x := (3, 0, 0)) (y := (2, 0, 1)) (by decide +kernel)
theorem flag71_2 : ¬ EqualList 3 4 3 t71 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag71_3 : ¬ EqualList 4 4 3 t71 := rejected (x := (0, 3, 0)) (y := (0, 2, 1)) (by decide +kernel)
theorem flag71_4 : ¬ EqualList 3 3 4 t71 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag71_5 : ¬ EqualList 4 3 4 t71 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag71_6 : ¬ EqualList 3 4 4 t71 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag71_7 : ¬ EqualList 4 4 4 t71 := rejected (x := (0, 1, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t72 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 1, 2), (2, 2, 0)]
theorem rows72 : t72.Nodup ∧ t72.length = 7 ∧
    (∀ r ∈ t72, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag72_0 : EqualList 3 3 3 t72 := certified (by decide +kernel)
theorem flag72_1 : ¬ EqualList 4 3 3 t72 := rejected (x := (3, 0, 0)) (y := (2, 1, 0)) (by decide +kernel)
theorem flag72_2 : ¬ EqualList 3 4 3 t72 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag72_3 : ¬ EqualList 4 4 3 t72 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag72_4 : ¬ EqualList 3 3 4 t72 := rejected (x := (1, 2, 2)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag72_5 : ¬ EqualList 4 3 4 t72 := rejected (x := (1, 2, 2)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag72_6 : ¬ EqualList 3 4 4 t72 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag72_7 : ¬ EqualList 4 4 4 t72 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)

def t73 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 2), (1, 2, 0), (2, 0, 0)]
theorem rows73 : t73.Nodup ∧ t73.length = 7 ∧
    (∀ r ∈ t73, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag73_0 : EqualList 3 3 3 t73 := certified (by decide +kernel)
theorem flag73_1 : ¬ EqualList 4 3 3 t73 := rejected (x := (3, 0, 1)) (y := (1, 0, 0)) (by decide +kernel)
theorem flag73_2 : ¬ EqualList 3 4 3 t73 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag73_3 : ¬ EqualList 4 4 3 t73 := rejected (x := (1, 2, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag73_4 : ¬ EqualList 3 3 4 t73 := rejected (x := (1, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag73_5 : ¬ EqualList 4 3 4 t73 := rejected (x := (1, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag73_6 : ¬ EqualList 3 4 4 t73 := rejected (x := (1, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag73_7 : ¬ EqualList 4 4 4 t73 := rejected (x := (1, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t74 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 2), (1, 0, 0), (1, 1, 1), (2, 2, 1)]
theorem rows74 : t74.Nodup ∧ t74.length = 7 ∧
    (∀ r ∈ t74, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag74_4 : EqualList 3 3 4 t74 := certified (by decide +kernel)
theorem flag74_0 : EqualList 3 3 3 t74 := restrict flag74_4 (by decide) (by decide) (by decide)
theorem flag74_1 : ¬ EqualList 4 3 3 t74 := rejected (x := (3, 0, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag74_2 : ¬ EqualList 3 4 3 t74 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag74_3 : ¬ EqualList 4 4 3 t74 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag74_5 : ¬ EqualList 4 3 4 t74 := rejected (x := (3, 0, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag74_6 : ¬ EqualList 3 4 4 t74 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag74_7 : ¬ EqualList 4 4 4 t74 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)

def t75 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 2), (1, 0, 0), (1, 2, 2), (2, 0, 2)]
theorem rows75 : t75.Nodup ∧ t75.length = 7 ∧
    (∀ r ∈ t75, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag75_4 : EqualList 3 3 4 t75 := certified (by decide +kernel)
theorem flag75_0 : EqualList 3 3 3 t75 := restrict flag75_4 (by decide) (by decide) (by decide)
theorem flag75_1 : ¬ EqualList 4 3 3 t75 := rejected (x := (3, 0, 0)) (y := (2, 2, 2)) (by decide +kernel)
theorem flag75_2 : ¬ EqualList 3 4 3 t75 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag75_3 : ¬ EqualList 4 4 3 t75 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag75_5 : ¬ EqualList 4 3 4 t75 := rejected (x := (3, 0, 0)) (y := (2, 2, 2)) (by decide +kernel)
theorem flag75_6 : ¬ EqualList 3 4 4 t75 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag75_7 : ¬ EqualList 4 4 4 t75 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)

def t76 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 2), (1, 0, 1), (1, 1, 1), (2, 2, 2)]
theorem rows76 : t76.Nodup ∧ t76.length = 7 ∧
    (∀ r ∈ t76, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag76_0 : EqualList 3 3 3 t76 := certified (by decide +kernel)
theorem flag76_1 : ¬ EqualList 4 3 3 t76 := rejected (x := (3, 0, 0)) (y := (2, 1, 0)) (by decide +kernel)
theorem flag76_2 : ¬ EqualList 3 4 3 t76 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag76_3 : ¬ EqualList 4 4 3 t76 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag76_4 : ¬ EqualList 3 3 4 t76 := rejected (x := (1, 0, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag76_5 : ¬ EqualList 4 3 4 t76 := rejected (x := (1, 0, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag76_6 : ¬ EqualList 3 4 4 t76 := rejected (x := (1, 0, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag76_7 : ¬ EqualList 4 4 4 t76 := rejected (x := (1, 0, 3)) (y := (0, 0, 2)) (by decide +kernel)

def t77 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 2), (1, 0, 1), (1, 1, 2), (2, 2, 0)]
theorem rows77 : t77.Nodup ∧ t77.length = 7 ∧
    (∀ r ∈ t77, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag77_0 : EqualList 3 3 3 t77 := certified (by decide +kernel)
theorem flag77_1 : ¬ EqualList 4 3 3 t77 := rejected (x := (3, 0, 0)) (y := (2, 1, 0)) (by decide +kernel)
theorem flag77_2 : ¬ EqualList 3 4 3 t77 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag77_3 : ¬ EqualList 4 4 3 t77 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag77_4 : ¬ EqualList 3 3 4 t77 := rejected (x := (1, 2, 1)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag77_5 : ¬ EqualList 4 3 4 t77 := rejected (x := (1, 2, 1)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag77_6 : ¬ EqualList 3 4 4 t77 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag77_7 : ¬ EqualList 4 4 4 t77 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)

def t78 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 2), (1, 0, 1), (1, 2, 1), (2, 0, 2)]
theorem rows78 : t78.Nodup ∧ t78.length = 7 ∧
    (∀ r ∈ t78, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag78_0 : EqualList 3 3 3 t78 := certified (by decide +kernel)
theorem flag78_1 : ¬ EqualList 4 3 3 t78 := rejected (x := (3, 0, 0)) (y := (2, 2, 2)) (by decide +kernel)
theorem flag78_2 : ¬ EqualList 3 4 3 t78 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag78_3 : ¬ EqualList 4 4 3 t78 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag78_4 : ¬ EqualList 3 3 4 t78 := rejected (x := (1, 0, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag78_5 : ¬ EqualList 4 3 4 t78 := rejected (x := (1, 0, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag78_6 : ¬ EqualList 3 4 4 t78 := rejected (x := (1, 0, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag78_7 : ¬ EqualList 4 4 4 t78 := rejected (x := (1, 0, 3)) (y := (0, 0, 2)) (by decide +kernel)

def t79 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 2), (1, 0, 2), (1, 2, 1), (2, 0, 0)]
theorem rows79 : t79.Nodup ∧ t79.length = 7 ∧
    (∀ r ∈ t79, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag79_0 : EqualList 3 3 3 t79 := certified (by decide +kernel)
theorem flag79_1 : ¬ EqualList 4 3 3 t79 := rejected (x := (3, 0, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag79_2 : ¬ EqualList 3 4 3 t79 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag79_3 : ¬ EqualList 4 4 3 t79 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag79_4 : ¬ EqualList 3 3 4 t79 := rejected (x := (1, 1, 3)) (y := (1, 0, 1)) (by decide +kernel)
theorem flag79_5 : ¬ EqualList 4 3 4 t79 := rejected (x := (1, 1, 3)) (y := (1, 0, 1)) (by decide +kernel)
theorem flag79_6 : ¬ EqualList 3 4 4 t79 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag79_7 : ¬ EqualList 4 4 4 t79 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)

def t80 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 2), (1, 0, 2), (1, 2, 2), (2, 0, 1)]
theorem rows80 : t80.Nodup ∧ t80.length = 7 ∧
    (∀ r ∈ t80, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag80_0 : EqualList 3 3 3 t80 := certified (by decide +kernel)
theorem flag80_1 : ¬ EqualList 4 3 3 t80 := rejected (x := (3, 0, 1)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag80_2 : ¬ EqualList 3 4 3 t80 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag80_3 : ¬ EqualList 4 4 3 t80 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag80_4 : ¬ EqualList 3 3 4 t80 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag80_5 : ¬ EqualList 4 3 4 t80 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag80_6 : ¬ EqualList 3 4 4 t80 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag80_7 : ¬ EqualList 4 4 4 t80 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
end Hamming.Flags
