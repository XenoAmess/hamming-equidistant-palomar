module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t41 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 0, 1), (1, 1, 0), (2, 2, 2)]
theorem rows41 : t41.Nodup ∧ t41.length = 7 ∧
    (∀ r ∈ t41, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag41_0 : EqualList 3 3 3 t41 := certified (by decide +kernel)
theorem flag41_1 : ¬ EqualList 4 3 3 t41 := rejected (x := (3, 0, 0)) (y := (2, 1, 0)) (by decide +kernel)
theorem flag41_2 : ¬ EqualList 3 4 3 t41 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag41_3 : ¬ EqualList 4 4 3 t41 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag41_4 : ¬ EqualList 3 3 4 t41 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag41_5 : ¬ EqualList 4 3 4 t41 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag41_6 : ¬ EqualList 3 4 4 t41 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag41_7 : ¬ EqualList 4 4 4 t41 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)

def t42 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 0, 1), (1, 1, 2), (2, 2, 0)]
theorem rows42 : t42.Nodup ∧ t42.length = 7 ∧
    (∀ r ∈ t42, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag42_0 : EqualList 3 3 3 t42 := certified (by decide +kernel)
theorem flag42_1 : ¬ EqualList 4 3 3 t42 := rejected (x := (3, 0, 0)) (y := (2, 1, 0)) (by decide +kernel)
theorem flag42_2 : ¬ EqualList 3 4 3 t42 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag42_3 : ¬ EqualList 4 4 3 t42 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag42_4 : ¬ EqualList 3 3 4 t42 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag42_5 : ¬ EqualList 4 3 4 t42 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag42_6 : ¬ EqualList 3 4 4 t42 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag42_7 : ¬ EqualList 4 4 4 t42 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)

def t43 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 0, 1), (1, 1, 2), (2, 2, 2)]
theorem rows43 : t43.Nodup ∧ t43.length = 7 ∧
    (∀ r ∈ t43, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag43_0 : EqualList 3 3 3 t43 := certified (by decide +kernel)
theorem flag43_1 : ¬ EqualList 4 3 3 t43 := rejected (x := (3, 0, 0)) (y := (2, 1, 0)) (by decide +kernel)
theorem flag43_2 : ¬ EqualList 3 4 3 t43 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag43_3 : ¬ EqualList 4 4 3 t43 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag43_4 : ¬ EqualList 3 3 4 t43 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag43_5 : ¬ EqualList 4 3 4 t43 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag43_6 : ¬ EqualList 3 4 4 t43 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag43_7 : ¬ EqualList 4 4 4 t43 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)

def t44 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 1, 0), (1, 2, 0), (2, 1, 1)]
theorem rows44 : t44.Nodup ∧ t44.length = 7 ∧
    (∀ r ∈ t44, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag44_2 : EqualList 3 4 3 t44 := certified (by decide +kernel)
theorem flag44_0 : EqualList 3 3 3 t44 := restrict flag44_2 (by decide) (by decide) (by decide)
theorem flag44_1 : ¬ EqualList 4 3 3 t44 := rejected (x := (3, 0, 1)) (y := (1, 1, 1)) (by decide +kernel)
theorem flag44_3 : ¬ EqualList 4 4 3 t44 := rejected (x := (3, 0, 1)) (y := (1, 1, 1)) (by decide +kernel)
theorem flag44_4 : ¬ EqualList 3 3 4 t44 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag44_5 : ¬ EqualList 4 3 4 t44 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag44_6 : ¬ EqualList 3 4 4 t44 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag44_7 : ¬ EqualList 4 4 4 t44 := rejected (x := (1, 1, 3)) (y := (0, 1, 1)) (by decide +kernel)

def t45 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 1, 0), (1, 2, 1), (2, 1, 0)]
theorem rows45 : t45.Nodup ∧ t45.length = 7 ∧
    (∀ r ∈ t45, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag45_2 : EqualList 3 4 3 t45 := certified (by decide +kernel)
theorem flag45_0 : EqualList 3 3 3 t45 := restrict flag45_2 (by decide) (by decide) (by decide)
theorem flag45_1 : ¬ EqualList 4 3 3 t45 := rejected (x := (3, 0, 1)) (y := (1, 1, 1)) (by decide +kernel)
theorem flag45_3 : ¬ EqualList 4 4 3 t45 := rejected (x := (3, 0, 1)) (y := (1, 1, 1)) (by decide +kernel)
theorem flag45_4 : ¬ EqualList 3 3 4 t45 := rejected (x := (1, 1, 3)) (y := (1, 0, 1)) (by decide +kernel)
theorem flag45_5 : ¬ EqualList 4 3 4 t45 := rejected (x := (1, 1, 3)) (y := (1, 0, 1)) (by decide +kernel)
theorem flag45_6 : ¬ EqualList 3 4 4 t45 := rejected (x := (1, 1, 3)) (y := (1, 0, 1)) (by decide +kernel)
theorem flag45_7 : ¬ EqualList 4 4 4 t45 := rejected (x := (1, 1, 3)) (y := (1, 0, 1)) (by decide +kernel)

def t46 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 1, 0), (1, 2, 1), (2, 1, 1)]
theorem rows46 : t46.Nodup ∧ t46.length = 7 ∧
    (∀ r ∈ t46, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag46_2 : EqualList 3 4 3 t46 := certified (by decide +kernel)
theorem flag46_4 : EqualList 3 3 4 t46 := certified (by decide +kernel)
theorem flag46_0 : EqualList 3 3 3 t46 := restrict flag46_2 (by decide) (by decide) (by decide)
theorem flag46_1 : ¬ EqualList 4 3 3 t46 := rejected (x := (3, 0, 1)) (y := (1, 1, 1)) (by decide +kernel)
theorem flag46_3 : ¬ EqualList 4 4 3 t46 := rejected (x := (3, 0, 1)) (y := (1, 1, 1)) (by decide +kernel)
theorem flag46_5 : ¬ EqualList 4 3 4 t46 := rejected (x := (3, 0, 0)) (y := (2, 2, 3)) (by decide +kernel)
theorem flag46_6 : ¬ EqualList 3 4 4 t46 := rejected (x := (1, 1, 3)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag46_7 : ¬ EqualList 4 4 4 t46 := rejected (x := (1, 1, 3)) (y := (0, 3, 0)) (by decide +kernel)

def t47 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 1, 0), (1, 2, 1), (2, 1, 2)]
theorem rows47 : t47.Nodup ∧ t47.length = 7 ∧
    (∀ r ∈ t47, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag47_2 : EqualList 3 4 3 t47 := certified (by decide +kernel)
theorem flag47_0 : EqualList 3 3 3 t47 := restrict flag47_2 (by decide) (by decide) (by decide)
theorem flag47_1 : ¬ EqualList 4 3 3 t47 := rejected (x := (3, 0, 1)) (y := (1, 1, 1)) (by decide +kernel)
theorem flag47_3 : ¬ EqualList 4 4 3 t47 := rejected (x := (3, 0, 1)) (y := (1, 1, 1)) (by decide +kernel)
theorem flag47_4 : ¬ EqualList 3 3 4 t47 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag47_5 : ¬ EqualList 4 3 4 t47 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag47_6 : ¬ EqualList 3 4 4 t47 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag47_7 : ¬ EqualList 4 4 4 t47 := rejected (x := (1, 1, 3)) (y := (0, 1, 2)) (by decide +kernel)

def t48 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 1, 1), (1, 2, 0), (2, 1, 0)]
theorem rows48 : t48.Nodup ∧ t48.length = 7 ∧
    (∀ r ∈ t48, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag48_2 : EqualList 3 4 3 t48 := certified (by decide +kernel)
theorem flag48_0 : EqualList 3 3 3 t48 := restrict flag48_2 (by decide) (by decide) (by decide)
theorem flag48_1 : ¬ EqualList 4 3 3 t48 := rejected (x := (3, 0, 0)) (y := (1, 1, 0)) (by decide +kernel)
theorem flag48_3 : ¬ EqualList 4 4 3 t48 := rejected (x := (3, 0, 0)) (y := (1, 1, 0)) (by decide +kernel)
theorem flag48_4 : ¬ EqualList 3 3 4 t48 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag48_5 : ¬ EqualList 4 3 4 t48 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag48_6 : ¬ EqualList 3 4 4 t48 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag48_7 : ¬ EqualList 4 4 4 t48 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)

def t49 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 1, 1), (1, 2, 0), (2, 1, 1)]
theorem rows49 : t49.Nodup ∧ t49.length = 7 ∧
    (∀ r ∈ t49, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag49_2 : EqualList 3 4 3 t49 := certified (by decide +kernel)
theorem flag49_0 : EqualList 3 3 3 t49 := restrict flag49_2 (by decide) (by decide) (by decide)
theorem flag49_1 : ¬ EqualList 4 3 3 t49 := rejected (x := (3, 0, 0)) (y := (1, 1, 0)) (by decide +kernel)
theorem flag49_3 : ¬ EqualList 4 4 3 t49 := rejected (x := (3, 0, 0)) (y := (1, 1, 0)) (by decide +kernel)
theorem flag49_4 : ¬ EqualList 3 3 4 t49 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag49_5 : ¬ EqualList 4 3 4 t49 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag49_6 : ¬ EqualList 3 4 4 t49 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag49_7 : ¬ EqualList 4 4 4 t49 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)

def t50 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 1, 1), (1, 2, 0), (2, 1, 2)]
theorem rows50 : t50.Nodup ∧ t50.length = 7 ∧
    (∀ r ∈ t50, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag50_2 : EqualList 3 4 3 t50 := certified (by decide +kernel)
theorem flag50_0 : EqualList 3 3 3 t50 := restrict flag50_2 (by decide) (by decide) (by decide)
theorem flag50_1 : ¬ EqualList 4 3 3 t50 := rejected (x := (3, 0, 0)) (y := (1, 1, 0)) (by decide +kernel)
theorem flag50_3 : ¬ EqualList 4 4 3 t50 := rejected (x := (3, 0, 0)) (y := (1, 1, 0)) (by decide +kernel)
theorem flag50_4 : ¬ EqualList 3 3 4 t50 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag50_5 : ¬ EqualList 4 3 4 t50 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag50_6 : ¬ EqualList 3 4 4 t50 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag50_7 : ¬ EqualList 4 4 4 t50 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
end Hamming.Flags
