module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t201 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 2, 2), (2, 1, 0), (2, 3, 3), (3, 4, 4), (4, 5, 5), (5, 6, 6)]
theorem rows201 : t201.Nodup ∧ t201.length = 9 ∧
    (∀ r ∈ t201, r.1 < 6 ∧ r.2.1 < 7 ∧ r.2.2 < 7) := by decide +kernel
theorem flag201_7 : EqualList 7 8 8 t201 := certified (by decide +kernel)
theorem flag201_0 : EqualList 6 7 7 t201 := restrict flag201_7 (by decide) (by decide) (by decide)
theorem flag201_1 : EqualList 7 7 7 t201 := restrict flag201_7 (by decide) (by decide) (by decide)
theorem flag201_2 : EqualList 6 8 7 t201 := restrict flag201_7 (by decide) (by decide) (by decide)
theorem flag201_3 : EqualList 7 8 7 t201 := restrict flag201_7 (by decide) (by decide) (by decide)
theorem flag201_4 : EqualList 6 7 8 t201 := restrict flag201_7 (by decide) (by decide) (by decide)
theorem flag201_5 : EqualList 7 7 8 t201 := restrict flag201_7 (by decide) (by decide) (by decide)
theorem flag201_6 : EqualList 6 8 8 t201 := restrict flag201_7 (by decide) (by decide) (by decide)

def t202 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 2, 2), (2, 1, 2), (2, 2, 3), (3, 3, 4), (4, 4, 5), (5, 5, 6)]
theorem rows202 : t202.Nodup ∧ t202.length = 9 ∧
    (∀ r ∈ t202, r.1 < 6 ∧ r.2.1 < 6 ∧ r.2.2 < 7) := by decide +kernel
theorem flag202_7 : EqualList 7 7 8 t202 := certified (by decide +kernel)
theorem flag202_0 : EqualList 6 6 7 t202 := restrict flag202_7 (by decide) (by decide) (by decide)
theorem flag202_1 : EqualList 7 6 7 t202 := restrict flag202_7 (by decide) (by decide) (by decide)
theorem flag202_2 : EqualList 6 7 7 t202 := restrict flag202_7 (by decide) (by decide) (by decide)
theorem flag202_3 : EqualList 7 7 7 t202 := restrict flag202_7 (by decide) (by decide) (by decide)
theorem flag202_4 : EqualList 6 6 8 t202 := restrict flag202_7 (by decide) (by decide) (by decide)
theorem flag202_5 : EqualList 7 6 8 t202 := restrict flag202_7 (by decide) (by decide) (by decide)
theorem flag202_6 : EqualList 6 7 8 t202 := restrict flag202_7 (by decide) (by decide) (by decide)

def t203 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 2, 2), (2, 1, 2), (2, 3, 3), (3, 4, 4), (4, 5, 5), (5, 6, 6)]
theorem rows203 : t203.Nodup ∧ t203.length = 9 ∧
    (∀ r ∈ t203, r.1 < 6 ∧ r.2.1 < 7 ∧ r.2.2 < 7) := by decide +kernel
theorem flag203_7 : EqualList 7 8 8 t203 := certified (by decide +kernel)
theorem flag203_0 : EqualList 6 7 7 t203 := restrict flag203_7 (by decide) (by decide) (by decide)
theorem flag203_1 : EqualList 7 7 7 t203 := restrict flag203_7 (by decide) (by decide) (by decide)
theorem flag203_2 : EqualList 6 8 7 t203 := restrict flag203_7 (by decide) (by decide) (by decide)
theorem flag203_3 : EqualList 7 8 7 t203 := restrict flag203_7 (by decide) (by decide) (by decide)
theorem flag203_4 : EqualList 6 7 8 t203 := restrict flag203_7 (by decide) (by decide) (by decide)
theorem flag203_5 : EqualList 7 7 8 t203 := restrict flag203_7 (by decide) (by decide) (by decide)
theorem flag203_6 : EqualList 6 8 8 t203 := restrict flag203_7 (by decide) (by decide) (by decide)

def t204 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 2, 2), (2, 1, 3), (2, 2, 1), (3, 3, 4), (4, 4, 5), (5, 5, 6)]
theorem rows204 : t204.Nodup ∧ t204.length = 9 ∧
    (∀ r ∈ t204, r.1 < 6 ∧ r.2.1 < 6 ∧ r.2.2 < 7) := by decide +kernel
theorem flag204_7 : EqualList 7 7 8 t204 := certified (by decide +kernel)
theorem flag204_0 : EqualList 6 6 7 t204 := restrict flag204_7 (by decide) (by decide) (by decide)
theorem flag204_1 : EqualList 7 6 7 t204 := restrict flag204_7 (by decide) (by decide) (by decide)
theorem flag204_2 : EqualList 6 7 7 t204 := restrict flag204_7 (by decide) (by decide) (by decide)
theorem flag204_3 : EqualList 7 7 7 t204 := restrict flag204_7 (by decide) (by decide) (by decide)
theorem flag204_4 : EqualList 6 6 8 t204 := restrict flag204_7 (by decide) (by decide) (by decide)
theorem flag204_5 : EqualList 7 6 8 t204 := restrict flag204_7 (by decide) (by decide) (by decide)
theorem flag204_6 : EqualList 6 7 8 t204 := restrict flag204_7 (by decide) (by decide) (by decide)

def t205 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 2, 2), (2, 1, 3), (2, 2, 4), (3, 3, 5), (4, 4, 6), (5, 5, 7)]
theorem rows205 : t205.Nodup ∧ t205.length = 9 ∧
    (∀ r ∈ t205, r.1 < 6 ∧ r.2.1 < 6 ∧ r.2.2 < 8) := by decide +kernel
theorem flag205_7 : EqualList 7 7 9 t205 := certified (by decide +kernel)
theorem flag205_0 : EqualList 6 6 8 t205 := restrict flag205_7 (by decide) (by decide) (by decide)
theorem flag205_1 : EqualList 7 6 8 t205 := restrict flag205_7 (by decide) (by decide) (by decide)
theorem flag205_2 : EqualList 6 7 8 t205 := restrict flag205_7 (by decide) (by decide) (by decide)
theorem flag205_3 : EqualList 7 7 8 t205 := restrict flag205_7 (by decide) (by decide) (by decide)
theorem flag205_4 : EqualList 6 6 9 t205 := restrict flag205_7 (by decide) (by decide) (by decide)
theorem flag205_5 : EqualList 7 6 9 t205 := restrict flag205_7 (by decide) (by decide) (by decide)
theorem flag205_6 : EqualList 6 7 9 t205 := restrict flag205_7 (by decide) (by decide) (by decide)

def t206 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 2, 2), (2, 1, 3), (2, 3, 4), (3, 4, 5), (4, 5, 6), (5, 6, 7)]
theorem rows206 : t206.Nodup ∧ t206.length = 9 ∧
    (∀ r ∈ t206, r.1 < 6 ∧ r.2.1 < 7 ∧ r.2.2 < 8) := by decide +kernel
theorem flag206_7 : EqualList 7 8 9 t206 := certified (by decide +kernel)
theorem flag206_0 : EqualList 6 7 8 t206 := restrict flag206_7 (by decide) (by decide) (by decide)
theorem flag206_1 : EqualList 7 7 8 t206 := restrict flag206_7 (by decide) (by decide) (by decide)
theorem flag206_2 : EqualList 6 8 8 t206 := restrict flag206_7 (by decide) (by decide) (by decide)
theorem flag206_3 : EqualList 7 8 8 t206 := restrict flag206_7 (by decide) (by decide) (by decide)
theorem flag206_4 : EqualList 6 7 9 t206 := restrict flag206_7 (by decide) (by decide) (by decide)
theorem flag206_5 : EqualList 7 7 9 t206 := restrict flag206_7 (by decide) (by decide) (by decide)
theorem flag206_6 : EqualList 6 8 9 t206 := restrict flag206_7 (by decide) (by decide) (by decide)

def t207 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 2, 2), (2, 3, 3), (2, 4, 4), (3, 5, 5), (4, 6, 6), (5, 7, 7)]
theorem rows207 : t207.Nodup ∧ t207.length = 9 ∧
    (∀ r ∈ t207, r.1 < 6 ∧ r.2.1 < 8 ∧ r.2.2 < 8) := by decide +kernel
theorem flag207_7 : EqualList 7 9 9 t207 := certified (by decide +kernel)
theorem flag207_0 : EqualList 6 8 8 t207 := restrict flag207_7 (by decide) (by decide) (by decide)
theorem flag207_1 : EqualList 7 8 8 t207 := restrict flag207_7 (by decide) (by decide) (by decide)
theorem flag207_2 : EqualList 6 9 8 t207 := restrict flag207_7 (by decide) (by decide) (by decide)
theorem flag207_3 : EqualList 7 9 8 t207 := restrict flag207_7 (by decide) (by decide) (by decide)
theorem flag207_4 : EqualList 6 8 9 t207 := restrict flag207_7 (by decide) (by decide) (by decide)
theorem flag207_5 : EqualList 7 8 9 t207 := restrict flag207_7 (by decide) (by decide) (by decide)
theorem flag207_6 : EqualList 6 9 9 t207 := restrict flag207_7 (by decide) (by decide) (by decide)

def t208 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 2), (1, 2, 0), (2, 1, 3), (2, 3, 1), (3, 4, 4), (4, 5, 5), (5, 6, 6)]
theorem rows208 : t208.Nodup ∧ t208.length = 9 ∧
    (∀ r ∈ t208, r.1 < 6 ∧ r.2.1 < 7 ∧ r.2.2 < 7) := by decide +kernel
theorem flag208_7 : EqualList 7 8 8 t208 := certified (by decide +kernel)
theorem flag208_0 : EqualList 6 7 7 t208 := restrict flag208_7 (by decide) (by decide) (by decide)
theorem flag208_1 : EqualList 7 7 7 t208 := restrict flag208_7 (by decide) (by decide) (by decide)
theorem flag208_2 : EqualList 6 8 7 t208 := restrict flag208_7 (by decide) (by decide) (by decide)
theorem flag208_3 : EqualList 7 8 7 t208 := restrict flag208_7 (by decide) (by decide) (by decide)
theorem flag208_4 : EqualList 6 7 8 t208 := restrict flag208_7 (by decide) (by decide) (by decide)
theorem flag208_5 : EqualList 7 7 8 t208 := restrict flag208_7 (by decide) (by decide) (by decide)
theorem flag208_6 : EqualList 6 8 8 t208 := restrict flag208_7 (by decide) (by decide) (by decide)

def t209 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 2), (1, 2, 0), (2, 1, 3), (2, 3, 4), (3, 4, 5), (4, 5, 6), (5, 6, 7)]
theorem rows209 : t209.Nodup ∧ t209.length = 9 ∧
    (∀ r ∈ t209, r.1 < 6 ∧ r.2.1 < 7 ∧ r.2.2 < 8) := by decide +kernel
theorem flag209_7 : EqualList 7 8 9 t209 := certified (by decide +kernel)
theorem flag209_0 : EqualList 6 7 8 t209 := restrict flag209_7 (by decide) (by decide) (by decide)
theorem flag209_1 : EqualList 7 7 8 t209 := restrict flag209_7 (by decide) (by decide) (by decide)
theorem flag209_2 : EqualList 6 8 8 t209 := restrict flag209_7 (by decide) (by decide) (by decide)
theorem flag209_3 : EqualList 7 8 8 t209 := restrict flag209_7 (by decide) (by decide) (by decide)
theorem flag209_4 : EqualList 6 7 9 t209 := restrict flag209_7 (by decide) (by decide) (by decide)
theorem flag209_5 : EqualList 7 7 9 t209 := restrict flag209_7 (by decide) (by decide) (by decide)
theorem flag209_6 : EqualList 6 8 9 t209 := restrict flag209_7 (by decide) (by decide) (by decide)

def t210 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 2), (1, 2, 3), (2, 0, 4), (2, 3, 5), (3, 4, 6), (4, 5, 7), (5, 6, 8)]
theorem rows210 : t210.Nodup ∧ t210.length = 9 ∧
    (∀ r ∈ t210, r.1 < 6 ∧ r.2.1 < 7 ∧ r.2.2 < 9) := by decide +kernel
theorem flag210_7 : EqualList 7 8 10 t210 := certified (by decide +kernel)
theorem flag210_0 : EqualList 6 7 9 t210 := restrict flag210_7 (by decide) (by decide) (by decide)
theorem flag210_1 : EqualList 7 7 9 t210 := restrict flag210_7 (by decide) (by decide) (by decide)
theorem flag210_2 : EqualList 6 8 9 t210 := restrict flag210_7 (by decide) (by decide) (by decide)
theorem flag210_3 : EqualList 7 8 9 t210 := restrict flag210_7 (by decide) (by decide) (by decide)
theorem flag210_4 : EqualList 6 7 10 t210 := restrict flag210_7 (by decide) (by decide) (by decide)
theorem flag210_5 : EqualList 7 7 10 t210 := restrict flag210_7 (by decide) (by decide) (by decide)
theorem flag210_6 : EqualList 6 8 10 t210 := restrict flag210_7 (by decide) (by decide) (by decide)
end Hamming.Flags
