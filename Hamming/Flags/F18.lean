module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t181 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 2), (0, 2, 2), (1, 0, 0), (1, 0, 2), (1, 1, 0), (2, 0, 2)]
theorem rows181 : t181.Nodup ∧ t181.length = 9 ∧
    (∀ r ∈ t181, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag181_7 : EqualList 4 4 4 t181 := certified (by decide +kernel)
theorem flag181_0 : EqualList 3 3 3 t181 := restrict flag181_7 (by decide) (by decide) (by decide)
theorem flag181_1 : EqualList 4 3 3 t181 := restrict flag181_7 (by decide) (by decide) (by decide)
theorem flag181_2 : EqualList 3 4 3 t181 := restrict flag181_7 (by decide) (by decide) (by decide)
theorem flag181_3 : EqualList 4 4 3 t181 := restrict flag181_7 (by decide) (by decide) (by decide)
theorem flag181_4 : EqualList 3 3 4 t181 := restrict flag181_7 (by decide) (by decide) (by decide)
theorem flag181_5 : EqualList 4 3 4 t181 := restrict flag181_7 (by decide) (by decide) (by decide)
theorem flag181_6 : EqualList 3 4 4 t181 := restrict flag181_7 (by decide) (by decide) (by decide)

def t182 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (1, 0, 2), (1, 1, 2), (1, 2, 2), (2, 1, 2), (2, 2, 3), (2, 2, 4)]
theorem rows182 : t182.Nodup ∧ t182.length = 9 ∧
    (∀ r ∈ t182, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 5) := by decide +kernel
theorem flag182_3 : EqualList 4 4 5 t182 := certified (by decide +kernel)
theorem flag182_5 : EqualList 4 3 6 t182 := certified (by decide +kernel)
theorem flag182_6 : EqualList 3 4 6 t182 := certified (by decide +kernel)
theorem flag182_0 : EqualList 3 3 5 t182 := restrict flag182_3 (by decide) (by decide) (by decide)
theorem flag182_1 : EqualList 4 3 5 t182 := restrict flag182_3 (by decide) (by decide) (by decide)
theorem flag182_2 : EqualList 3 4 5 t182 := restrict flag182_3 (by decide) (by decide) (by decide)
theorem flag182_4 : EqualList 3 3 6 t182 := restrict flag182_5 (by decide) (by decide) (by decide)
theorem flag182_7 : ¬ EqualList 4 4 6 t182 := rejected (x := (3, 3, 5)) (y := (0, 2, 2)) (by decide +kernel)

def t183 : List Row := [(0, 0, 0), (0, 1, 1), (0, 2, 2), (0, 3, 3), (0, 4, 4), (1, 0, 0), (2, 0, 0), (3, 1, 1), (4, 1, 1)]
theorem rows183 : t183.Nodup ∧ t183.length = 9 ∧
    (∀ r ∈ t183, r.1 < 5 ∧ r.2.1 < 5 ∧ r.2.2 < 5) := by decide +kernel
theorem flag183_6 : EqualList 5 6 6 t183 := certified (by decide +kernel)
theorem flag183_0 : EqualList 5 5 5 t183 := restrict flag183_6 (by decide) (by decide) (by decide)
theorem flag183_1 : ¬ EqualList 6 5 5 t183 := rejected (x := (5, 0, 0)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag183_2 : EqualList 5 6 5 t183 := restrict flag183_6 (by decide) (by decide) (by decide)
theorem flag183_3 : ¬ EqualList 6 6 5 t183 := rejected (x := (5, 0, 0)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag183_4 : EqualList 5 5 6 t183 := restrict flag183_6 (by decide) (by decide) (by decide)
theorem flag183_5 : ¬ EqualList 6 5 6 t183 := rejected (x := (5, 0, 0)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag183_7 : ¬ EqualList 6 6 6 t183 := rejected (x := (5, 0, 0)) (y := (0, 1, 2)) (by decide +kernel)

def t184 : List Row := [(0, 0, 0), (0, 1, 1), (0, 2, 2), (0, 3, 3), (1, 0, 0), (1, 1, 1), (1, 2, 2), (1, 4, 4), (2, 0, 0)]
theorem rows184 : t184.Nodup ∧ t184.length = 9 ∧
    (∀ r ∈ t184, r.1 < 3 ∧ r.2.1 < 5 ∧ r.2.2 < 5) := by decide +kernel
theorem flag184_7 : EqualList 4 6 6 t184 := certified (by decide +kernel)
theorem flag184_0 : EqualList 3 5 5 t184 := restrict flag184_7 (by decide) (by decide) (by decide)
theorem flag184_1 : EqualList 4 5 5 t184 := restrict flag184_7 (by decide) (by decide) (by decide)
theorem flag184_2 : EqualList 3 6 5 t184 := restrict flag184_7 (by decide) (by decide) (by decide)
theorem flag184_3 : EqualList 4 6 5 t184 := restrict flag184_7 (by decide) (by decide) (by decide)
theorem flag184_4 : EqualList 3 5 6 t184 := restrict flag184_7 (by decide) (by decide) (by decide)
theorem flag184_5 : EqualList 4 5 6 t184 := restrict flag184_7 (by decide) (by decide) (by decide)
theorem flag184_6 : EqualList 3 6 6 t184 := restrict flag184_7 (by decide) (by decide) (by decide)

def t185 : List Row := [(0, 0, 0), (0, 1, 1), (0, 2, 2), (0, 3, 3), (1, 0, 0), (1, 1, 4), (1, 2, 5), (1, 3, 6), (2, 0, 0)]
theorem rows185 : t185.Nodup ∧ t185.length = 9 ∧
    (∀ r ∈ t185, r.1 < 3 ∧ r.2.1 < 4 ∧ r.2.2 < 7) := by decide +kernel
theorem flag185_7 : EqualList 4 5 8 t185 := certified (by decide +kernel)
theorem flag185_0 : EqualList 3 4 7 t185 := restrict flag185_7 (by decide) (by decide) (by decide)
theorem flag185_1 : EqualList 4 4 7 t185 := restrict flag185_7 (by decide) (by decide) (by decide)
theorem flag185_2 : EqualList 3 5 7 t185 := restrict flag185_7 (by decide) (by decide) (by decide)
theorem flag185_3 : EqualList 4 5 7 t185 := restrict flag185_7 (by decide) (by decide) (by decide)
theorem flag185_4 : EqualList 3 4 8 t185 := restrict flag185_7 (by decide) (by decide) (by decide)
theorem flag185_5 : EqualList 4 4 8 t185 := restrict flag185_7 (by decide) (by decide) (by decide)
theorem flag185_6 : EqualList 3 5 8 t185 := restrict flag185_7 (by decide) (by decide) (by decide)

def t186 : List Row := [(0, 0, 0), (0, 1, 1), (0, 2, 2), (1, 0, 0), (1, 1, 2), (1, 2, 1), (2, 0, 0), (2, 3, 3), (2, 4, 4)]
theorem rows186 : t186.Nodup ∧ t186.length = 9 ∧
    (∀ r ∈ t186, r.1 < 3 ∧ r.2.1 < 5 ∧ r.2.2 < 5) := by decide +kernel
theorem flag186_1 : EqualList 4 5 5 t186 := certified (by decide +kernel)
theorem flag186_6 : EqualList 3 6 6 t186 := certified (by decide +kernel)
theorem flag186_0 : EqualList 3 5 5 t186 := restrict flag186_1 (by decide) (by decide) (by decide)
theorem flag186_2 : EqualList 3 6 5 t186 := restrict flag186_6 (by decide) (by decide) (by decide)
theorem flag186_3 : ¬ EqualList 4 6 5 t186 := rejected (x := (3, 5, 1)) (y := (2, 0, 2)) (by decide +kernel)
theorem flag186_4 : EqualList 3 5 6 t186 := restrict flag186_6 (by decide) (by decide) (by decide)
theorem flag186_5 : ¬ EqualList 4 5 6 t186 := rejected (x := (3, 1, 5)) (y := (2, 2, 0)) (by decide +kernel)
theorem flag186_7 : ¬ EqualList 4 6 6 t186 := rejected (x := (3, 1, 5)) (y := (2, 2, 0)) (by decide +kernel)

def t187 : List Row := [(0, 0, 0), (0, 1, 1), (0, 2, 2), (1, 0, 0), (1, 3, 3), (1, 4, 4), (2, 0, 0), (2, 5, 5), (2, 6, 6)]
theorem rows187 : t187.Nodup ∧ t187.length = 9 ∧
    (∀ r ∈ t187, r.1 < 3 ∧ r.2.1 < 7 ∧ r.2.2 < 7) := by decide +kernel
theorem flag187_7 : EqualList 4 8 8 t187 := certified (by decide +kernel)
theorem flag187_0 : EqualList 3 7 7 t187 := restrict flag187_7 (by decide) (by decide) (by decide)
theorem flag187_1 : EqualList 4 7 7 t187 := restrict flag187_7 (by decide) (by decide) (by decide)
theorem flag187_2 : EqualList 3 8 7 t187 := restrict flag187_7 (by decide) (by decide) (by decide)
theorem flag187_3 : EqualList 4 8 7 t187 := restrict flag187_7 (by decide) (by decide) (by decide)
theorem flag187_4 : EqualList 3 7 8 t187 := restrict flag187_7 (by decide) (by decide) (by decide)
theorem flag187_5 : EqualList 4 7 8 t187 := restrict flag187_7 (by decide) (by decide) (by decide)
theorem flag187_6 : EqualList 3 8 8 t187 := restrict flag187_7 (by decide) (by decide) (by decide)

def t188 : List Row := [(0, 0, 0), (0, 1, 1), (0, 2, 2), (1, 0, 3), (1, 1, 4), (1, 2, 5), (2, 0, 6), (2, 1, 7), (2, 2, 8)]
theorem rows188 : t188.Nodup ∧ t188.length = 9 ∧
    (∀ r ∈ t188, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 9) := by decide +kernel
theorem flag188_7 : EqualList 4 4 10 t188 := certified (by decide +kernel)
theorem flag188_0 : EqualList 3 3 9 t188 := restrict flag188_7 (by decide) (by decide) (by decide)
theorem flag188_1 : EqualList 4 3 9 t188 := restrict flag188_7 (by decide) (by decide) (by decide)
theorem flag188_2 : EqualList 3 4 9 t188 := restrict flag188_7 (by decide) (by decide) (by decide)
theorem flag188_3 : EqualList 4 4 9 t188 := restrict flag188_7 (by decide) (by decide) (by decide)
theorem flag188_4 : EqualList 3 3 10 t188 := restrict flag188_7 (by decide) (by decide) (by decide)
theorem flag188_5 : EqualList 4 3 10 t188 := restrict flag188_7 (by decide) (by decide) (by decide)
theorem flag188_6 : EqualList 3 4 10 t188 := restrict flag188_7 (by decide) (by decide) (by decide)

def t189 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 0), (1, 2, 2), (2, 0, 0), (2, 3, 3), (3, 4, 4), (4, 5, 5), (5, 6, 6)]
theorem rows189 : t189.Nodup ∧ t189.length = 9 ∧
    (∀ r ∈ t189, r.1 < 6 ∧ r.2.1 < 7 ∧ r.2.2 < 7) := by decide +kernel
theorem flag189_7 : EqualList 7 8 8 t189 := certified (by decide +kernel)
theorem flag189_0 : EqualList 6 7 7 t189 := restrict flag189_7 (by decide) (by decide) (by decide)
theorem flag189_1 : EqualList 7 7 7 t189 := restrict flag189_7 (by decide) (by decide) (by decide)
theorem flag189_2 : EqualList 6 8 7 t189 := restrict flag189_7 (by decide) (by decide) (by decide)
theorem flag189_3 : EqualList 7 8 7 t189 := restrict flag189_7 (by decide) (by decide) (by decide)
theorem flag189_4 : EqualList 6 7 8 t189 := restrict flag189_7 (by decide) (by decide) (by decide)
theorem flag189_5 : EqualList 7 7 8 t189 := restrict flag189_7 (by decide) (by decide) (by decide)
theorem flag189_6 : EqualList 6 8 8 t189 := restrict flag189_7 (by decide) (by decide) (by decide)

def t190 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 0), (1, 2, 2), (2, 0, 1), (2, 3, 3), (3, 4, 4), (4, 5, 5), (5, 6, 6)]
theorem rows190 : t190.Nodup ∧ t190.length = 9 ∧
    (∀ r ∈ t190, r.1 < 6 ∧ r.2.1 < 7 ∧ r.2.2 < 7) := by decide +kernel
theorem flag190_7 : EqualList 7 8 8 t190 := certified (by decide +kernel)
theorem flag190_0 : EqualList 6 7 7 t190 := restrict flag190_7 (by decide) (by decide) (by decide)
theorem flag190_1 : EqualList 7 7 7 t190 := restrict flag190_7 (by decide) (by decide) (by decide)
theorem flag190_2 : EqualList 6 8 7 t190 := restrict flag190_7 (by decide) (by decide) (by decide)
theorem flag190_3 : EqualList 7 8 7 t190 := restrict flag190_7 (by decide) (by decide) (by decide)
theorem flag190_4 : EqualList 6 7 8 t190 := restrict flag190_7 (by decide) (by decide) (by decide)
theorem flag190_5 : EqualList 7 7 8 t190 := restrict flag190_7 (by decide) (by decide) (by decide)
theorem flag190_6 : EqualList 6 8 8 t190 := restrict flag190_7 (by decide) (by decide) (by decide)
end Hamming.Flags
