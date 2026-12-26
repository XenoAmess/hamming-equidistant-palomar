module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t101 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 1), (1, 1, 2), (1, 2, 0), (2, 2, 2)]
theorem rows101 : t101.Nodup ∧ t101.length = 7 ∧
    (∀ r ∈ t101, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag101_1 : EqualList 4 3 3 t101 := certified (by decide +kernel)
theorem flag101_0 : EqualList 3 3 3 t101 := restrict flag101_1 (by decide) (by decide) (by decide)
theorem flag101_2 : ¬ EqualList 3 4 3 t101 := rejected (x := (1, 2, 1)) (y := (0, 3, 1)) (by decide +kernel)
theorem flag101_3 : ¬ EqualList 4 4 3 t101 := rejected (x := (1, 2, 1)) (y := (0, 3, 1)) (by decide +kernel)
theorem flag101_4 : ¬ EqualList 3 3 4 t101 := rejected (x := (1, 0, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag101_5 : ¬ EqualList 4 3 4 t101 := rejected (x := (1, 0, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag101_6 : ¬ EqualList 3 4 4 t101 := rejected (x := (1, 0, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag101_7 : ¬ EqualList 4 4 4 t101 := rejected (x := (1, 0, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t102 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 2), (1, 1, 0), (1, 1, 1), (2, 2, 2)]
theorem rows102 : t102.Nodup ∧ t102.length = 7 ∧
    (∀ r ∈ t102, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag102_0 : EqualList 3 3 3 t102 := certified (by decide +kernel)
theorem flag102_1 : ¬ EqualList 4 3 3 t102 := rejected (x := (3, 0, 0)) (y := (2, 1, 0)) (by decide +kernel)
theorem flag102_2 : ¬ EqualList 3 4 3 t102 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag102_3 : ¬ EqualList 4 4 3 t102 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag102_4 : ¬ EqualList 3 3 4 t102 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag102_5 : ¬ EqualList 4 3 4 t102 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag102_6 : ¬ EqualList 3 4 4 t102 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag102_7 : ¬ EqualList 4 4 4 t102 := rejected (x := (0, 1, 3)) (y := (0, 0, 2)) (by decide +kernel)

def t103 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 2), (1, 1, 0), (1, 2, 1), (2, 1, 2)]
theorem rows103 : t103.Nodup ∧ t103.length = 7 ∧
    (∀ r ∈ t103, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag103_1 : EqualList 4 3 3 t103 := certified (by decide +kernel)
theorem flag103_0 : EqualList 3 3 3 t103 := restrict flag103_1 (by decide) (by decide) (by decide)
theorem flag103_2 : ¬ EqualList 3 4 3 t103 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag103_3 : ¬ EqualList 4 4 3 t103 := rejected (x := (1, 1, 2)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag103_4 : ¬ EqualList 3 3 4 t103 := rejected (x := (1, 1, 2)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag103_5 : ¬ EqualList 4 3 4 t103 := rejected (x := (1, 1, 2)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag103_6 : ¬ EqualList 3 4 4 t103 := rejected (x := (1, 1, 2)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag103_7 : ¬ EqualList 4 4 4 t103 := rejected (x := (1, 1, 2)) (y := (0, 1, 3)) (by decide +kernel)

def t104 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 2), (1, 1, 1), (1, 1, 2), (2, 2, 1)]
theorem rows104 : t104.Nodup ∧ t104.length = 7 ∧
    (∀ r ∈ t104, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag104_0 : EqualList 3 3 3 t104 := certified (by decide +kernel)
theorem flag104_1 : ¬ EqualList 4 3 3 t104 := rejected (x := (3, 0, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag104_2 : ¬ EqualList 3 4 3 t104 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag104_3 : ¬ EqualList 4 4 3 t104 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag104_4 : ¬ EqualList 3 3 4 t104 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag104_5 : ¬ EqualList 4 3 4 t104 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag104_6 : ¬ EqualList 3 4 4 t104 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag104_7 : ¬ EqualList 4 4 4 t104 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)

def t105 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 2), (1, 1, 1), (2, 2, 1), (2, 2, 2)]
theorem rows105 : t105.Nodup ∧ t105.length = 7 ∧
    (∀ r ∈ t105, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag105_0 : EqualList 3 3 3 t105 := certified (by decide +kernel)
theorem flag105_1 : ¬ EqualList 4 3 3 t105 := rejected (x := (3, 0, 0)) (y := (1, 2, 2)) (by decide +kernel)
theorem flag105_2 : ¬ EqualList 3 4 3 t105 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag105_3 : ¬ EqualList 4 4 3 t105 := rejected (x := (1, 2, 0)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag105_4 : ¬ EqualList 3 3 4 t105 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag105_5 : ¬ EqualList 4 3 4 t105 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag105_6 : ¬ EqualList 3 4 4 t105 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag105_7 : ¬ EqualList 4 4 4 t105 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)

def t106 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 2), (1, 1, 2), (1, 2, 1), (2, 2, 1)]
theorem rows106 : t106.Nodup ∧ t106.length = 7 ∧
    (∀ r ∈ t106, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag106_0 : EqualList 3 3 3 t106 := certified (by decide +kernel)
theorem flag106_1 : ¬ EqualList 4 3 3 t106 := rejected (x := (3, 0, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag106_2 : ¬ EqualList 3 4 3 t106 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag106_3 : ¬ EqualList 4 4 3 t106 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag106_4 : ¬ EqualList 3 3 4 t106 := rejected (x := (1, 1, 3)) (y := (1, 0, 1)) (by decide +kernel)
theorem flag106_5 : ¬ EqualList 4 3 4 t106 := rejected (x := (1, 1, 3)) (y := (1, 0, 1)) (by decide +kernel)
theorem flag106_6 : ¬ EqualList 3 4 4 t106 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag106_7 : ¬ EqualList 4 4 4 t106 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)

def t107 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 2), (1, 1, 2), (2, 2, 0), (2, 2, 1)]
theorem rows107 : t107.Nodup ∧ t107.length = 7 ∧
    (∀ r ∈ t107, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag107_0 : EqualList 3 3 3 t107 := certified (by decide +kernel)
theorem flag107_1 : ¬ EqualList 4 3 3 t107 := rejected (x := (3, 0, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag107_2 : ¬ EqualList 3 4 3 t107 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag107_3 : ¬ EqualList 4 4 3 t107 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag107_4 : ¬ EqualList 3 3 4 t107 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag107_5 : ¬ EqualList 4 3 4 t107 := rejected (x := (1, 1, 3)) (y := (0, 2, 0)) (by decide +kernel)
theorem flag107_6 : ¬ EqualList 3 4 4 t107 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag107_7 : ¬ EqualList 4 4 4 t107 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)

def t108 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 1, 2), (1, 2, 1), (1, 2, 2), (2, 1, 1)]
theorem rows108 : t108.Nodup ∧ t108.length = 7 ∧
    (∀ r ∈ t108, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag108_0 : EqualList 3 3 3 t108 := certified (by decide +kernel)
theorem flag108_1 : ¬ EqualList 4 3 3 t108 := rejected (x := (3, 0, 0)) (y := (1, 0, 1)) (by decide +kernel)
theorem flag108_2 : ¬ EqualList 3 4 3 t108 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag108_3 : ¬ EqualList 4 4 3 t108 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag108_4 : ¬ EqualList 3 3 4 t108 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag108_5 : ¬ EqualList 4 3 4 t108 := rejected (x := (1, 1, 0)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag108_6 : ¬ EqualList 3 4 4 t108 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)
theorem flag108_7 : ¬ EqualList 4 4 4 t108 := rejected (x := (1, 0, 1)) (y := (0, 3, 0)) (by decide +kernel)

def t109 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (0, 2, 0), (1, 0, 0), (1, 1, 2), (2, 2, 1)]
theorem rows109 : t109.Nodup ∧ t109.length = 7 ∧
    (∀ r ∈ t109, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag109_0 : EqualList 3 3 3 t109 := certified (by decide +kernel)
theorem flag109_1 : ¬ EqualList 4 3 3 t109 := rejected (x := (3, 0, 0)) (y := (2, 1, 2)) (by decide +kernel)
theorem flag109_2 : ¬ EqualList 3 4 3 t109 := rejected (x := (0, 3, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag109_3 : ¬ EqualList 4 4 3 t109 := rejected (x := (0, 3, 0)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag109_4 : ¬ EqualList 3 3 4 t109 := rejected (x := (0, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag109_5 : ¬ EqualList 4 3 4 t109 := rejected (x := (0, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag109_6 : ¬ EqualList 3 4 4 t109 := rejected (x := (0, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)
theorem flag109_7 : ¬ EqualList 4 4 4 t109 := rejected (x := (0, 2, 2)) (y := (0, 0, 3)) (by decide +kernel)

def t110 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 2), (0, 2, 0), (1, 0, 1), (1, 1, 0), (2, 1, 2)]
theorem rows110 : t110.Nodup ∧ t110.length = 7 ∧
    (∀ r ∈ t110, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag110_0 : EqualList 3 3 3 t110 := certified (by decide +kernel)
theorem flag110_1 : ¬ EqualList 4 3 3 t110 := rejected (x := (3, 0, 1)) (y := (0, 1, 0)) (by decide +kernel)
theorem flag110_2 : ¬ EqualList 3 4 3 t110 := rejected (x := (0, 3, 1)) (y := (0, 1, 0)) (by decide +kernel)
theorem flag110_3 : ¬ EqualList 4 4 3 t110 := rejected (x := (0, 3, 1)) (y := (0, 1, 0)) (by decide +kernel)
theorem flag110_4 : ¬ EqualList 3 3 4 t110 := rejected (x := (1, 0, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag110_5 : ¬ EqualList 4 3 4 t110 := rejected (x := (1, 0, 3)) (y := (0, 0, 2)) (by decide +kernel)
theorem flag110_6 : ¬ EqualList 3 4 4 t110 := rejected (x := (0, 3, 1)) (y := (0, 1, 0)) (by decide +kernel)
theorem flag110_7 : ¬ EqualList 4 4 4 t110 := rejected (x := (0, 3, 1)) (y := (0, 1, 0)) (by decide +kernel)
end Hamming.Flags
