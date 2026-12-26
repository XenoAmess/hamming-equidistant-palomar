module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t141 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 2, 1), (1, 0, 0), (2, 0, 1)]
theorem rows141 : t141.Nodup ∧ t141.length = 8 ∧
    (∀ r ∈ t141, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 4) := by decide +kernel
theorem flag141_3 : EqualList 4 4 4 t141 := certified (by decide +kernel)
theorem flag141_0 : EqualList 3 3 4 t141 := restrict flag141_3 (by decide) (by decide) (by decide)
theorem flag141_1 : EqualList 4 3 4 t141 := restrict flag141_3 (by decide) (by decide) (by decide)
theorem flag141_2 : EqualList 3 4 4 t141 := restrict flag141_3 (by decide) (by decide) (by decide)
theorem flag141_4 : ¬ EqualList 3 3 5 t141 := rejected (x := (1, 1, 0)) (y := (0, 0, 4)) (by decide +kernel)
theorem flag141_5 : ¬ EqualList 4 3 5 t141 := rejected (x := (1, 1, 0)) (y := (0, 0, 4)) (by decide +kernel)
theorem flag141_6 : ¬ EqualList 3 4 5 t141 := rejected (x := (1, 1, 0)) (y := (0, 0, 4)) (by decide +kernel)
theorem flag141_7 : ¬ EqualList 4 4 5 t141 := rejected (x := (1, 1, 0)) (y := (0, 0, 4)) (by decide +kernel)

def t142 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 2, 1), (1, 0, 0), (2, 0, 2)]
theorem rows142 : t142.Nodup ∧ t142.length = 8 ∧
    (∀ r ∈ t142, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 4) := by decide +kernel
theorem flag142_3 : EqualList 4 4 4 t142 := certified (by decide +kernel)
theorem flag142_0 : EqualList 3 3 4 t142 := restrict flag142_3 (by decide) (by decide) (by decide)
theorem flag142_1 : EqualList 4 3 4 t142 := restrict flag142_3 (by decide) (by decide) (by decide)
theorem flag142_2 : EqualList 3 4 4 t142 := restrict flag142_3 (by decide) (by decide) (by decide)
theorem flag142_4 : ¬ EqualList 3 3 5 t142 := rejected (x := (1, 1, 0)) (y := (0, 0, 4)) (by decide +kernel)
theorem flag142_5 : ¬ EqualList 4 3 5 t142 := rejected (x := (1, 1, 0)) (y := (0, 0, 4)) (by decide +kernel)
theorem flag142_6 : ¬ EqualList 3 4 5 t142 := rejected (x := (1, 1, 0)) (y := (0, 0, 4)) (by decide +kernel)
theorem flag142_7 : ¬ EqualList 4 4 5 t142 := rejected (x := (1, 1, 0)) (y := (0, 0, 4)) (by decide +kernel)

def t143 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 2, 1), (1, 0, 2), (2, 0, 3)]
theorem rows143 : t143.Nodup ∧ t143.length = 8 ∧
    (∀ r ∈ t143, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 4) := by decide +kernel
theorem flag143_3 : EqualList 4 4 4 t143 := certified (by decide +kernel)
theorem flag143_0 : EqualList 3 3 4 t143 := restrict flag143_3 (by decide) (by decide) (by decide)
theorem flag143_1 : EqualList 4 3 4 t143 := restrict flag143_3 (by decide) (by decide) (by decide)
theorem flag143_2 : EqualList 3 4 4 t143 := restrict flag143_3 (by decide) (by decide) (by decide)
theorem flag143_4 : ¬ EqualList 3 3 5 t143 := rejected (x := (1, 1, 4)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag143_5 : ¬ EqualList 4 3 5 t143 := rejected (x := (1, 1, 4)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag143_6 : ¬ EqualList 3 4 5 t143 := rejected (x := (1, 1, 4)) (y := (0, 1, 3)) (by decide +kernel)
theorem flag143_7 : ¬ EqualList 4 4 5 t143 := rejected (x := (1, 1, 4)) (y := (0, 1, 3)) (by decide +kernel)

def t144 : List Row := [(0, 0, 0), (0, 1, 1), (0, 2, 2), (0, 3, 3), (0, 4, 4), (1, 0, 0), (2, 0, 0), (3, 0, 0)]
theorem rows144 : t144.Nodup ∧ t144.length = 8 ∧
    (∀ r ∈ t144, r.1 < 4 ∧ r.2.1 < 5 ∧ r.2.2 < 5) := by decide +kernel
theorem flag144_6 : EqualList 4 6 6 t144 := certified (by decide +kernel)
theorem flag144_0 : EqualList 4 5 5 t144 := restrict flag144_6 (by decide) (by decide) (by decide)
theorem flag144_1 : ¬ EqualList 5 5 5 t144 := rejected (x := (4, 0, 0)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag144_2 : EqualList 4 6 5 t144 := restrict flag144_6 (by decide) (by decide) (by decide)
theorem flag144_3 : ¬ EqualList 5 6 5 t144 := rejected (x := (4, 0, 0)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag144_4 : EqualList 4 5 6 t144 := restrict flag144_6 (by decide) (by decide) (by decide)
theorem flag144_5 : ¬ EqualList 5 5 6 t144 := rejected (x := (4, 0, 0)) (y := (0, 1, 2)) (by decide +kernel)
theorem flag144_7 : ¬ EqualList 5 6 6 t144 := rejected (x := (4, 0, 0)) (y := (0, 1, 2)) (by decide +kernel)

def t145 : List Row := [(0, 0, 0), (0, 1, 1), (0, 2, 2), (0, 3, 3), (1, 0, 0), (1, 4, 4), (2, 0, 0), (3, 0, 0)]
theorem rows145 : t145.Nodup ∧ t145.length = 8 ∧
    (∀ r ∈ t145, r.1 < 4 ∧ r.2.1 < 5 ∧ r.2.2 < 5) := by decide +kernel
theorem flag145_6 : EqualList 4 6 6 t145 := certified (by decide +kernel)
theorem flag145_0 : EqualList 4 5 5 t145 := restrict flag145_6 (by decide) (by decide) (by decide)
theorem flag145_1 : ¬ EqualList 5 5 5 t145 := rejected (x := (4, 0, 0)) (y := (0, 1, 4)) (by decide +kernel)
theorem flag145_2 : EqualList 4 6 5 t145 := restrict flag145_6 (by decide) (by decide) (by decide)
theorem flag145_3 : ¬ EqualList 5 6 5 t145 := rejected (x := (4, 0, 0)) (y := (0, 1, 4)) (by decide +kernel)
theorem flag145_4 : EqualList 4 5 6 t145 := restrict flag145_6 (by decide) (by decide) (by decide)
theorem flag145_5 : ¬ EqualList 5 5 6 t145 := rejected (x := (4, 0, 0)) (y := (0, 1, 4)) (by decide +kernel)
theorem flag145_7 : ¬ EqualList 5 6 6 t145 := rejected (x := (4, 0, 0)) (y := (0, 1, 4)) (by decide +kernel)

def t146 : List Row := [(0, 0, 0), (0, 1, 1), (0, 2, 2), (1, 0, 0), (1, 3, 3), (1, 4, 4), (2, 0, 0), (3, 0, 0)]
theorem rows146 : t146.Nodup ∧ t146.length = 8 ∧
    (∀ r ∈ t146, r.1 < 4 ∧ r.2.1 < 5 ∧ r.2.2 < 5) := by decide +kernel
theorem flag146_6 : EqualList 4 6 6 t146 := certified (by decide +kernel)
theorem flag146_0 : EqualList 4 5 5 t146 := restrict flag146_6 (by decide) (by decide) (by decide)
theorem flag146_1 : ¬ EqualList 5 5 5 t146 := rejected (x := (4, 0, 0)) (y := (0, 3, 4)) (by decide +kernel)
theorem flag146_2 : EqualList 4 6 5 t146 := restrict flag146_6 (by decide) (by decide) (by decide)
theorem flag146_3 : ¬ EqualList 5 6 5 t146 := rejected (x := (4, 0, 0)) (y := (0, 3, 4)) (by decide +kernel)
theorem flag146_4 : EqualList 4 5 6 t146 := restrict flag146_6 (by decide) (by decide) (by decide)
theorem flag146_5 : ¬ EqualList 5 5 6 t146 := rejected (x := (4, 0, 0)) (y := (0, 3, 4)) (by decide +kernel)
theorem flag146_7 : ¬ EqualList 5 6 6 t146 := rejected (x := (4, 0, 0)) (y := (0, 3, 4)) (by decide +kernel)

def t147 : List Row := [(0, 0, 0), (0, 1, 1), (0, 2, 2), (1, 0, 0), (1, 3, 3), (2, 0, 0), (2, 4, 4), (3, 0, 0)]
theorem rows147 : t147.Nodup ∧ t147.length = 8 ∧
    (∀ r ∈ t147, r.1 < 4 ∧ r.2.1 < 5 ∧ r.2.2 < 5) := by decide +kernel
theorem flag147_6 : EqualList 4 6 6 t147 := certified (by decide +kernel)
theorem flag147_0 : EqualList 4 5 5 t147 := restrict flag147_6 (by decide) (by decide) (by decide)
theorem flag147_1 : ¬ EqualList 5 5 5 t147 := rejected (x := (4, 0, 0)) (y := (0, 3, 4)) (by decide +kernel)
theorem flag147_2 : EqualList 4 6 5 t147 := restrict flag147_6 (by decide) (by decide) (by decide)
theorem flag147_3 : ¬ EqualList 5 6 5 t147 := rejected (x := (4, 0, 0)) (y := (0, 3, 4)) (by decide +kernel)
theorem flag147_4 : EqualList 4 5 6 t147 := restrict flag147_6 (by decide) (by decide) (by decide)
theorem flag147_5 : ¬ EqualList 5 5 6 t147 := rejected (x := (4, 0, 0)) (y := (0, 3, 4)) (by decide +kernel)
theorem flag147_7 : ¬ EqualList 5 6 6 t147 := rejected (x := (4, 0, 0)) (y := (0, 3, 4)) (by decide +kernel)

def t148 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 0), (1, 2, 2), (2, 0, 0), (2, 3, 3), (3, 0, 0), (3, 4, 4)]
theorem rows148 : t148.Nodup ∧ t148.length = 8 ∧
    (∀ r ∈ t148, r.1 < 4 ∧ r.2.1 < 5 ∧ r.2.2 < 5) := by decide +kernel
theorem flag148_6 : EqualList 4 6 6 t148 := certified (by decide +kernel)
theorem flag148_0 : EqualList 4 5 5 t148 := restrict flag148_6 (by decide) (by decide) (by decide)
theorem flag148_1 : ¬ EqualList 5 5 5 t148 := rejected (x := (4, 1, 2)) (y := (2, 0, 4)) (by decide +kernel)
theorem flag148_2 : EqualList 4 6 5 t148 := restrict flag148_6 (by decide) (by decide) (by decide)
theorem flag148_3 : ¬ EqualList 5 6 5 t148 := rejected (x := (4, 1, 2)) (y := (2, 0, 4)) (by decide +kernel)
theorem flag148_4 : EqualList 4 5 6 t148 := restrict flag148_6 (by decide) (by decide) (by decide)
theorem flag148_5 : ¬ EqualList 5 5 6 t148 := rejected (x := (4, 1, 2)) (y := (2, 0, 4)) (by decide +kernel)
theorem flag148_7 : ¬ EqualList 5 6 6 t148 := rejected (x := (4, 1, 2)) (y := (2, 0, 4)) (by decide +kernel)

def t149 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 1, 0), (0, 2, 0), (1, 0, 0), (2, 0, 0)]
theorem rows149 : t149.Nodup ∧ t149.length = 9 ∧
    (∀ r ∈ t149, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 5) := by decide +kernel
theorem flag149_3 : EqualList 4 4 5 t149 := certified (by decide +kernel)
theorem flag149_5 : EqualList 4 3 6 t149 := certified (by decide +kernel)
theorem flag149_6 : EqualList 3 4 6 t149 := certified (by decide +kernel)
theorem flag149_0 : EqualList 3 3 5 t149 := restrict flag149_3 (by decide) (by decide) (by decide)
theorem flag149_1 : EqualList 4 3 5 t149 := restrict flag149_3 (by decide) (by decide) (by decide)
theorem flag149_2 : EqualList 3 4 5 t149 := restrict flag149_3 (by decide) (by decide) (by decide)
theorem flag149_4 : EqualList 3 3 6 t149 := restrict flag149_5 (by decide) (by decide) (by decide)
theorem flag149_7 : ¬ EqualList 4 4 6 t149 := rejected (x := (3, 0, 0)) (y := (1, 3, 5)) (by decide +kernel)

def t150 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 1, 0), (0, 2, 0), (1, 0, 0), (2, 0, 1)]
theorem rows150 : t150.Nodup ∧ t150.length = 9 ∧
    (∀ r ∈ t150, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 5) := by decide +kernel
theorem flag150_3 : EqualList 4 4 5 t150 := certified (by decide +kernel)
theorem flag150_0 : EqualList 3 3 5 t150 := restrict flag150_3 (by decide) (by decide) (by decide)
theorem flag150_1 : EqualList 4 3 5 t150 := restrict flag150_3 (by decide) (by decide) (by decide)
theorem flag150_2 : EqualList 3 4 5 t150 := restrict flag150_3 (by decide) (by decide) (by decide)
theorem flag150_4 : ¬ EqualList 3 3 6 t150 := rejected (x := (1, 1, 5)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag150_5 : ¬ EqualList 4 3 6 t150 := rejected (x := (1, 1, 5)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag150_6 : ¬ EqualList 3 4 6 t150 := rejected (x := (1, 1, 5)) (y := (0, 1, 1)) (by decide +kernel)
theorem flag150_7 : ¬ EqualList 4 4 6 t150 := rejected (x := (1, 1, 5)) (y := (0, 1, 1)) (by decide +kernel)
end Hamming.Flags
