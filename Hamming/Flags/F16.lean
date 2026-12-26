module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t161 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 2, 0), (1, 0, 0), (1, 1, 1), (2, 0, 0)]
theorem rows161 : t161.Nodup ∧ t161.length = 9 ∧
    (∀ r ∈ t161, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag161_7 : EqualList 4 4 4 t161 := certified (by decide +kernel)
theorem flag161_0 : EqualList 3 3 3 t161 := restrict flag161_7 (by decide) (by decide) (by decide)
theorem flag161_1 : EqualList 4 3 3 t161 := restrict flag161_7 (by decide) (by decide) (by decide)
theorem flag161_2 : EqualList 3 4 3 t161 := restrict flag161_7 (by decide) (by decide) (by decide)
theorem flag161_3 : EqualList 4 4 3 t161 := restrict flag161_7 (by decide) (by decide) (by decide)
theorem flag161_4 : EqualList 3 3 4 t161 := restrict flag161_7 (by decide) (by decide) (by decide)
theorem flag161_5 : EqualList 4 3 4 t161 := restrict flag161_7 (by decide) (by decide) (by decide)
theorem flag161_6 : EqualList 3 4 4 t161 := restrict flag161_7 (by decide) (by decide) (by decide)

def t162 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 2, 0), (1, 0, 0), (1, 1, 1), (2, 0, 1)]
theorem rows162 : t162.Nodup ∧ t162.length = 9 ∧
    (∀ r ∈ t162, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag162_7 : EqualList 4 4 4 t162 := certified (by decide +kernel)
theorem flag162_0 : EqualList 3 3 3 t162 := restrict flag162_7 (by decide) (by decide) (by decide)
theorem flag162_1 : EqualList 4 3 3 t162 := restrict flag162_7 (by decide) (by decide) (by decide)
theorem flag162_2 : EqualList 3 4 3 t162 := restrict flag162_7 (by decide) (by decide) (by decide)
theorem flag162_3 : EqualList 4 4 3 t162 := restrict flag162_7 (by decide) (by decide) (by decide)
theorem flag162_4 : EqualList 3 3 4 t162 := restrict flag162_7 (by decide) (by decide) (by decide)
theorem flag162_5 : EqualList 4 3 4 t162 := restrict flag162_7 (by decide) (by decide) (by decide)
theorem flag162_6 : EqualList 3 4 4 t162 := restrict flag162_7 (by decide) (by decide) (by decide)

def t163 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 2, 0), (1, 0, 0), (1, 1, 1), (2, 1, 1)]
theorem rows163 : t163.Nodup ∧ t163.length = 9 ∧
    (∀ r ∈ t163, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag163_7 : EqualList 4 4 4 t163 := certified (by decide +kernel)
theorem flag163_0 : EqualList 3 3 3 t163 := restrict flag163_7 (by decide) (by decide) (by decide)
theorem flag163_1 : EqualList 4 3 3 t163 := restrict flag163_7 (by decide) (by decide) (by decide)
theorem flag163_2 : EqualList 3 4 3 t163 := restrict flag163_7 (by decide) (by decide) (by decide)
theorem flag163_3 : EqualList 4 4 3 t163 := restrict flag163_7 (by decide) (by decide) (by decide)
theorem flag163_4 : EqualList 3 3 4 t163 := restrict flag163_7 (by decide) (by decide) (by decide)
theorem flag163_5 : EqualList 4 3 4 t163 := restrict flag163_7 (by decide) (by decide) (by decide)
theorem flag163_6 : EqualList 3 4 4 t163 := restrict flag163_7 (by decide) (by decide) (by decide)

def t164 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 2, 0), (1, 0, 1), (1, 1, 0), (2, 0, 0)]
theorem rows164 : t164.Nodup ∧ t164.length = 9 ∧
    (∀ r ∈ t164, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag164_7 : EqualList 4 4 4 t164 := certified (by decide +kernel)
theorem flag164_0 : EqualList 3 3 3 t164 := restrict flag164_7 (by decide) (by decide) (by decide)
theorem flag164_1 : EqualList 4 3 3 t164 := restrict flag164_7 (by decide) (by decide) (by decide)
theorem flag164_2 : EqualList 3 4 3 t164 := restrict flag164_7 (by decide) (by decide) (by decide)
theorem flag164_3 : EqualList 4 4 3 t164 := restrict flag164_7 (by decide) (by decide) (by decide)
theorem flag164_4 : EqualList 3 3 4 t164 := restrict flag164_7 (by decide) (by decide) (by decide)
theorem flag164_5 : EqualList 4 3 4 t164 := restrict flag164_7 (by decide) (by decide) (by decide)
theorem flag164_6 : EqualList 3 4 4 t164 := restrict flag164_7 (by decide) (by decide) (by decide)

def t165 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 2, 0), (1, 0, 1), (1, 1, 0), (2, 0, 1)]
theorem rows165 : t165.Nodup ∧ t165.length = 9 ∧
    (∀ r ∈ t165, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag165_7 : EqualList 4 4 4 t165 := certified (by decide +kernel)
theorem flag165_0 : EqualList 3 3 3 t165 := restrict flag165_7 (by decide) (by decide) (by decide)
theorem flag165_1 : EqualList 4 3 3 t165 := restrict flag165_7 (by decide) (by decide) (by decide)
theorem flag165_2 : EqualList 3 4 3 t165 := restrict flag165_7 (by decide) (by decide) (by decide)
theorem flag165_3 : EqualList 4 4 3 t165 := restrict flag165_7 (by decide) (by decide) (by decide)
theorem flag165_4 : EqualList 3 3 4 t165 := restrict flag165_7 (by decide) (by decide) (by decide)
theorem flag165_5 : EqualList 4 3 4 t165 := restrict flag165_7 (by decide) (by decide) (by decide)
theorem flag165_6 : EqualList 3 4 4 t165 := restrict flag165_7 (by decide) (by decide) (by decide)

def t166 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 2, 0), (1, 0, 1), (1, 1, 0), (2, 1, 1)]
theorem rows166 : t166.Nodup ∧ t166.length = 9 ∧
    (∀ r ∈ t166, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag166_7 : EqualList 4 4 4 t166 := certified (by decide +kernel)
theorem flag166_0 : EqualList 3 3 3 t166 := restrict flag166_7 (by decide) (by decide) (by decide)
theorem flag166_1 : EqualList 4 3 3 t166 := restrict flag166_7 (by decide) (by decide) (by decide)
theorem flag166_2 : EqualList 3 4 3 t166 := restrict flag166_7 (by decide) (by decide) (by decide)
theorem flag166_3 : EqualList 4 4 3 t166 := restrict flag166_7 (by decide) (by decide) (by decide)
theorem flag166_4 : EqualList 3 3 4 t166 := restrict flag166_7 (by decide) (by decide) (by decide)
theorem flag166_5 : EqualList 4 3 4 t166 := restrict flag166_7 (by decide) (by decide) (by decide)
theorem flag166_6 : EqualList 3 4 4 t166 := restrict flag166_7 (by decide) (by decide) (by decide)

def t167 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 1, 1), (1, 2, 0), (2, 0, 0)]
theorem rows167 : t167.Nodup ∧ t167.length = 9 ∧
    (∀ r ∈ t167, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag167_7 : EqualList 4 4 4 t167 := certified (by decide +kernel)
theorem flag167_0 : EqualList 3 3 3 t167 := restrict flag167_7 (by decide) (by decide) (by decide)
theorem flag167_1 : EqualList 4 3 3 t167 := restrict flag167_7 (by decide) (by decide) (by decide)
theorem flag167_2 : EqualList 3 4 3 t167 := restrict flag167_7 (by decide) (by decide) (by decide)
theorem flag167_3 : EqualList 4 4 3 t167 := restrict flag167_7 (by decide) (by decide) (by decide)
theorem flag167_4 : EqualList 3 3 4 t167 := restrict flag167_7 (by decide) (by decide) (by decide)
theorem flag167_5 : EqualList 4 3 4 t167 := restrict flag167_7 (by decide) (by decide) (by decide)
theorem flag167_6 : EqualList 3 4 4 t167 := restrict flag167_7 (by decide) (by decide) (by decide)

def t168 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 1, 1), (1, 2, 0), (2, 0, 1)]
theorem rows168 : t168.Nodup ∧ t168.length = 9 ∧
    (∀ r ∈ t168, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag168_7 : EqualList 4 4 4 t168 := certified (by decide +kernel)
theorem flag168_0 : EqualList 3 3 3 t168 := restrict flag168_7 (by decide) (by decide) (by decide)
theorem flag168_1 : EqualList 4 3 3 t168 := restrict flag168_7 (by decide) (by decide) (by decide)
theorem flag168_2 : EqualList 3 4 3 t168 := restrict flag168_7 (by decide) (by decide) (by decide)
theorem flag168_3 : EqualList 4 4 3 t168 := restrict flag168_7 (by decide) (by decide) (by decide)
theorem flag168_4 : EqualList 3 3 4 t168 := restrict flag168_7 (by decide) (by decide) (by decide)
theorem flag168_5 : EqualList 4 3 4 t168 := restrict flag168_7 (by decide) (by decide) (by decide)
theorem flag168_6 : EqualList 3 4 4 t168 := restrict flag168_7 (by decide) (by decide) (by decide)

def t169 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 1, 1), (1, 2, 0), (2, 1, 0)]
theorem rows169 : t169.Nodup ∧ t169.length = 9 ∧
    (∀ r ∈ t169, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag169_7 : EqualList 4 4 4 t169 := certified (by decide +kernel)
theorem flag169_0 : EqualList 3 3 3 t169 := restrict flag169_7 (by decide) (by decide) (by decide)
theorem flag169_1 : EqualList 4 3 3 t169 := restrict flag169_7 (by decide) (by decide) (by decide)
theorem flag169_2 : EqualList 3 4 3 t169 := restrict flag169_7 (by decide) (by decide) (by decide)
theorem flag169_3 : EqualList 4 4 3 t169 := restrict flag169_7 (by decide) (by decide) (by decide)
theorem flag169_4 : EqualList 3 3 4 t169 := restrict flag169_7 (by decide) (by decide) (by decide)
theorem flag169_5 : EqualList 4 3 4 t169 := restrict flag169_7 (by decide) (by decide) (by decide)
theorem flag169_6 : EqualList 3 4 4 t169 := restrict flag169_7 (by decide) (by decide) (by decide)

def t170 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 1, 1), (1, 2, 0), (2, 1, 1)]
theorem rows170 : t170.Nodup ∧ t170.length = 9 ∧
    (∀ r ∈ t170, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag170_7 : EqualList 4 4 4 t170 := certified (by decide +kernel)
theorem flag170_0 : EqualList 3 3 3 t170 := restrict flag170_7 (by decide) (by decide) (by decide)
theorem flag170_1 : EqualList 4 3 3 t170 := restrict flag170_7 (by decide) (by decide) (by decide)
theorem flag170_2 : EqualList 3 4 3 t170 := restrict flag170_7 (by decide) (by decide) (by decide)
theorem flag170_3 : EqualList 4 4 3 t170 := restrict flag170_7 (by decide) (by decide) (by decide)
theorem flag170_4 : EqualList 3 3 4 t170 := restrict flag170_7 (by decide) (by decide) (by decide)
theorem flag170_5 : EqualList 4 3 4 t170 := restrict flag170_7 (by decide) (by decide) (by decide)
theorem flag170_6 : EqualList 3 4 4 t170 := restrict flag170_7 (by decide) (by decide) (by decide)
end Hamming.Flags
