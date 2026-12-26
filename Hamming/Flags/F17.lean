module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t171 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 1, 1), (1, 2, 1), (2, 0, 0)]
theorem rows171 : t171.Nodup ∧ t171.length = 9 ∧
    (∀ r ∈ t171, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag171_7 : EqualList 4 4 4 t171 := certified (by decide +kernel)
theorem flag171_0 : EqualList 3 3 3 t171 := restrict flag171_7 (by decide) (by decide) (by decide)
theorem flag171_1 : EqualList 4 3 3 t171 := restrict flag171_7 (by decide) (by decide) (by decide)
theorem flag171_2 : EqualList 3 4 3 t171 := restrict flag171_7 (by decide) (by decide) (by decide)
theorem flag171_3 : EqualList 4 4 3 t171 := restrict flag171_7 (by decide) (by decide) (by decide)
theorem flag171_4 : EqualList 3 3 4 t171 := restrict flag171_7 (by decide) (by decide) (by decide)
theorem flag171_5 : EqualList 4 3 4 t171 := restrict flag171_7 (by decide) (by decide) (by decide)
theorem flag171_6 : EqualList 3 4 4 t171 := restrict flag171_7 (by decide) (by decide) (by decide)

def t172 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 1, 1), (1, 2, 1), (2, 0, 1)]
theorem rows172 : t172.Nodup ∧ t172.length = 9 ∧
    (∀ r ∈ t172, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag172_7 : EqualList 4 4 4 t172 := certified (by decide +kernel)
theorem flag172_0 : EqualList 3 3 3 t172 := restrict flag172_7 (by decide) (by decide) (by decide)
theorem flag172_1 : EqualList 4 3 3 t172 := restrict flag172_7 (by decide) (by decide) (by decide)
theorem flag172_2 : EqualList 3 4 3 t172 := restrict flag172_7 (by decide) (by decide) (by decide)
theorem flag172_3 : EqualList 4 4 3 t172 := restrict flag172_7 (by decide) (by decide) (by decide)
theorem flag172_4 : EqualList 3 3 4 t172 := restrict flag172_7 (by decide) (by decide) (by decide)
theorem flag172_5 : EqualList 4 3 4 t172 := restrict flag172_7 (by decide) (by decide) (by decide)
theorem flag172_6 : EqualList 3 4 4 t172 := restrict flag172_7 (by decide) (by decide) (by decide)

def t173 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 1, 1), (1, 2, 1), (2, 1, 0)]
theorem rows173 : t173.Nodup ∧ t173.length = 9 ∧
    (∀ r ∈ t173, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag173_7 : EqualList 4 4 4 t173 := certified (by decide +kernel)
theorem flag173_0 : EqualList 3 3 3 t173 := restrict flag173_7 (by decide) (by decide) (by decide)
theorem flag173_1 : EqualList 4 3 3 t173 := restrict flag173_7 (by decide) (by decide) (by decide)
theorem flag173_2 : EqualList 3 4 3 t173 := restrict flag173_7 (by decide) (by decide) (by decide)
theorem flag173_3 : EqualList 4 4 3 t173 := restrict flag173_7 (by decide) (by decide) (by decide)
theorem flag173_4 : EqualList 3 3 4 t173 := restrict flag173_7 (by decide) (by decide) (by decide)
theorem flag173_5 : EqualList 4 3 4 t173 := restrict flag173_7 (by decide) (by decide) (by decide)
theorem flag173_6 : EqualList 3 4 4 t173 := restrict flag173_7 (by decide) (by decide) (by decide)

def t174 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 1, 1), (1, 2, 1), (2, 1, 1)]
theorem rows174 : t174.Nodup ∧ t174.length = 9 ∧
    (∀ r ∈ t174, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag174_7 : EqualList 4 4 4 t174 := certified (by decide +kernel)
theorem flag174_0 : EqualList 3 3 3 t174 := restrict flag174_7 (by decide) (by decide) (by decide)
theorem flag174_1 : EqualList 4 3 3 t174 := restrict flag174_7 (by decide) (by decide) (by decide)
theorem flag174_2 : EqualList 3 4 3 t174 := restrict flag174_7 (by decide) (by decide) (by decide)
theorem flag174_3 : EqualList 4 4 3 t174 := restrict flag174_7 (by decide) (by decide) (by decide)
theorem flag174_4 : EqualList 3 3 4 t174 := restrict flag174_7 (by decide) (by decide) (by decide)
theorem flag174_5 : EqualList 4 3 4 t174 := restrict flag174_7 (by decide) (by decide) (by decide)
theorem flag174_6 : EqualList 3 4 4 t174 := restrict flag174_7 (by decide) (by decide) (by decide)

def t175 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 0), (1, 0, 0), (1, 1, 1), (2, 0, 0), (2, 2, 2)]
theorem rows175 : t175.Nodup ∧ t175.length = 9 ∧
    (∀ r ∈ t175, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag175_7 : EqualList 4 4 4 t175 := certified (by decide +kernel)
theorem flag175_0 : EqualList 3 3 3 t175 := restrict flag175_7 (by decide) (by decide) (by decide)
theorem flag175_1 : EqualList 4 3 3 t175 := restrict flag175_7 (by decide) (by decide) (by decide)
theorem flag175_2 : EqualList 3 4 3 t175 := restrict flag175_7 (by decide) (by decide) (by decide)
theorem flag175_3 : EqualList 4 4 3 t175 := restrict flag175_7 (by decide) (by decide) (by decide)
theorem flag175_4 : EqualList 3 3 4 t175 := restrict flag175_7 (by decide) (by decide) (by decide)
theorem flag175_5 : EqualList 4 3 4 t175 := restrict flag175_7 (by decide) (by decide) (by decide)
theorem flag175_6 : EqualList 3 4 4 t175 := restrict flag175_7 (by decide) (by decide) (by decide)

def t176 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 0, 0), (1, 1, 0), (1, 1, 1), (2, 0, 1)]
theorem rows176 : t176.Nodup ∧ t176.length = 9 ∧
    (∀ r ∈ t176, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag176_7 : EqualList 4 4 4 t176 := certified (by decide +kernel)
theorem flag176_0 : EqualList 3 3 3 t176 := restrict flag176_7 (by decide) (by decide) (by decide)
theorem flag176_1 : EqualList 4 3 3 t176 := restrict flag176_7 (by decide) (by decide) (by decide)
theorem flag176_2 : EqualList 3 4 3 t176 := restrict flag176_7 (by decide) (by decide) (by decide)
theorem flag176_3 : EqualList 4 4 3 t176 := restrict flag176_7 (by decide) (by decide) (by decide)
theorem flag176_4 : EqualList 3 3 4 t176 := restrict flag176_7 (by decide) (by decide) (by decide)
theorem flag176_5 : EqualList 4 3 4 t176 := restrict flag176_7 (by decide) (by decide) (by decide)
theorem flag176_6 : EqualList 3 4 4 t176 := restrict flag176_7 (by decide) (by decide) (by decide)

def t177 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 1), (1, 0, 0), (1, 1, 0), (1, 1, 1), (2, 1, 1)]
theorem rows177 : t177.Nodup ∧ t177.length = 9 ∧
    (∀ r ∈ t177, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag177_7 : EqualList 4 4 4 t177 := certified (by decide +kernel)
theorem flag177_0 : EqualList 3 3 3 t177 := restrict flag177_7 (by decide) (by decide) (by decide)
theorem flag177_1 : EqualList 4 3 3 t177 := restrict flag177_7 (by decide) (by decide) (by decide)
theorem flag177_2 : EqualList 3 4 3 t177 := restrict flag177_7 (by decide) (by decide) (by decide)
theorem flag177_3 : EqualList 4 4 3 t177 := restrict flag177_7 (by decide) (by decide) (by decide)
theorem flag177_4 : EqualList 3 3 4 t177 := restrict flag177_7 (by decide) (by decide) (by decide)
theorem flag177_5 : EqualList 4 3 4 t177 := restrict flag177_7 (by decide) (by decide) (by decide)
theorem flag177_6 : EqualList 3 4 4 t177 := restrict flag177_7 (by decide) (by decide) (by decide)

def t178 : List Row := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 2, 1), (2, 1, 1)]
theorem rows178 : t178.Nodup ∧ t178.length = 9 ∧
    (∀ r ∈ t178, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag178_7 : EqualList 4 4 4 t178 := certified (by decide +kernel)
theorem flag178_0 : EqualList 3 3 3 t178 := restrict flag178_7 (by decide) (by decide) (by decide)
theorem flag178_1 : EqualList 4 3 3 t178 := restrict flag178_7 (by decide) (by decide) (by decide)
theorem flag178_2 : EqualList 3 4 3 t178 := restrict flag178_7 (by decide) (by decide) (by decide)
theorem flag178_3 : EqualList 4 4 3 t178 := restrict flag178_7 (by decide) (by decide) (by decide)
theorem flag178_4 : EqualList 3 3 4 t178 := restrict flag178_7 (by decide) (by decide) (by decide)
theorem flag178_5 : EqualList 4 3 4 t178 := restrict flag178_7 (by decide) (by decide) (by decide)
theorem flag178_6 : EqualList 3 4 4 t178 := restrict flag178_7 (by decide) (by decide) (by decide)

def t179 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 2), (1, 1, 1), (1, 2, 1), (2, 1, 0)]
theorem rows179 : t179.Nodup ∧ t179.length = 9 ∧
    (∀ r ∈ t179, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag179_7 : EqualList 4 4 4 t179 := certified (by decide +kernel)
theorem flag179_0 : EqualList 3 3 3 t179 := restrict flag179_7 (by decide) (by decide) (by decide)
theorem flag179_1 : EqualList 4 3 3 t179 := restrict flag179_7 (by decide) (by decide) (by decide)
theorem flag179_2 : EqualList 3 4 3 t179 := restrict flag179_7 (by decide) (by decide) (by decide)
theorem flag179_3 : EqualList 4 4 3 t179 := restrict flag179_7 (by decide) (by decide) (by decide)
theorem flag179_4 : EqualList 3 3 4 t179 := restrict flag179_7 (by decide) (by decide) (by decide)
theorem flag179_5 : EqualList 4 3 4 t179 := restrict flag179_7 (by decide) (by decide) (by decide)
theorem flag179_6 : EqualList 3 4 4 t179 := restrict flag179_7 (by decide) (by decide) (by decide)

def t180 : List Row := [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 2), (0, 2, 1), (1, 0, 0), (1, 0, 1), (1, 1, 1), (2, 1, 0)]
theorem rows180 : t180.Nodup ∧ t180.length = 9 ∧
    (∀ r ∈ t180, r.1 < 3 ∧ r.2.1 < 3 ∧ r.2.2 < 3) := by decide +kernel
theorem flag180_7 : EqualList 4 4 4 t180 := certified (by decide +kernel)
theorem flag180_0 : EqualList 3 3 3 t180 := restrict flag180_7 (by decide) (by decide) (by decide)
theorem flag180_1 : EqualList 4 3 3 t180 := restrict flag180_7 (by decide) (by decide) (by decide)
theorem flag180_2 : EqualList 3 4 3 t180 := restrict flag180_7 (by decide) (by decide) (by decide)
theorem flag180_3 : EqualList 4 4 3 t180 := restrict flag180_7 (by decide) (by decide) (by decide)
theorem flag180_4 : EqualList 3 3 4 t180 := restrict flag180_7 (by decide) (by decide) (by decide)
theorem flag180_5 : EqualList 4 3 4 t180 := restrict flag180_7 (by decide) (by decide) (by decide)
theorem flag180_6 : EqualList 3 4 4 t180 := restrict flag180_7 (by decide) (by decide) (by decide)
end Hamming.Flags
