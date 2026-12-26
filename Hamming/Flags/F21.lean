module
public import Hamming.Boxes

@[expose] public section
namespace Hamming.Flags
open Boxes
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def t211 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 2), (1, 2, 3), (2, 1, 2), (2, 3, 4), (3, 4, 5), (4, 5, 6), (5, 6, 7)]
theorem rows211 : t211.Nodup ∧ t211.length = 9 ∧
    (∀ r ∈ t211, r.1 < 6 ∧ r.2.1 < 7 ∧ r.2.2 < 8) := by decide +kernel
theorem flag211_7 : EqualList 7 8 9 t211 := certified (by decide +kernel)
theorem flag211_0 : EqualList 6 7 8 t211 := restrict flag211_7 (by decide) (by decide) (by decide)
theorem flag211_1 : EqualList 7 7 8 t211 := restrict flag211_7 (by decide) (by decide) (by decide)
theorem flag211_2 : EqualList 6 8 8 t211 := restrict flag211_7 (by decide) (by decide) (by decide)
theorem flag211_3 : EqualList 7 8 8 t211 := restrict flag211_7 (by decide) (by decide) (by decide)
theorem flag211_4 : EqualList 6 7 9 t211 := restrict flag211_7 (by decide) (by decide) (by decide)
theorem flag211_5 : EqualList 7 7 9 t211 := restrict flag211_7 (by decide) (by decide) (by decide)
theorem flag211_6 : EqualList 6 8 9 t211 := restrict flag211_7 (by decide) (by decide) (by decide)

def t212 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 2), (1, 2, 3), (2, 1, 3), (2, 3, 4), (3, 4, 5), (4, 5, 6), (5, 6, 7)]
theorem rows212 : t212.Nodup ∧ t212.length = 9 ∧
    (∀ r ∈ t212, r.1 < 6 ∧ r.2.1 < 7 ∧ r.2.2 < 8) := by decide +kernel
theorem flag212_7 : EqualList 7 8 9 t212 := certified (by decide +kernel)
theorem flag212_0 : EqualList 6 7 8 t212 := restrict flag212_7 (by decide) (by decide) (by decide)
theorem flag212_1 : EqualList 7 7 8 t212 := restrict flag212_7 (by decide) (by decide) (by decide)
theorem flag212_2 : EqualList 6 8 8 t212 := restrict flag212_7 (by decide) (by decide) (by decide)
theorem flag212_3 : EqualList 7 8 8 t212 := restrict flag212_7 (by decide) (by decide) (by decide)
theorem flag212_4 : EqualList 6 7 9 t212 := restrict flag212_7 (by decide) (by decide) (by decide)
theorem flag212_5 : EqualList 7 7 9 t212 := restrict flag212_7 (by decide) (by decide) (by decide)
theorem flag212_6 : EqualList 6 8 9 t212 := restrict flag212_7 (by decide) (by decide) (by decide)

def t213 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 2), (1, 2, 3), (2, 1, 4), (2, 2, 5), (3, 3, 6), (4, 4, 7), (5, 5, 8)]
theorem rows213 : t213.Nodup ∧ t213.length = 9 ∧
    (∀ r ∈ t213, r.1 < 6 ∧ r.2.1 < 6 ∧ r.2.2 < 9) := by decide +kernel
theorem flag213_7 : EqualList 7 7 10 t213 := certified (by decide +kernel)
theorem flag213_0 : EqualList 6 6 9 t213 := restrict flag213_7 (by decide) (by decide) (by decide)
theorem flag213_1 : EqualList 7 6 9 t213 := restrict flag213_7 (by decide) (by decide) (by decide)
theorem flag213_2 : EqualList 6 7 9 t213 := restrict flag213_7 (by decide) (by decide) (by decide)
theorem flag213_3 : EqualList 7 7 9 t213 := restrict flag213_7 (by decide) (by decide) (by decide)
theorem flag213_4 : EqualList 6 6 10 t213 := restrict flag213_7 (by decide) (by decide) (by decide)
theorem flag213_5 : EqualList 7 6 10 t213 := restrict flag213_7 (by decide) (by decide) (by decide)
theorem flag213_6 : EqualList 6 7 10 t213 := restrict flag213_7 (by decide) (by decide) (by decide)

def t214 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 2), (1, 2, 3), (2, 1, 4), (2, 3, 5), (3, 4, 6), (4, 5, 7), (5, 6, 8)]
theorem rows214 : t214.Nodup ∧ t214.length = 9 ∧
    (∀ r ∈ t214, r.1 < 6 ∧ r.2.1 < 7 ∧ r.2.2 < 9) := by decide +kernel
theorem flag214_7 : EqualList 7 8 10 t214 := certified (by decide +kernel)
theorem flag214_0 : EqualList 6 7 9 t214 := restrict flag214_7 (by decide) (by decide) (by decide)
theorem flag214_1 : EqualList 7 7 9 t214 := restrict flag214_7 (by decide) (by decide) (by decide)
theorem flag214_2 : EqualList 6 8 9 t214 := restrict flag214_7 (by decide) (by decide) (by decide)
theorem flag214_3 : EqualList 7 8 9 t214 := restrict flag214_7 (by decide) (by decide) (by decide)
theorem flag214_4 : EqualList 6 7 10 t214 := restrict flag214_7 (by decide) (by decide) (by decide)
theorem flag214_5 : EqualList 7 7 10 t214 := restrict flag214_7 (by decide) (by decide) (by decide)
theorem flag214_6 : EqualList 6 8 10 t214 := restrict flag214_7 (by decide) (by decide) (by decide)

def t215 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 2), (1, 2, 3), (2, 3, 0), (2, 4, 4), (3, 5, 5), (4, 6, 6), (5, 7, 7)]
theorem rows215 : t215.Nodup ∧ t215.length = 9 ∧
    (∀ r ∈ t215, r.1 < 6 ∧ r.2.1 < 8 ∧ r.2.2 < 8) := by decide +kernel
theorem flag215_7 : EqualList 7 9 9 t215 := certified (by decide +kernel)
theorem flag215_0 : EqualList 6 8 8 t215 := restrict flag215_7 (by decide) (by decide) (by decide)
theorem flag215_1 : EqualList 7 8 8 t215 := restrict flag215_7 (by decide) (by decide) (by decide)
theorem flag215_2 : EqualList 6 9 8 t215 := restrict flag215_7 (by decide) (by decide) (by decide)
theorem flag215_3 : EqualList 7 9 8 t215 := restrict flag215_7 (by decide) (by decide) (by decide)
theorem flag215_4 : EqualList 6 8 9 t215 := restrict flag215_7 (by decide) (by decide) (by decide)
theorem flag215_5 : EqualList 7 8 9 t215 := restrict flag215_7 (by decide) (by decide) (by decide)
theorem flag215_6 : EqualList 6 9 9 t215 := restrict flag215_7 (by decide) (by decide) (by decide)

def t216 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 2), (1, 2, 3), (2, 3, 1), (2, 4, 4), (3, 5, 5), (4, 6, 6), (5, 7, 7)]
theorem rows216 : t216.Nodup ∧ t216.length = 9 ∧
    (∀ r ∈ t216, r.1 < 6 ∧ r.2.1 < 8 ∧ r.2.2 < 8) := by decide +kernel
theorem flag216_7 : EqualList 7 9 9 t216 := certified (by decide +kernel)
theorem flag216_0 : EqualList 6 8 8 t216 := restrict flag216_7 (by decide) (by decide) (by decide)
theorem flag216_1 : EqualList 7 8 8 t216 := restrict flag216_7 (by decide) (by decide) (by decide)
theorem flag216_2 : EqualList 6 9 8 t216 := restrict flag216_7 (by decide) (by decide) (by decide)
theorem flag216_3 : EqualList 7 9 8 t216 := restrict flag216_7 (by decide) (by decide) (by decide)
theorem flag216_4 : EqualList 6 8 9 t216 := restrict flag216_7 (by decide) (by decide) (by decide)
theorem flag216_5 : EqualList 7 8 9 t216 := restrict flag216_7 (by decide) (by decide) (by decide)
theorem flag216_6 : EqualList 6 9 9 t216 := restrict flag216_7 (by decide) (by decide) (by decide)

def t217 : List Row := [(0, 0, 0), (0, 1, 1), (1, 0, 2), (1, 2, 3), (2, 3, 4), (2, 4, 5), (3, 5, 6), (4, 6, 7), (5, 7, 8)]
theorem rows217 : t217.Nodup ∧ t217.length = 9 ∧
    (∀ r ∈ t217, r.1 < 6 ∧ r.2.1 < 8 ∧ r.2.2 < 9) := by decide +kernel
theorem flag217_7 : EqualList 7 9 10 t217 := certified (by decide +kernel)
theorem flag217_0 : EqualList 6 8 9 t217 := restrict flag217_7 (by decide) (by decide) (by decide)
theorem flag217_1 : EqualList 7 8 9 t217 := restrict flag217_7 (by decide) (by decide) (by decide)
theorem flag217_2 : EqualList 6 9 9 t217 := restrict flag217_7 (by decide) (by decide) (by decide)
theorem flag217_3 : EqualList 7 9 9 t217 := restrict flag217_7 (by decide) (by decide) (by decide)
theorem flag217_4 : EqualList 6 8 10 t217 := restrict flag217_7 (by decide) (by decide) (by decide)
theorem flag217_5 : EqualList 7 8 10 t217 := restrict flag217_7 (by decide) (by decide) (by decide)
theorem flag217_6 : EqualList 6 9 10 t217 := restrict flag217_7 (by decide) (by decide) (by decide)

def t218 : List Row := [(0, 0, 0), (0, 1, 1), (1, 2, 2), (1, 3, 3), (2, 4, 4), (2, 5, 5), (3, 6, 6), (3, 7, 7), (4, 8, 8)]
theorem rows218 : t218.Nodup ∧ t218.length = 9 ∧
    (∀ r ∈ t218, r.1 < 5 ∧ r.2.1 < 9 ∧ r.2.2 < 9) := by decide +kernel
theorem flag218_7 : EqualList 6 10 10 t218 := certified (by decide +kernel)
theorem flag218_0 : EqualList 5 9 9 t218 := restrict flag218_7 (by decide) (by decide) (by decide)
theorem flag218_1 : EqualList 6 9 9 t218 := restrict flag218_7 (by decide) (by decide) (by decide)
theorem flag218_2 : EqualList 5 10 9 t218 := restrict flag218_7 (by decide) (by decide) (by decide)
theorem flag218_3 : EqualList 6 10 9 t218 := restrict flag218_7 (by decide) (by decide) (by decide)
theorem flag218_4 : EqualList 5 9 10 t218 := restrict flag218_7 (by decide) (by decide) (by decide)
theorem flag218_5 : EqualList 6 9 10 t218 := restrict flag218_7 (by decide) (by decide) (by decide)
theorem flag218_6 : EqualList 5 10 10 t218 := restrict flag218_7 (by decide) (by decide) (by decide)

def t219 : List Row := [(0, 0, 0), (0, 1, 1), (1, 2, 2), (1, 3, 3), (2, 4, 4), (2, 5, 5), (3, 6, 6), (4, 7, 7), (5, 8, 8)]
theorem rows219 : t219.Nodup ∧ t219.length = 9 ∧
    (∀ r ∈ t219, r.1 < 6 ∧ r.2.1 < 9 ∧ r.2.2 < 9) := by decide +kernel
theorem flag219_7 : EqualList 7 10 10 t219 := certified (by decide +kernel)
theorem flag219_0 : EqualList 6 9 9 t219 := restrict flag219_7 (by decide) (by decide) (by decide)
theorem flag219_1 : EqualList 7 9 9 t219 := restrict flag219_7 (by decide) (by decide) (by decide)
theorem flag219_2 : EqualList 6 10 9 t219 := restrict flag219_7 (by decide) (by decide) (by decide)
theorem flag219_3 : EqualList 7 10 9 t219 := restrict flag219_7 (by decide) (by decide) (by decide)
theorem flag219_4 : EqualList 6 9 10 t219 := restrict flag219_7 (by decide) (by decide) (by decide)
theorem flag219_5 : EqualList 7 9 10 t219 := restrict flag219_7 (by decide) (by decide) (by decide)
theorem flag219_6 : EqualList 6 10 10 t219 := restrict flag219_7 (by decide) (by decide) (by decide)
end Hamming.Flags
