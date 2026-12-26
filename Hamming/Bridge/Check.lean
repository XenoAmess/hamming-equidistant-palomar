module
public import Hamming.Normalize
public import Hamming.OrbitDef
public import Hamming.Realize.Data

@[expose] public section
/-!
A certificate connects one ordered list in the independent enumeration to a
catalogue entry. The rows may occur in any order. A left inverse for the three
letter maps is tested only on the letters used by the entry.
-/

namespace Hamming.Bridge
open Automorph Orbit

def perm (code : ℕ) : Equiv.Perm Axis :=
  match code with
  | 0 => Equiv.refl _
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => (Equiv.swap 1 2).trans (Equiv.swap 0 1)
  | 4 => (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  | _ => Equiv.swap 0 2

def rearrange (code : ℕ) (r : Row) : Row :=
  match code with
  | 0 => r
  | 1 => (r.1, r.2.2, r.2.1)
  | 2 => (r.2.1, r.1, r.2.2)
  | 3 => (r.2.1, r.2.2, r.1)
  | 4 => (r.2.2, r.1, r.2.1)
  | _ => (r.2.2, r.2.1, r.1)

theorem cases_axis (i : Axis) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have := i.isLt
  simp only [Fin.ext_iff]
  change i.val = 0 ∨ i.val = 1 ∨ i.val = 2
  omega

private theorem get_rearrange (code : ℕ) (x : Row) (i : Axis) :
    get (rearrange code x) i = get x (perm code i) := by
  match code with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => rcases cases_axis i with rfl | rfl | rfl <;> rfl

-- Each natural number stores the images of successive letters in base 16.
def letter (u j : ℕ) : ℕ := (u >>> (4 * j)) &&& 15

def change (u x : Row) : Row :=
  (letter u.1 x.1, letter u.2.1 x.2.1, letter u.2.2 x.2.2)

private theorem change_congr {x y : Row} {i : Axis} (u : Row) (e : get x i = get y i) :
    get (change u x) i = get (change u y) i := by
  rcases cases_axis i with rfl | rfl | rfl
  · exact congrArg (letter u.1) e
  · exact congrArg (letter u.2.1) e
  · exact congrArg (letter u.2.2) e

abbrev Hint := ℕ × ℕ × Row × Row

def check (L : List Row) (h : Hint) : Bool :=
  match Realize.table[h.1]? with
  | none => false
  | some e =>
    let X := e.rows.map (rearrange h.2.1)
    let Y := X.map (change h.2.2.1)
    e.rows.length == L.length && Y.map (change h.2.2.2) == X &&
      Y.all L.contains && L.all Y.contains

def Covered (L : List Row) : Prop :=
  ∃ e ∈ Realize.table, ∃ σ : Equiv.Perm Axis, ∃ r : Row → Row,
    e.rows.length = L.length ∧
    (∀ x, x ∈ L ↔ x ∈ e.rows.map r) ∧
    ∀ x ∈ e.rows, ∀ y ∈ e.rows, ∀ i : Axis,
      get (r x) i = get (r y) i ↔ get x (σ i) = get y (σ i)

theorem check_sound {L : List Row} {h : Hint} (ok : check L h = true) : Covered L := by
  unfold check at ok
  split at ok
  · contradiction
  next e he =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
      List.map_map] at ok
    obtain ⟨⟨⟨size, back⟩, sub⟩, sup⟩ := ok
    refine ⟨e, List.mem_of_getElem? he, perm h.2.1, change h.2.2.1 ∘ rearrange h.2.1,
      size, fun x => ⟨sup x, sub x⟩, ?_⟩
    intro x hx y hy i
    rw [← get_rearrange, ← get_rearrange]
    constructor
    · intro eq
      have inv := List.map_inj_left.mp back
      exact (congrArg (get · i) (inv x hx)).symm.trans
        ((change_congr h.2.2.2 eq).trans (congrArg (get · i) (inv y hy)))
    · exact change_congr h.2.2.1

def batch : List (List Row) → List Hint → Bool
  | [], [] => true
  | t :: ts, h :: hs => check t h && batch ts hs
  | _, _ => false

theorem batch_sound {ts : List (List Row)} {hs : List Hint} (ok : batch ts hs = true) :
    ∀ t ∈ ts, Covered t := by
  induction ts generalizing hs with
  | nil => simp
  | cons t ts ih =>
    cases hs with
    | nil => contradiction
    | cons h hs =>
      obtain ⟨hit, tail⟩ := Bool.and_eq_true_iff.mp ok
      intro u hu
      rcases List.mem_cons.mp hu with rfl | mem
      · exact check_sound hit
      · exact ih tail _ mem

end Hamming.Bridge
