module
public import Hamming.Bridge.Check

@[expose] public section
/-!
A list with a certificate represents a point set after undoing the
normalization. A cyclic change of the box axes is absorbed in the choice
of the frame of a presentation.
-/

namespace Hamming.Bridge
open Orbit Automorph

variable {a b c k : ℕ} {S : Finset (Point a b c)}

def Realized (S : Finset (Point a b c)) (k : ℕ) : Prop :=
  ∃ e ∈ Realize.table, ∃ p : Presentation e.rows (a,b,c), image p = S ∧ e.rows.length = k

theorem realize_of_renamed {L : List Row} (h : Covered L) (origin : Renamed S L)
    (size : S.card = k) : Realized S k := by
  obtain ⟨e, he, σ, r, len, mem, axes⟩ := h
  obtain ⟨f,g,j,_,_,_,p⟩ := origin
  let ρ (z : Point a b c) : Row := (f z.1.val, g z.2.1.val, j z.2.2.val)
  have inj : Function.Injective ρ := by
    intro x y eq
    simpa only [ρ, Prod.ext_iff, Equiv.apply_eq_iff_eq, Fin.val_eq_val] using eq
  have key (x y : Point a b c) (u : Axis) :
      get (encode (n:=(a,b,c)) x) u = get (encode (n:=(a,b,c)) y) u ↔
        get (ρ x) u = get (ρ y) u := by
    rcases cases_axis u with rfl | rfl | rfl
    · exact f.apply_eq_iff_eq.symm
    · exact g.apply_eq_iff_eq.symm
    · exact j.apply_eq_iff_eq.symm
  have belongs (i : Fin e.rows.length) :
      ∃ z ∈ S, ρ z = r (e.rows.get i) := by
    have m := (mem _).mpr (List.mem_map_of_mem (f := r) (e.rows.get_mem i))
    obtain ⟨z, hz, eq⟩ := List.mem_map.mp (p.mem_iff.mp m)
    exact ⟨z, Finset.mem_toList.mp hz, eq⟩
  choose F hF eq using belongs
  have resp : Respects e.rows (a,b,c) σ F := by
    intro i j u
    rw [key, eq i, eq j]
    exact axes _ (e.rows.get_mem i) _ (e.rows.get_mem j) u
  refine ⟨e, he, ⟨σ, F, resp⟩, ?_, ?_⟩
  · change Finset.univ.image F = S
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hF i
    · intro hx
      have m : ρ x ∈ L := p.mem_iff.mpr (List.mem_map_of_mem (Finset.mem_toList.mpr hx))
      obtain ⟨y, hy, z⟩ := List.mem_map.mp ((mem _).mp m)
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hy
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, inj ((eq i).trans z)⟩
  · rw [len, p.length_eq, List.length_map, Finset.length_toList, size]

def rotate (z : Point a b c) : Point b c a := (z.2.1, z.2.2, z.1)

theorem rotated (he : Equalizes S) (hk : S.card = k) :
    Equalizes (S.image rotate) ∧ (S.image rotate).card = k := by
  have inj : Function.Injective (rotate (a := a) (b := b) (c := c)) := by
    rintro ⟨u,v,w⟩ ⟨x,y,z⟩ e
    simp only [rotate, Prod.mk.injEq] at e ⊢
    exact ⟨e.2.2,e.1,e.2.1⟩
  refine ⟨?_, (Finset.card_image_of_injective _ inj).trans hk⟩
  intro x hx y hy n
  have outside (x : Point b c a) (hx : x ∉ S.image rotate) :
      rotate (rotate x) ∉ S :=
    fun h => hx (Finset.mem_image_of_mem rotate h)
  have ne : rotate (rotate x) ≠ rotate (rotate y) := fun e => n (congrArg rotate e)
  obtain ⟨z,hz,eq⟩ := he _ (outside x hx) _ (outside y hy) ne
  refine ⟨_, Finset.mem_image_of_mem rotate hz, ?_⟩
  simpa [dist, rotate, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using! eq

theorem realized_of_rotated (h : Realized (S.image rotate) k) : Realized S k := by
  obtain ⟨e, he, ⟨σ,F,resp⟩, hF, size⟩ := h
  let G (i : Fin e.rows.length) := rotate (rotate (F i))
  have good : Respects e.rows (a,b,c) ((perm 4).trans σ) G := by
    intro i j u
    rcases cases_axis u with rfl | rfl | rfl
    · exact resp i j 2
    · exact resp i j 0
    · exact resp i j 1
  refine ⟨e, he, ⟨_, G, good⟩, ?_, size⟩
  change Finset.univ.image F = S.image rotate at hF
  let back (x : Point b c a) := rotate (rotate x)
  have equality := congrArg (Finset.image back) hF
  rw [Finset.image_image, Finset.image_image] at equality
  change Finset.univ.image G = Finset.image id S at equality
  rw [Finset.image_id] at equality
  exact equality

end Hamming.Bridge
