module
public import Hamming.Automorph.Search
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace Hamming.Orbit
open Hamming.Automorph
open scoped Classical
noncomputable section

abbrev Pt (n : Row) := Point n.1 n.2.1 n.2.2
def encode {n : Row} (p : Pt n) : Row := (p.1.val, p.2.1.val, p.2.2.val)

def Respects (L : List Row) (n : Row) (σ : Equiv.Perm Axis) (f : Fin L.length → Pt n) : Prop :=
  ∀ (i j : Fin L.length) (k : Axis),
    get (encode (n:=n) (f i)) k = get (encode (n:=n) (f j)) k ↔
    get (L.get i) (σ k) = get (L.get j) (σ k)

abbrev Presented (L : List Row) (n : Row) (σ : Equiv.Perm Axis) :=
  {f // Respects L n σ f}

abbrev Presentation (L : List Row) (n : Row) :=
  Σ σ, Presented L n σ

def image {L : List Row} {n : Row} (p : Presentation L n) : Finset (Pt n) :=
  Finset.univ.image p.2.val

def Survives {n : Row} (m : Row) (S : Finset (Pt n)) : Prop :=
  ∀ x y, Inside m.1 m.2.1 m.2.2 x → Inside m.1 m.2.1 m.2.2 y →
    ∃ z ∈ S, x = encode (n:=n) z ∨ y = encode (n:=n) z ∨
      D x (encode (n:=n) z) = D y (encode (n:=n) z)

end
end Hamming.Orbit
