module
public import Hamming.Model
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace Hamming.Automorph

noncomputable instance permFintype (n : ℕ) : Fintype (Equiv.Perm (Fin n)) :=
  Fintype.ofInjective (fun g => ⇑g) (fun _ _ h => Equiv.ext (congrFun h))

abbrev Axis := Fin 3
abbrev Order := Axis × Axis × Axis

def indices : List Order := [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]

def get (x : Row) (i : Axis) : ℕ :=
  if i.val = 0 then x.1 else if i.val = 1 then x.2.1 else x.2.2

def turn (p : Order) (x : Row) : Row := (get x p.1, get x p.2.1, get x p.2.2)

abbrev Match := Row × Row

def test (x y : Row) (h : Match) : Bool :=
  ((x.1 == h.1.1) == (y.1 == h.2.1)) &&
  ((x.2.1 == h.1.2.1) == (y.2.1 == h.2.2.1)) &&
  ((x.2.2 == h.1.2.2) == (y.2.2 == h.2.2.2))

def paths : List Row → List Row → List Match → List (List Row)
  | [], _, _ => [[]]
  | x :: X, Y, H => (Y.filter fun y => H.all (test x y)).flatMap fun y =>
      (paths X (Y.erase y) ((x,y)::H)).map (y :: ·)

def count : List Row → List Row → List Match → ℕ
  | [], _, _ => 1
  | x :: X, Y, H => (Y.map fun y =>
      if H.all (test x y) then count X (Y.erase y) ((x,y)::H) else 0).sum

def order (L : List Row) : ℕ :=
  (indices.map fun p => count (L.map (turn p)) L []).sum

/-- For output axis k its source axis is p.1 k. The row at source index i
is carried to the row at target index p.2 i. -/
def Preserves (L : List Row) (p : Equiv.Perm Axis × Equiv.Perm (Fin L.length)) : Prop :=
  ∀ (i j : Fin L.length) (k : Axis),
    get (L.get i) (p.1 k) = get (L.get j) (p.1 k) ↔
      get (L.get (p.2 i)) k = get (L.get (p.2 j)) k

abbrev Stabilizer (L : List Row) :=
  {p : Equiv.Perm Axis × Equiv.Perm (Fin L.length) // Preserves L p}

end Hamming.Automorph
