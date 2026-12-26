module
public import Hamming.FormulaDef

@[expose] public section
namespace Hamming.Formula

/-- All 219 stabilizer orders divide this common denominator. -/
def scale : ℕ := 2304

abbrev Flags := Bool × Bool × Bool

def spare (v s : Row) : Flags :=
  (decide (s.1 < v.1), decide (s.2.1 < v.2.1), decide (s.2.2 < v.2.2))

def weight (u s : Row) : ℕ :=
  u.1.choose s.1 * u.2.1.choose s.2.1 * u.2.2.choose s.2.2

/-- A summand uses the old box for the binomial factors and the new box
for the spare-letter flags. The coefficient is scaled by the denominator. -/
structure Part where
  support : Row
  coeff : Flags → ℕ

def evalPart (u v : Row) (p : Part) : ℕ :=
  weight u p.support * p.coeff (spare v p.support)

def factorials (s : Row) : ℕ :=
  s.1.factorial * s.2.1.factorial * s.2.2.factorial

def factor (t : Realize.Entry) (f : Flags) : ℕ :=
  if Realize.accepts t (Realize.mask f.1 f.2.1 f.2.2) then
    (scale / t.group) * factorials t.support
  else 0

/-- These six assignments are in the order of Changes.orientations.
The permutation of the support is inverse to that of the flags. -/
def assignments (t : Realize.Entry) : List Part :=
  let (a,b,c) := t.support
  [⟨(a,b,c), fun (x,y,z) => factor t (x,y,z)⟩,
   ⟨(a,c,b), fun (x,y,z) => factor t (x,z,y)⟩,
   ⟨(b,a,c), fun (x,y,z) => factor t (y,x,z)⟩,
   ⟨(c,a,b), fun (x,y,z) => factor t (y,z,x)⟩,
   ⟨(b,c,a), fun (x,y,z) => factor t (z,x,y)⟩,
   ⟨(c,b,a), fun (x,y,z) => factor t (z,y,x)⟩]

def fromTable (t : Changes.Term) : Part :=
  ⟨Changes.size t, fun f =>
    if Changes.fits (!f.1) t.2.1 && Changes.fits (!f.2.1) t.2.2.1 &&
      Changes.fits (!f.2.2) t.2.2.2 then scale * t.1 else 0⟩

def source (k : ℕ) : List Part :=
  (Realize.table.filter fun t => t.rows.length == k).flatMap assignments

def target (k : ℕ) : List Part := (Changes.table (k - 4)).map fromTable

def totalCoeff (parts : List Part) (s : Row) (f : Flags) : ℕ :=
  ((parts.filter fun p => p.support == s).map fun p => p.coeff f).sum

/-- Every side of the new box has order at least k-4. Thus a smaller
support necessarily leaves spare letters. -/
def agrees (k : ℕ) : Bool :=
  ((source k).all fun p => (Changes.termSupports k).contains p.support) &&
  (Changes.termSupports k).all fun s =>
    decide (∀ x y z : Bool, (k - 4 ≤ s.1 ∨ x = true) →
      (k - 4 ≤ s.2.1 ∨ y = true) → (k - 4 ≤ s.2.2 ∨ z = true) →
        totalCoeff (source k) s (x,y,z) = totalCoeff (target k) s (x,y,z))

end Hamming.Formula
