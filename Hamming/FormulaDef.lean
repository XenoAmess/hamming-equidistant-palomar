module
public import Hamming.Realize.Check
public import Hamming.Automorph.Search
public import Hamming.Differences
public import Hamming.Agreement

@[expose] public section
namespace Hamming.Formula

def orders (n : Row) (σ : Equiv.Perm (Fin 3)) : Row :=
  (Automorph.get n (σ.symm 0), Automorph.get n (σ.symm 1), Automorph.get n (σ.symm 2))

def countAt (t : Realize.Entry) (u v : Row) : ℕ :=
  if Realize.fit t v.1 v.2.1 v.2.2 then
    u.1.descFactorial t.support.1 * u.2.1.descFactorial t.support.2.1 *
      u.2.2.descFactorial t.support.2.2
  else 0

def presentations (t : Realize.Entry) (old new : Row) : ℕ :=
  (((Changes.orientations old).zip (Changes.orientations new)).map fun p =>
    countAt t p.1 p.2).sum

def minSide (x : Row) : ℕ := min (min x.1 x.2.1) x.2.2

def axis (x y : ℕ) (l : Changes.Letter) : ℕ :=
  Sum.casesOn l (fun r => x.choose r.val) (fun r => if x = r.val ∧ y = r.val then 1 else 0)

def surviving (u v : Row) : ℕ :=
  ((Changes.table (minSide u)).map fun t =>
    t.1 * axis u.1 v.1 t.2.1 * axis u.2.1 v.2.1 t.2.2.1 *
      axis u.2.2 v.2.2 t.2.2.2).sum

def weighted (u v : Row) : ℕ :=
  (Realize.table.map fun t =>
    if t.rows.length = value (minSide u) (minSide u) (minSide u)
    then presentations t u v / t.group else 0).sum

end Hamming.Formula
