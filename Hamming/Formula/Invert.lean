module
public import Hamming.Formula.Boolean
public import Hamming.Formula.Census

@[expose] public section
namespace Hamming.Formula

open Changes (Profile fixed)

def exhausted (e : ℕ) : Finset (Fin 3) :=
  Finset.univ.filter fun i => e.testBit i.val

def encodeSubset (x : Finset (Fin 3)) : ℕ :=
  Realize.mask (decide (0 ∈ x)) (decide (1 ∈ x)) (decide (2 ∈ x))

/-- Invert the prescribed-support counts directly, without template weights. -/
def recovered (p : Profile) (e : ℕ) : ℤ :=
  coefficient (fun x => valueAt p (encodeSubset x)) (exhausted e)

abbrev Signature := ℤ × (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)

def signature (t : Changes.Term) : Signature :=
  let letter (l : Changes.Letter) := (Changes.side l, !Changes.fits false l)
  (t.1, letter t.2.1, letter t.2.2.1, letter t.2.2.2)

def recoverTerms (p : Profile) (e : ℕ) : List Signature :=
  let d := recovered p e
  let x := (p.2.1.1, e.testBit 0)
  let y := (p.2.1.2.1, e.testBit 1)
  let z := (p.2.1.2.2, e.testBit 2)
  if d = 0 then [] else
    [(d,x,y,z),(d,x,z,y),(d,y,x,z),(d,y,z,x),(d,z,x,y),(d,z,y,x)]

def rebuild (k : ℕ) : List Signature :=
  ((fixed.filter fun p => p.1 == k).flatMap fun p =>
    p.2.2.flatMap fun q => recoverTerms p q.1).eraseDups

set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem rebuild_eight : (rebuild 8).Perm (Changes.table8.map signature) := by decide +kernel

end Hamming.Formula
