module
public import Hamming.FixedSupports

@[expose] public section
namespace Hamming.Changes
set_option maxHeartbeats 0
set_option maxRecDepth 200000

abbrev Triple := ℕ × ℕ × ℕ
def side (l : Letter) : ℕ :=
  Sum.casesOn l (fun v => v.val) (fun v => v.val)

def fits (e : Bool) (l : Letter) : Bool :=
  Sum.casesOn l (fun _ => true) (fun _ => e)

def size (t : Term) : Triple := (side t.2.1,side t.2.2.1,side t.2.2.2)

def orientations (s : Triple) : List Triple :=
  let (i,j,k) := s
  [(i,j,k),(i,k,j),(j,i,k),(j,k,i),(k,i,j),(k,j,i)]

def predict (k : ℕ) (s : Triple) (e : ℕ) : ℕ :=
  ((table (k-4)).map fun t =>
    if size t == s && fits (e.testBit 0) t.2.1 && fits (e.testBit 1) t.2.2.1 &&
       fits (e.testBit 2) t.2.2.2 then t.1 else 0).sum

def checks (p : Profile) : Bool :=
  let k := p.1
  let s := p.2.1
  let M := p.2.2
  let legal := (List.range 8).filter fun e =>
    (!e.testBit 0 || k-4 ≤ s.1) && (!e.testBit 1 || k-4 ≤ s.2.1) &&
    (!e.testBit 2 || k-4 ≤ s.2.2)
  (M.map Prod.fst == legal) && M.all fun a => predict k s a.1 == a.2

def termSupports (k : ℕ) : List Triple := ((table (k-4)).map size).eraseDups

def censusSupports (k : ℕ) : List Triple :=
  ((fixed.filter (fun p => p.1 == k)).flatMap fun p => orientations p.2.1).eraseDups

def validate (k : ℕ) : Bool :=
  (termSupports k).all (censusSupports k).contains &&
  (censusSupports k).all (termSupports k).contains

theorem support_sets : validate 7 && validate 8 && validate 9 := by decide +kernel

theorem agreement : fixed.length = 22 ∧ (fixed.map (fun p => p.2.2.length)).sum = 137 ∧
    fixed.all checks = true := by decide +kernel

theorem at_support (p : Profile) (hp : p ∈ fixed) {e n : ℕ} (he : (e,n) ∈ p.2.2) :
    predict p.1 p.2.1 e = n := by
  have h := List.all_eq_true.mp agreement.2.2 p hp
  unfold checks at h
  simp only [Bool.and_eq_true] at h
  exact beq_iff_eq.mp (List.all_eq_true.mp h.2 _ he)

end Hamming.Changes
