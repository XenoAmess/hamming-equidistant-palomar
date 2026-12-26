module
public import Hamming.Planes

@[expose] public section
namespace Hamming.Mask

def full (k : ℕ) : ℕ := 2 ^ width k - 1

def sel (k r v : ℕ) : ℕ :=
  match r,v with
  | 0, 0 => plane k 0 0
  | 0, 1 => plane k 0 1
  | 0, 2 => plane k 0 2
  | 0, 3 => plane k 0 3
  | 0, 4 => plane k 0 4
  | 0, 5 => plane k 0 5
  | 0, 6 => plane k 0 6
  | 0, 7 => plane k 0 7
  | 1, 0 => plane k 1 0
  | 1, 1 => plane k 1 1
  | 1, 2 => plane k 1 2
  | 1, 3 => plane k 1 3
  | 1, 4 => plane k 1 4
  | 1, 5 => plane k 1 5
  | 1, 6 => plane k 1 6
  | 1, 7 => plane k 1 7
  | 2, 0 => plane k 2 0
  | 2, 1 => plane k 2 1
  | 2, 2 => plane k 2 2
  | 2, 3 => plane k 2 3
  | 2, 4 => plane k 2 4
  | 2, 5 => plane k 2 5
  | 2, 6 => plane k 2 6
  | 2, 7 => plane k 2 7
  | 3, 0 => plane k 3 0
  | 3, 1 => plane k 3 1
  | 3, 2 => plane k 3 2
  | 3, 3 => plane k 3 3
  | 3, 4 => plane k 3 4
  | 3, 5 => plane k 3 5
  | 3, 6 => plane k 3 6
  | 3, 7 => plane k 3 7
  | 4, 0 => plane k 4 0
  | 4, 1 => plane k 4 1
  | 4, 2 => plane k 4 2
  | 4, 3 => plane k 4 3
  | 4, 4 => plane k 4 4
  | 4, 5 => plane k 4 5
  | 4, 6 => plane k 4 6
  | 4, 7 => plane k 4 7
  | 5, 0 => plane k 5 0
  | 5, 1 => plane k 5 1
  | 5, 2 => plane k 5 2
  | 5, 3 => plane k 5 3
  | 5, 4 => plane k 5 4
  | 5, 5 => plane k 5 5
  | 5, 6 => plane k 5 6
  | 5, 7 => plane k 5 7
  | 6, 0 => plane k 6 0
  | 6, 1 => plane k 6 1
  | 6, 2 => plane k 6 2
  | 6, 3 => plane k 6 3
  | 6, 4 => plane k 6 4
  | 6, 5 => plane k 6 5
  | 6, 6 => plane k 6 6
  | 6, 7 => plane k 6 7
  | 7, 0 => plane k 7 0
  | 7, 1 => plane k 7 1
  | 7, 2 => plane k 7 2
  | 7, 3 => plane k 7 3
  | 7, 4 => plane k 7 4
  | 7, 5 => plane k 7 5
  | 7, 6 => plane k 7 6
  | 7, 7 => plane k 7 7
  | r,v => plane k r v

theorem sel_eq (k r v : ℕ) : sel k r v = plane k r v := by
  unfold sel
  split <;> rfl

def uses (k v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sel k n v ||| uses k v n

def available (k i : ℕ) : ℕ :=
  if i < k-3 then full k else uses k i k

def miss (x y : ℕ) : ℕ := if x = y then 0 else 1

-- Third-coordinate choices making this row a bad witness.
def accept (k r i j u v : ℕ) : ℕ :=
  let X := sel k r i
  let Y := sel k r j
  if i = j then
    if u = v then 0 else if u = 0 ∨ v = 0 then full k ^^^ X else full k
  else if u = v then
    if u = 0 then 0 else X ||| Y
  else
    let badX := if u = 0 ∨ u = v+1 then X else 0
    let badY := if v = 0 ∨ v = u+1 then Y else 0
    full k ^^^ (badX ||| badY)

def kill (k x y i z w j : ℕ) : List ℕ → List ℕ → ℕ → ℕ
  | a::A, b::B, r =>
    accept k r i j (miss x a + miss y b) (miss z a + miss w b) &&&
    kill k x y i z w j A B (r+1)
  | _, _, _ => available k i &&& available k j

def fits (k : ℕ) (A : List ℕ) (x : ℕ) : Bool := decide (x < k-3) || A.contains x

def probe (k : ℕ) (A B : List ℕ) (t : ℕ) : ℕ :=
  let x := t &&& 7
  let y := (t >>> 3) &&& 7
  let z := (t >>> 6) &&& 7
  let w := (t >>> 9) &&& 7
  let i := (t >>> 12) &&& 7
  let j := (t >>> 15) &&& 7
  if fits k A x && fits k B y && fits k A z && fits k B w then
    kill k x y i z w j A B 0
  else 0

def scan (k : ℕ) (A B : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, t => probe k A B t ||| scan k A B n (t >>> 18)

def check (k : ℕ) (A B : List ℕ) (t : ℕ) : Bool :=
  scan k A B (t &&& 255) (t >>> 8) == full k

end Hamming.Mask

namespace Hamming.Mask
abbrev Batch := List (List ℕ × ℕ)

def Done (k : ℕ) (A : List ℕ) (bs : List (List ℕ)) :=
  ∀ B ∈ bs, ∃ t, check k A B t = true

theorem merge {k : ℕ} {A : List ℕ} {l r : List (List ℕ)}
    (hl : Done k A l) (hr : Done k A r) : Done k A (l ++ r) := by
  intro B hb
  exact (List.mem_append.mp hb).elim (hl B) (hr B)

theorem via {k : ℕ} {A : List ℕ} {qs : Batch}
    (h : qs.all (fun p => check k A p.1 p.2) = true) : Done k A (qs.map Prod.fst) := by
  intro B hb
  obtain ⟨⟨b,t⟩,ht,rfl⟩ := List.mem_map.mp hb
  exact ⟨t, List.all_eq_true.mp h _ ht⟩
end Hamming.Mask
