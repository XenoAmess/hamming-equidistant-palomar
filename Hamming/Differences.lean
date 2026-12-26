module
public import Hamming.TransitionTable

@[expose] public section
namespace Hamming.Changes

/-- Forward difference order i on an unbounded axis lowers the binomial index by i. -/
def basis (x i : ℕ) : Letter → ℕ
  | .inl r => if i ≤ r.val then x.choose (r.val-i) else 0
  | .inr r => if i = 0 ∧ x = r.val then 1 else 0

theorem step {x : ℕ} (h : 7 ≤ x) (i : ℕ) (s : Letter) :
    basis (x+1) i s = basis x i s + basis x (i+1) s := by
  cases s with
  | inr r => simp [basis, show x+1 ≠ r.val by omega, show x ≠ r.val by omega]
  | inl r =>
    simp only [basis]
    by_cases hi : i < r.val
    · rw [ite_eq_left (show i ≤ r.val by omega), ite_eq_left (show i+1 ≤ r.val by omega),
        ite_eq_left (show i ≤ r.val by omega), show r.val-i = (r.val-(i+1))+1 by omega, Nat.choose_succ_succ, Nat.add_comm]
    · by_cases he : i = r.val
      · subst i; simp
      · simp [show ¬ i ≤ r.val by omega, show ¬ i+1 ≤ r.val by omega]

def sumTerms (T : List Term) (x y n i j h : ℕ) : ℕ :=
  (T.map fun t => t.1 * basis x i t.2.1 * basis y j t.2.2.1 * basis n h t.2.2.2).sum

def F (x y n i j h : ℕ) : ℕ :=
  sumTerms (table (min (min x y) n)) x y n i j h

def count (x y n : ℕ) : ℕ := F x y n 0 0 0

theorem above (x i : ℕ) (hi : 9 < i) (s : Letter) : basis x i s = 0 := by
  cases s <;> simp only [basis] <;> split <;> omega

theorem zero (x y n i j h : ℕ) (big : 9 < i ∨ 9 < j ∨ 9 < h) :
    F x y n i j h = 0 := by
  apply List.sum_eq_zero
  intro t ht
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp ht
  rcases big with e|e|e <;> simp [above _ _ e]

theorem sx {x y n : ℕ} (hx : 7 ≤ x) (i j h : ℕ) :
    F (x+1) y n i j h = F x y n i j h + F x y n (i+1) j h := by
  have e : table (min (min (x+1) y) n) = table (min (min x y) n) := by
    unfold table; split_ifs <;> first | rfl | omega
  unfold F sumTerms
  rw [e]
  simp only [step hx, Nat.mul_add, Nat.add_mul, List.sum_map_add]

theorem sy {x y n : ℕ} (hy : 7 ≤ y) (i j h : ℕ) :
    F x (y+1) n i j h = F x y n i j h + F x y n i (j+1) h := by
  have e : table (min (min x (y+1)) n) = table (min (min x y) n) := by
    unfold table; split_ifs <;> first | rfl | omega
  unfold F sumTerms
  rw [e]
  simp only [step hy, Nat.mul_add, Nat.add_mul, List.sum_map_add]

theorem sn {x y n : ℕ} (hn : 7 ≤ n) (i j h : ℕ) :
    F x y (n+1) i j h = F x y n i j h + F x y n i j (h+1) := by
  have e : table (min (min x y) (n+1)) = table (min (min x y) n) := by
    unfold table; split_ifs <;> first | rfl | omega
  unfold F sumTerms
  rw [e]
  simp only [step hn, Nat.mul_add, List.sum_map_add]

def falls (x y n : ℕ) : Bool :=
  (n == 3 && min x y == 3) || (n == 6 && 7 ≤ min x y)

def verify (down : Bool) (d u v : ℕ) : Bool :=
  let (p,q) := if down then (v,u) else (u,v)
  if d == 0 then p < q else p ≤ q

def good (x y n i j h : ℕ) : Bool :=
  verify (falls x y n) (i+j+h) (F x y n i j h) (F x y (n+1) i j h)

def orders (x : ℕ) := List.range (if 7 ≤ x then 10 else 1)

def check (x y n : ℕ) : Bool :=
  (orders x).all fun i => (orders y).all fun j => (orders n).all fun h => good x y n i j h

end Hamming.Changes

namespace Hamming.Changes
def sides : List ℕ := [3,4,5,6,7]

def slice (x : ℕ) := sides.all fun y => sides.all fun n => check x y n
end Hamming.Changes
