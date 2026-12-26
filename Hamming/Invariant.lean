module
public import Hamming.Model

@[expose] public section
namespace Hamming.Template

abbrev Axis := Row → Row → Bool
def axes : List Axis := [fun x y => x.1 == y.1, fun x y => x.2.1 == y.2.1,
                         fun x y => x.2.2 == y.2.2]

/-- A common row reordering, with the three equality relations permuted.
Alphabet permutations in each column and axis permutations preserve this structure. -/
def Same (L M : List Row) : Prop :=
  ∃ (g : Row → Row) (σ : Axis → Axis), (L.map g).Perm M ∧ (axes.map σ).Perm axes ∧
    ∀ p ∈ axes, ∀ x ∈ L, ∀ y ∈ L, p (g x) (g y) = σ p x y

def weight (L : List Row) (x : Row) : ℕ :=
  (L.map fun y => 2 ^ (axes.map fun p => (p x y).toNat).sum).sum

def block (L : List Row) (p : Axis) (x : Row) : ℕ :=
  (L.map fun y => if p x y then weight L y else 0).sum

def moment (L : List Row) (p : Axis) : ℕ :=
  (L.map fun x => block L p x ^ 2).sum

def key (L : List Row) : ℕ := (axes.map fun p => moment L p ^ 2).sum

theorem invariant {L M : List Row} (h : Same L M) : key L = key M := by
  obtain ⟨g,σ,rows,cols,hit⟩ := h
  have weights (x) (hx : x ∈ L) : weight M (g x) = weight L x := by
    unfold weight
    rw [← (rows.map _).sum_eq, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y hy
    rw [← (cols.map (fun p => (p x y).toNat)).sum_eq, List.map_map]
    apply congrArg (fun n : ℕ => (2:ℕ)^n)
    apply congrArg List.sum
    exact List.map_congr_left fun p hp => congrArg Bool.toNat (hit p hp x hx y hy)
  have blocks (x) (hx : x ∈ L) (p) (hp : p ∈ axes) : block M p (g x) = block L (σ p) x := by
    unfold block
    rw [← (rows.map _).sum_eq, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y hy
    simp only [Function.comp_def, hit p hp x hx y hy, weights y hy]
  have moments (p) (hp : p ∈ axes) : moment M p = moment L (σ p) := by
    unfold moment
    rw [← (rows.map _).sum_eq, List.map_map]
    apply congrArg List.sum
    exact List.map_congr_left fun x hx => congrArg (fun n : ℕ => n^2) (blocks x hx p hp)
  unfold key
  rw [← (cols.map (fun p => moment L p ^ 2)).sum_eq, List.map_map]
  apply congrArg List.sum
  exact List.map_congr_left fun p hp => congrArg (fun n : ℕ => n^2) (moments p hp).symm

theorem separate {T : List (List Row)} (h : (T.map key).Nodup) :
    T.Pairwise (fun L M => ¬ Same L M) := by
  unfold List.Nodup at h
  exact (List.pairwise_map.mp h).imp fun ne e => ne (invariant e)

end Hamming.Template
