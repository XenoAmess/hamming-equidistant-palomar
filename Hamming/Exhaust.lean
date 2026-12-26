module
public import Hamming.Sound
public import Hamming.Normalize

@[expose] public section
namespace Hamming.Mask

def words : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n+1, m => (List.range (m+1)).flatMap fun i =>
    (words n (max m (i+1))).map (i :: ·)

theorem complete_aux (C L : List ℕ) (m : ℕ) (seen : ∀ j : ℕ, j ∈ L ↔ j < m)
    (rg : RG (L ++ C)) : C ∈ words C.length m ∧ (∀ i ∈ C, i < m + C.length) := by
  induction C generalizing L m with
  | nil => simp [words]
  | cons j C ih =>
    have hj : j ≤ m := by
      by_contra h
      exact Nat.lt_irrefl m ((seen m).mp (rg L j C rfl m (by omega)))
    have seen' (v : ℕ) : v ∈ L ++ [j] ↔ v < max m (j+1) := by
      simp only [List.mem_append, List.mem_singleton, seen]
      omega
    obtain ⟨he,hb⟩ := ih _ _ seen' (by simpa using rg)
    rw [List.length_cons, words]
    refine ⟨List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨C,he,rfl⟩⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    · have := hb x h
      omega

theorem complete {C : List ℕ} {k : ℕ} (rg : RG C) (len : C.length = k) :
    C ∈ words k 0 ∧ (∀ i ∈ C, i < k) := by
  subst k
  simpa using complete_aux C [] 0 (by simp) (by simpa)

def ordered : List ℕ → List ℕ → Bool
  | a::a'::A, b::b'::B =>
    (a != a' || decide (b ≤ b')) && ordered (a'::A) (b'::B)
  | _, _ => true

theorem ord {A B : List ℕ}
    (h : (A.zip B).Pairwise (fun x y => x.1 = y.1 → x.2 ≤ y.2)) :
    ordered A B = true := by
  induction A generalizing B with
  | nil => simp [ordered]
  | cons a A ih =>
    cases A with
    | nil => cases B <;> simp [ordered]
    | cons u A =>
      match B with
      | [] => rfl
      | [b] => rfl
      | b::v::B =>
        rw [List.zip_cons_cons, List.pairwise_cons] at h
        have h' : a = u → b ≤ v := h.1 (u,v) (by simp)
        rw [ordered, Bool.and_eq_true]
        exact ⟨by by_cases e : a = u <;> simp_all, ih h.2⟩

def first (k : ℕ) := (words k 0).filter fun A =>
  decide (A.Pairwise (· ≤ ·)) && A.all (· < 6) &&
    (List.range 5).all (fun i => decide (A.count (i+1) ≤ A.count i))

def second (k : ℕ) (A : List ℕ) := (words k 0).filter (ordered A)

def Closed (k : ℕ) (A : List ℕ) := Done k A (second k A)
def All (k : ℕ) := ∀ A ∈ first k, Closed k A

theorem assembled {k : ℕ} {A : List ℕ} {l : List (List ℕ)}
    (h : Done k A l) (e : (second k A == l) = true) : Closed k A := by
  unfold Closed
  rwa [beq_iff_eq.mp e]

theorem exclude {k a b c : ℕ} (cert : All k) (pos : 0 < k) (ha : k-3 ≤ a)
    (hb : k-3 ≤ b) (hc : k-3 ≤ c) (cap : a ≤ 6 ∨ k ≤ 6)
    (S : Finset (Point a b c)) (he : Equalizes S) (hk : S.card = k) : False := by
  obtain ⟨A,B,C,la,lb,lc,⟨rg,sorted,cnt⟩,rb,rc,order,ba,bb,bc,good⟩ :=
    normalize_sorted S he hk pos
  have h : A ∈ first k := by
    refine List.mem_filter.mpr ⟨(complete rg la).1, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
    refine ⟨⟨sorted, ?_⟩, fun i _ => cnt i _ (by omega)⟩
    intro i hi
    have := ba i hi
    have := (complete rg la).2 i hi
    omega
  have h' : B ∈ second k A := List.mem_filter.mpr ⟨(complete rb lb).1,ord order⟩
  obtain ⟨_,ok⟩ := cert A h B h'
  exact check_sound ha hb hc ba bb bc lc rc good ok
end Hamming.Mask
