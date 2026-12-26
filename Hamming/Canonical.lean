module
public import Hamming.Partition
public import Hamming.Automorph.Correct
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace Hamming.Canonical

open Partition
open scoped Classical

noncomputable section

variable {k : ℕ}

/-- A triple of partitions, represented by arbitrary natural-number labels. -/
abbrev Board (k : ℕ) := Fin 3 → Fin k → ℕ

abbrev OrderPair (k : ℕ) := Equiv.Perm (Fin 3) × Equiv.Perm (Fin k)

def turn (A : Board k) (u : OrderPair k) : Board k :=
  fun c i => A (u.1 c) (u.2 i)

def SameBlocks (A B : Board k) : Prop :=
  ∀ c i j, A c i = A c j ↔ B c i = B c j

/-- One common row permutation and an arbitrary permutation of the three columns. -/
def Iso (A B : Board k) : Prop := ∃ u, SameBlocks (turn A u) B

def support (f : Fin k → ℕ) : ℕ := (Finset.univ.image f).card

def mass (f : Fin k → ℕ) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun j => f j = f i).card

def Consecutive (f : Fin k → ℕ) : Prop :=
  ∀ i j l, i ≤ j → j ≤ l → f i = f l → f i = f j

/-- The weak inequalities impose no tie-breaker. Positions inside a block are free. -/
def Ordered (A : Board k) : Prop :=
  Monotone (fun c => support (A c)) ∧ Antitone (mass (A 0)) ∧ Consecutive (A 0)

private theorem support_eq {f g : Fin k → ℕ} (h : ∀ i j, f i = f j ↔ g i = g j) :
    support f = support g := by
  let r (x : ℕ) (hx : x ∈ Finset.univ.image f) := Classical.choose (Finset.mem_image.mp hx)
  have hr x hx : f (r x hx) = x := (Classical.choose_spec (Finset.mem_image.mp hx)).2
  refine Finset.card_bij (fun x hx => g (r x hx)) ?_ ?_ ?_
  · exact fun _ _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro x hx y hy e
    exact (hr x hx).symm.trans (((h _ _).mpr e).trans (hr y hy))
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    have hi := Finset.mem_image_of_mem f (Finset.mem_univ i)
    exact ⟨f i,hi,(h _ i).mp (hr _ hi)⟩

private theorem ordered_congr {A B : Board k} (h : SameBlocks A B) :
    Ordered A ↔ Ordered B := by
  have s (c) : support (A c) = support (B c) := support_eq (h c)
  have m : mass (A 0) = mass (B 0) := by
    funext i
    simp only [mass, h 0]
  simp only [Ordered, s, m, Consecutive, h 0]

/-- The first column admits a consecutive block layout for every tied column order. -/
theorem layout (A : Board k) (p : Equiv.Perm (Fin 3))
    (hp : Monotone (fun c => support (A (p c)))) :
    ∃ q : Equiv.Perm (Fin k), Ordered (turn A (p,q)) := by
  let f := A (p 0)
  let R : Rel k := fun i j => f i = f j
  obtain ⟨n,D,q,_,mono,anti,h⟩ := ordered_layout R
    ⟨fun _ => rfl,fun e => Eq.symm e,fun a b => Eq.trans a b⟩
  have same (i j) : turn A (p,q) 0 i = turn A (p,q) 0 j ↔ D i = D j := by
    change pull q R i j ↔ Same D i j
    rw [h]
  have m (i) : mass (turn A (p,q) 0) i = size D (D i) := by
    simp only [mass, same, size, fiber]
  have s (c) : support (turn A (p,q) c) = support (A (p c)) := by
    unfold support
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, turn]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨q i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨q.symm i,by rw [q.apply_symm_apply]⟩
  refine ⟨q,?_,?_,?_⟩
  · intro i j ij
    exact (s i).trans_le ((hp ij).trans_eq (s j).symm)
  · intro i j ij
    rw [m,m]
    exact anti (mono ij)
  · intro i j l ij jl e
    exact (same i j).mpr (le_antisymm (mono ij) ((mono jl).trans_eq ((same i l).mp e).symm))

theorem ordered_exists (A : Board k) : ∃ u, Ordered (turn A u) := by
  let f (c) := support (A c)
  obtain ⟨q,h⟩ := layout A (Tuple.sort f) (Tuple.monotone_sort f)
  exact ⟨_,h⟩

/-- Each letter receives its index in the order of first appearance, starting at zero. -/
def Names (f w : Fin k → ℕ) : Prop :=
  Growth w ∧ ∀ i j, w i = w j ↔ f i = f j

def nameByFirst (f : Fin k → ℕ) : Fin k → ℕ :=
  if h : ∃ w, Names f w then Classical.choose h else f

theorem naming (f : Fin k → ℕ) : Names f (nameByFirst f) ∧
    ∀ w, Names f w → nameByFirst f = w := by
  have e : ∃! w, Names f w :=
    unique_word (fun i j => f i = f j)
      ⟨fun _ => rfl,fun h => Eq.symm h,fun a b => Eq.trans a b⟩
  have hn : Names f (nameByFirst f) := by
    rw [nameByFirst, dite_eq_left e.exists]
    exact Classical.choose_spec e.exists
  exact ⟨hn,fun _ hw => e.unique hn hw⟩

def normalize (A : Board k) : Board k := fun c => nameByFirst (A c)

def concatenate (A : Board k) : List ℕ :=
  List.ofFn (A 0) ++ (List.ofFn (A 1) ++ List.ofFn (A 2))

def record (A : Board k) : List ℕ := concatenate (normalize A)

theorem concatenate_injective : Function.Injective (@concatenate k) := by
  intro A B h
  obtain ⟨h0,h12⟩ := List.append_inj h (by simp)
  obtain ⟨h1,h2⟩ := List.append_inj h12 (by simp)
  funext c
  rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) c with rfl | rfl | rfl
  · exact List.ofFn_injective h0
  · exact List.ofFn_injective h1
  · exact List.ofFn_injective h2

theorem record_iff (A B : Board k) : record A = record B ↔ SameBlocks A B := by
  constructor
  · intro h c i j
    have h' := congrFun (concatenate_injective h) c
    change nameByFirst (A c) = nameByFirst (B c) at h'
    rw [← (naming (A c)).1.2 i j, h', (naming (B c)).1.2]
  · intro h
    apply congrArg concatenate
    funext c
    exact (naming (A c)).2 _ ⟨(naming (B c)).1.1,
      fun i j => ((naming (B c)).1.2 i j).trans (h c i j).symm⟩

def admissible (A : Board k) : Finset (OrderPair k) :=
  Finset.univ.filter fun u => Ordered (turn A u)

def words (A : Board k) : Finset (List ℕ) :=
  (admissible A).image fun u => record (turn A u)

def canon (A : Board k) : List ℕ :=
  if h : (words A).Nonempty then (words A).min' h else []

theorem mem_words (A : Board k) (w : List ℕ) :
    w ∈ words A ↔ ∃ u, Ordered (turn A u) ∧ record (turn A u) = w := by
  simp only [words, Finset.mem_image, admissible, Finset.mem_filter, Finset.mem_univ, true_and]

theorem least (A : Board k) :
    (∃ u, Ordered (turn A u) ∧ record (turn A u) = canon A) ∧
    ∀ u, Ordered (turn A u) → canon A ≤ record (turn A u) := by
  obtain ⟨u,h⟩ := ordered_exists A
  have ne : (words A).Nonempty := ⟨_,(mem_words A _).mpr ⟨u,h,rfl⟩⟩
  rw [canon, dite_eq_left ne]
  exact ⟨(mem_words A _).mp (Finset.min'_mem _ ne),
    fun v hv => Finset.min'_le _ _ ((mem_words A _).mpr ⟨v,hv,rfl⟩)⟩

/-- Precompose a fixed ordering by a varying pair of permutations. -/
def precompose (u : OrderPair k) : OrderPair k ≃ OrderPair k where
  toFun v := (v.1.trans u.1, v.2.trans u.2)
  invFun v := (v.1.trans u.1.symm, v.2.trans u.2.symm)
  left_inv v := by simp [Equiv.trans_assoc]
  right_inv v := by simp [Equiv.trans_assoc]

theorem transport {A B : Board k} {u : OrderPair k} (h : SameBlocks (turn A u) B)
    (v : OrderPair k) :
    (Ordered (turn A (precompose u v)) ↔ Ordered (turn B v)) ∧
    record (turn A (precompose u v)) = record (turn B v) := by
  have ht : SameBlocks (turn A (precompose u v)) (turn B v) :=
    fun c i j => h (v.1 c) (v.2 i) (v.2 j)
  exact ⟨ordered_congr ht, (record_iff _ _).mpr ht⟩

theorem words_iso {A B : Board k} (h : Iso A B) : words A = words B := by
  obtain ⟨u,hu⟩ := h
  ext w
  rw [mem_words, mem_words]
  constructor
  · rintro ⟨v,hv,e⟩
    obtain ⟨z,rfl⟩ := (precompose u).surjective v
    exact ⟨z,(transport hu z).1.mp hv,(transport hu z).2.symm.trans e⟩
  · rintro ⟨v,hv,e⟩
    exact ⟨precompose u v,(transport hu v).1.mpr hv,(transport hu v).2.trans e⟩

private theorem undo {A B : Board k} {u v : OrderPair k}
    (h : SameBlocks (turn A u) (turn B v)) :
    SameBlocks (turn A (precompose u (v.1.symm,v.2.symm))) B := by
  intro c i j
  have ht := h (v.1.symm c) (v.2.symm i) (v.2.symm j)
  simp only [turn,Equiv.apply_symm_apply] at ht
  exact ht

/-- Equality of canonical words classifies triples of unlabelled partitions. -/
theorem canon_iff (A B : Board k) : canon A = canon B ↔ Iso A B := by
  constructor
  · intro h
    obtain ⟨u,_,e⟩ := (least A).1
    obtain ⟨v,_,f⟩ := (least B).1
    exact ⟨_,undo ((record_iff _ _).mp (e.trans (h.trans f.symm)))⟩
  · intro h
    unfold canon
    rw [words_iso h]

theorem length_canon (A : Board k) : (canon A).length = 3 * k := by
  obtain ⟨u,_,e⟩ := (least A).1
  rw [← e]
  simp only [record,concatenate,List.length_append,List.length_ofFn]
  omega

theorem canon_iff_any {l : ℕ} (A : Board k) (B : Board l) :
    canon A = canon B ↔ ∃ h : k = l, Iso A (h.symm ▸ B) := by
  constructor
  · intro h
    have e : 3 * k = 3 * l := by rw [← length_canon A,← length_canon B,h]
    have : k = l := by omega
    subst l
    exact ⟨rfl,(canon_iff A B).mp h⟩
  · rintro ⟨rfl,h⟩
    exact (canon_iff A B).mpr h

/-- Count permutation pairs, allowing simultaneous symmetries of rows and columns. -/
def stabilizer (A : Board k) : Finset (OrderPair k) :=
  Finset.univ.filter fun u => SameBlocks (turn A u) A

def occurrences (A : Board k) (w : List ℕ) : Finset (OrderPair k) :=
  (admissible A).filter fun u => record (turn A u) = w

/-- Postcompose a fixed ordering by a varying symmetry. -/
def postcompose (u : OrderPair k) : OrderPair k ≃ OrderPair k where
  toFun v := (u.1.trans v.1, u.2.trans v.2)
  invFun v := (u.1.symm.trans v.1, u.2.symm.trans v.2)
  left_inv v := by simp [← Equiv.trans_assoc]
  right_inv v := by simp [← Equiv.trans_assoc]

theorem coset (A : Board k) (u : OrderPair k) (hu : Ordered (turn A u)) (v : OrderPair k) :
    v ∈ stabilizer A ↔ postcompose u v ∈ occurrences A (record (turn A u)) := by
  simp only [stabilizer, occurrences, admissible, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨(transport h u).1.mpr hu,(transport h u).2⟩
  · rintro ⟨_,e⟩ c i j
    have h : SameBlocks (turn (turn A v) u) (turn A u) := (record_iff _ _).mp e
    have ht := h (u.1.symm c) (u.2.symm i) (u.2.symm j)
    simp only [turn,Equiv.apply_symm_apply] at ht
    exact ht

theorem multiplicity (A : Board k) {w : List ℕ} (hw : w ∈ words A) :
    (occurrences A w).card = (stabilizer A).card := by
  obtain ⟨u,hu,rfl⟩ := (mem_words A w).mp hw
  exact (Finset.card_equiv (postcompose u) (coset A u hu)).symm

theorem canon_multiplicity (A : Board k) :
    (occurrences A (canon A)).card = (stabilizer A).card :=
  multiplicity A ((mem_words A _).mpr (least A).1)

def columns (L : List Row) : Board L.length :=
  fun c i => Automorph.get (L.get i) c

/-- The catalogue uses the forward row map, while a row ordering uses its inverse. -/
theorem canon_stabilizer (L : List Row) :
    (occurrences (columns L) (canon (columns L))).card =
      Fintype.card (Automorph.Stabilizer L) := by
  let flip : OrderPair L.length ≃ OrderPair L.length :=
    ⟨fun u => (u.1,u.2.symm),fun u => (u.1,u.2.symm),fun _ => rfl,fun _ => rfl⟩
  rw [canon_multiplicity, Fintype.card_subtype]
  apply Finset.card_equiv flip
  intro u
  simp only [stabilizer,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h i j c
    have ht := h c (u.2.symm i) (u.2.symm j)
    simp only [turn,Equiv.apply_symm_apply] at ht
    exact ht
  · intro h c i j
    have ht := h (u.2 i) (u.2 j) c
    change Automorph.get (L.get (u.2 i)) (u.1 c) = Automorph.get (L.get (u.2 j)) (u.1 c) ↔
      Automorph.get (L.get (u.2.symm (u.2 i))) c = Automorph.get (L.get (u.2.symm (u.2 j))) c at ht
    rw [u.2.symm_apply_apply,u.2.symm_apply_apply] at ht
    exact ht

theorem canon_order {L : List Row} (nd : L.Nodup) :
    (occurrences (columns L) (canon (columns L))).card = Automorph.order L :=
  (canon_stabilizer L).trans (Automorph.card_eq_order nd)

end

end Hamming.Canonical
