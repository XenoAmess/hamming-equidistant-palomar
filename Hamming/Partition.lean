module
public import Hamming.Model
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace Hamming.Partition

variable {k n : ℕ}

abbrev Rel (k : ℕ) := Fin k → Fin k → Prop

/-- All smaller letters have occurred strictly earlier. -/
def Growth (w : Fin k → ℕ) : Prop :=
  ∀ i, ∀ x < w i, ∃ j < i, w j = x

def Encodes (R : Rel k) (w : Fin k → ℕ) : Prop :=
  ∀ i j, w i = w j ↔ R i j

private theorem exists_word (R : Rel k) (eq : Equivalence R) :
    ∃ w, Growth w ∧ Encodes R w := by
  classical
  induction k with
  | zero =>
    exact ⟨fun _ => 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    let U : Rel k := fun i j => R i.castSucc j.castSucc
    have eu : Equivalence U := ⟨fun _ => eq.refl _, fun h => eq.symm h, fun h g => eq.trans h g⟩
    obtain ⟨w,g,e⟩ := ih U eu
    have last : ∃ v : ℕ, (∀ i, w i = v ↔ R i.castSucc (Fin.last k)) ∧
        (∀ x < v, ∃ j, w j = x) := by
      by_cases old : ∃ i : Fin k, R i.castSucc (Fin.last k)
      · obtain ⟨i,h⟩ := old
        refine ⟨w i, fun j => (e j i).trans ?_, ?_⟩
        · exact ⟨fun p => eq.trans p h, fun p => eq.trans p (eq.symm h)⟩
        · intro x hx
          obtain ⟨j,_,hj⟩ := g i _ hx
          exact ⟨_,hj⟩
      · have missing : ∃ v, ¬∃ i, w i = v := by
          refine ⟨Finset.univ.sup w + 1, ?_⟩
          rintro ⟨i,hi⟩
          have : w i ≤ Finset.univ.sup w := Finset.le_sup (f := w) (Finset.mem_univ _)
          omega
        exact ⟨Nat.find missing, fun i =>
          ⟨fun h => (Nat.find_spec missing ⟨i,h⟩).elim,
           fun h => (old ⟨i,h⟩).elim⟩, fun _ hx => not_not.mp (Nat.find_min missing hx)⟩
    obtain ⟨v,hv,lt⟩ := last
    let f : Fin (k+1) → ℕ := Fin.lastCases v w
    refine ⟨f, ?_, ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last =>
        intro x hx
        obtain ⟨j,hj⟩ := lt x (by simpa [f] using hx)
        exact ⟨j.castSucc,Fin.castSucc_lt_last _,by simpa [f]⟩
      | cast i =>
        intro x hx
        obtain ⟨j,hj,hx⟩ := g i x (by simpa [f] using hx)
        exact ⟨j.castSucc,by simpa,by simpa [f]⟩
    · intro i j
      cases i using Fin.lastCases <;> cases j using Fin.lastCases
      · exact iff_of_true rfl (eq.refl _)
      · rename_i j
        simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact ⟨fun h => eq.symm ((hv j).mp h.symm),
          fun h => ((hv j).mpr (eq.symm h)).symm⟩
      · rename_i i
        simpa [f] using hv i
      · rename_i i j
        simpa [f,U] using e i j

/-- Every equivalence relation has exactly one restricted growth word. -/
theorem unique_word (R : Rel k) (eq : Equivalence R) :
    ∃! w, Growth w ∧ Encodes R w := by
  obtain ⟨w,g,e⟩ := exists_word R eq
  refine ⟨w,⟨g,e⟩,?_⟩
  rintro v ⟨p,q⟩
  funext i
  induction i using WellFounded.induction (show WellFounded ((· < ·) : Fin k → Fin k → Prop)
      from wellFounded_lt) with
  | h i ih =>
    rcases lt_trichotomy (v i) (w i) with h|h|h
    · obtain ⟨j,lt,eq⟩ := g i _ h
      exact eq.symm.trans ((e j i).mpr ((q j i).mp ((ih j lt).trans eq)))
    · exact h
    · obtain ⟨j,lt,eq⟩ := p i _ h
      exact ((q j i).mpr ((e j i).mp ((ih j lt).symm.trans eq))).symm.trans eq

/-- The consecutive fibers of the first column, ordered by their labels. -/
def fiber (A : Fin k → Fin n) (i : Fin n) := Finset.univ.filter fun x => A x = i

def size (A : Fin k → Fin n) (i : Fin n) := (fiber A i).card

def Same (A : Fin k → Fin n) : Rel k := fun x y => A x = A y

def Preserves (A : Fin k → Fin n) (p : Equiv.Perm (Fin k)) : Prop :=
  ∀ x y, A (p x) = A (p y) ↔ A x = A y

/-- The order isomorphism matches positions of equal offset. -/
def exchange (A : Fin k → Fin n) (i j : Fin n)
    (e : ↥(fiber A i) ≃o ↥(fiber A j)) (x : Fin k) : Fin k :=
  if h : x ∈ fiber A i then (e ⟨x,h⟩).val
  else if h : x ∈ fiber A j then (e.symm ⟨x,h⟩).val
  else x

/-- Products of adjacent within-block swaps and adjacent whole-block exchanges. -/
inductive Generated (A : Fin k → Fin n) : Equiv.Perm (Fin k) → Prop where
  | identity : Generated A (Equiv.refl _)
  | compose {p q} : Generated A p → Generated A q → Generated A (p.trans q)
  | inside (x y : Fin k) : x.val + 1 = y.val → A x = A y → Generated A (Equiv.swap x y)
  | across (i j : Fin n) (adj : i.val + 1 = j.val) (same : size A i = size A j)
      (e : ↥(fiber A i) ≃o ↥(fiber A j)) (p : Equiv.Perm (Fin k))
      (act : ⇑p = exchange A i j e) : Generated A p

def pull (p : Equiv.Perm (Fin k)) (R : Rel k) : Rel k := fun x y => R (p x) (p y)

private theorem full_swaps {α : Type} (f : Fin n → α)
    (interval : ∀ i j l, i ≤ j → j ≤ l → f i = f l → f i = f j)
    (P : Equiv.Perm (Fin n) → Prop) (one : P (.refl _))
    (compose : ∀ p q, P p → P q → P (p.trans q))
    (adjacent : ∀ i j : Fin n, i.val + 1 = j.val → f i = f j → P (Equiv.swap i j))
    (i j : Fin n) (eq : f i = f j) : P (Equiv.swap i j) := by
  have upper (d : ℕ) : ∀ x y : Fin n, x.val + d = y.val → f x = f y → P (Equiv.swap x y) := by
    induction d with
    | zero =>
      intro x y h _
      have e : x = y := by omega
      rw [e, Equiv.swap_self]
      exact one
    | succ d ih =>
      intro x y h hxy
      by_cases e : d = 0
      · exact adjacent _ _ (by omega) hxy
      let z : Fin n := ⟨x.val + d, by omega⟩
      have hz : z.val = x.val + d := rfl
      have hxz := interval x z y (by omega) (by omega) hxy
      have sxz := ih x z hz.symm hxz
      have szy := adjacent z y (by omega) (hxz.symm.trans hxy)
      have turn := compose _ _ (compose _ _ sxz szy) sxz
      have conj := Equiv.symm_trans_swap_trans z y (Equiv.swap x z)
      rw [Equiv.symm_swap, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (show y ≠ x by omega) (show y ≠ z by omega)] at conj
      rw [conj] at turn
      exact turn
  by_cases h : i ≤ j
  · exact upper (j.val-i.val) i j (by omega) eq
  rw [Equiv.swap_comm]
  exact upper (i.val-j.val) j i (by omega) eq.symm

private theorem swap_preserves {α : Type} {f : Fin n → α} {x y : Fin n}
    (h : f x = f y) (z : Fin n) : f (Equiv.swap x y z) = f z := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp_all

private theorem generate_by_adjacent {α : Type} (f : Fin n → α)
    (interval : ∀ i j l, i ≤ j → j ≤ l → f i = f l → f i = f j)
    (P : Equiv.Perm (Fin n) → Prop) (one : P (.refl _))
    (compose : ∀ p q, P p → P q → P (p.trans q))
    (adjacent : ∀ i j : Fin n, i.val + 1 = j.val → f i = f j → P (Equiv.swap i j))
    (p : Equiv.Perm (Fin n)) (pres : ∀ i, f (p i) = f i) : P p := by
  have swaps := full_swaps f interval P one compose adjacent
  have step (L : List (Fin n)) : ∀ q : Equiv.Perm (Fin n),
      (∀ i, f (q i) = f i) → (∀ i, i ∉ L → q i = i) → P q := by
    induction L with
    | nil =>
      intro q _ hq
      have eq : q = Equiv.refl _ := Equiv.ext (fun x => hq x (by simp))
      rwa [eq]
    | cons x L ih =>
      intro q hq outside
      let t := Equiv.swap (q x) x
      have h : P (q.trans t) := by
        apply ih
        · intro i
          exact (swap_preserves (hq x) (q i)).trans (hq i)
        intro i hi
        by_cases e : i = x
        · subst i; exact Equiv.swap_apply_left _ _
        have a : q i = i := outside i (by simp [hi,e])
        have b : i ≠ q x := fun b => e (q.injective (a.trans b))
        rw [Equiv.trans_apply,a]
        exact Equiv.swap_apply_of_ne_of_ne b e
      have h' := compose _ _ h (swaps _ _ (hq x))
      simpa only [t, Equiv.trans_assoc, Equiv.swap_swap, Equiv.trans_refl] using h'
  exact step Finset.univ.toList p pres (by simp)

variable {A : Fin k → Fin n}

private theorem mem_fiber {i : Fin n} {x : Fin k} : x ∈ fiber A i ↔ A x = i := by
  simp [fiber]

private theorem exchanged {i j : Fin n}
    (e : ↥(fiber A i) ≃o ↥(fiber A j)) (x : Fin k) :
    A (exchange A i j e x) = Equiv.swap i j (A x) := by
  unfold exchange
  split
  next h =>
    rw [mem_fiber.mp h, Equiv.swap_apply_left]
    exact mem_fiber.mp (e ⟨_,h⟩).property
  next h =>
    split
    next g =>
      rw [mem_fiber.mp g, Equiv.swap_apply_right]
      exact mem_fiber.mp (e.symm ⟨_,g⟩).property
    next g =>
      exact (Equiv.swap_apply_of_ne_of_ne (mt mem_fiber.mpr h) (mt mem_fiber.mpr g)).symm

private theorem twice {i j : Fin n} (ne : i ≠ j)
    (e : ↥(fiber A i) ≃o ↥(fiber A j)) : Function.Involutive (exchange A i j e) := by
  intro x
  by_cases h : x ∈ fiber A i
  · let y := e ⟨x,h⟩
    have hy : y.val ∉ fiber A i :=
      fun g => ne ((mem_fiber.mp g).symm.trans (mem_fiber.mp y.property))
    have f : exchange A i j e x = y.val := by rw [exchange,dite_eq_left h]
    rw [f,exchange,dite_eq_right hy,dite_eq_left y.property]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x,h⟩)
  by_cases g : x ∈ fiber A j
  · let y := e.symm ⟨x,g⟩
    have f : exchange A i j e x = y.val := by rw [exchange,dite_eq_right h,dite_eq_left g]
    rw [f,exchange,dite_eq_left y.property]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x,g⟩)
  have f : exchange A i j e x = x := by rw [exchange,dite_eq_right h,dite_eq_right g]
  rw [f,f]

/-- Every stabilizer permutation induces a size-preserving block permutation. -/
theorem block_action (onto : Function.Surjective A) (p : Equiv.Perm (Fin k))
    (h : Preserves A p) :
    ∃ q : Equiv.Perm (Fin n), (∀ x, A (p x) = q (A x)) ∧
      (∀ i, size A (q i) = size A i) := by
  let u := Function.surjInv onto
  have hu (i) : A (u i) = i := Function.surjInv_eq onto _
  let g := fun i => A (p (u i))
  have inj : Function.Injective g := by
    intro i j e
    simpa only [hu] using (h (u i) (u j)).mp e
  let q := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,rfl⟩)
  have act (x) : A (p x) = q (A x) := (h _ (u (A x))).mpr (hu _).symm
  refine ⟨q,act,fun i => Eq.symm ?_⟩
  unfold size
  refine Finset.card_bij (fun x _ => p x) ?_ (fun _ _ _ _ e => p.injective e) ?_
  · intro x hx
    rw [mem_fiber,act,mem_fiber.mp hx]
  · intro y hy
    refine ⟨p.symm y,mem_fiber.mpr (q.injective ?_),p.apply_symm_apply y⟩
    rw [← act,p.apply_symm_apply,mem_fiber.mp hy]

/-- A product of adjacent generators realizes any size-preserving block action. -/
theorem realize_blocks (sizes : Antitone (size A)) (q : Equiv.Perm (Fin n))
    (pres : ∀ i, size A (q i) = size A i) :
    ∃ p : Equiv.Perm (Fin k), Generated A p ∧ ∀ x, A (p x) = q (A x) := by
  apply generate_by_adjacent (size A) _
    (fun t => ∃ p : Equiv.Perm (Fin k), Generated A p ∧ ∀ x, A (p x) = t (A x))
    ⟨.refl _,.identity,fun _ => rfl⟩ _ _ q pres
  · intro i j l ij jl e
    exact le_antisymm (e ▸ sizes jl) (sizes ij)
  · rintro p q ⟨u,gu,hu⟩ ⟨v,gv,hv⟩
    exact ⟨u.trans v,.compose gu gv,fun x => (hv _).trans (congrArg q (hu x))⟩
  · intro i j adj same
    let e := ((fiber A i).orderIsoOfFin rfl).symm.trans
      ((fiber A j).orderIsoOfFin (show (fiber A j).card = (fiber A i).card from same.symm))
    let p := Function.Involutive.toPerm _ (twice (by omega : i ≠ j) e)
    exact ⟨p,.across i j adj same e p rfl,exchanged e⟩

/-- Every partition can be put into consecutive, nonincreasing, nonempty blocks. -/
theorem ordered_layout (R : Rel k) (eq : Equivalence R) :
    ∃ (n : ℕ) (A : Fin k → Fin n) (p : Equiv.Perm (Fin k)),
      Function.Surjective A ∧ Monotone A ∧ Antitone (size A) ∧ Same A = pull p R := by
  obtain ⟨w,_,h⟩ := exists_word R eq
  let s := Finset.univ.image w
  let e := (s.orderIsoOfFin rfl).toEquiv
  let F : Fin k → Fin s.card := fun x => e.symm ⟨w x,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have onto : Function.Surjective F := by
    intro i
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (e i).property
    exact ⟨x,(e.symm_apply_eq).mpr (Subtype.ext hx)⟩
  let q := Tuple.sortDesc (size F)
  let B := q.symm ∘ F
  let p := Tuple.sort B
  let D := B ∘ p
  have acts (x) : q (D x) = F (p x) := q.apply_symm_apply _
  have sizes : size D = size F ∘ q := by
    funext i
    change (fiber D i).card = (fiber F (q i)).card
    refine Finset.card_bij (fun x _ => p x) ?_ (fun _ _ _ _ h => p.injective h) ?_
    · intro x hx
      exact mem_fiber.mpr ((acts x).symm.trans (congrArg q (mem_fiber.mp hx)))
    · intro y hy
      refine ⟨p.symm y,mem_fiber.mpr (q.injective ?_),p.apply_symm_apply y⟩
      rw [acts, p.apply_symm_apply, mem_fiber.mp hy]
  refine ⟨_,D,p,q.symm.surjective.comp (onto.comp p.surjective),
    Tuple.monotone_sort B,?_,?_⟩
  · rw [sizes]
    exact Tuple.antitone_sortDesc _
  · funext x y
    apply propext
    change D x = D y ↔ R (p x) (p y)
    rw [← q.apply_eq_iff_eq,acts,acts,← h]
    simp only [F, Equiv.apply_eq_iff_eq, Subtype.mk.injEq]

/-- Swaps of consecutive rows in the same block generate all within-block permutations. -/
theorem generate_inside (mono : Monotone A) (p : Equiv.Perm (Fin k))
    (h : ∀ x, A (p x) = A x) : Generated A p := by
  apply generate_by_adjacent A _ (Generated A) .identity
    (fun _ _ => Generated.compose) Generated.inside p h
  intro i j l ij jl e
  exact le_antisymm (mono ij) ((mono jl).trans_eq e.symm)

/-- Adjacent row swaps and exchanges of adjacent equal-length blocks generate
exactly the stabilizer of the unlabelled partition. -/
theorem stabilizer (onto : Function.Surjective A) (mono : Monotone A)
    (sizes : Antitone (size A)) (p : Equiv.Perm (Fin k)) :
    Generated A p ↔ Preserves A p := by
  constructor
  · intro h
    induction h with
    | identity => exact fun _ _ => Iff.rfl
    | compose _ _ hu hv => exact fun _ _ => (hv _ _).trans (hu _ _)
    | inside x y _ e =>
      intro r s
      rw [swap_preserves e, swap_preserves e]
    | across i j _ _ e p act =>
      intro r s
      rw [act, exchanged e r, exchanged e s, Equiv.apply_eq_iff_eq]
  intro h
  obtain ⟨q,act,pres⟩ := block_action onto p h
  obtain ⟨t,gt,ht⟩ := realize_blocks sizes q pres
  have inside : Generated A (p.trans t.symm) := by
    apply generate_inside mono
    intro x
    apply q.injective
    rw [← ht, Equiv.trans_apply, t.apply_symm_apply, act]
  have e : (p.trans t.symm).trans t = p := by
    ext x
    simp
  exact e ▸ Generated.compose inside gt

private theorem equiv_pull {R : Rel k} (p : Equiv.Perm (Fin k))
    (eq : Equivalence R) : Equivalence (pull p R) :=
  ⟨fun _ => eq.refl _,fun h => eq.symm h,fun h g => eq.trans h g⟩

/-- For a simultaneous-row-invariant test, keep one second partition per orbit
and take all third partitions. Both moved columns have unique growth words. -/
theorem representatives (onto : Function.Surjective A) (mono : Monotone A)
    (sizes : Antitone (size A)) (keep : Rel k → Prop)
    (hits : ∀ B : Rel k, Equivalence B →
      ∃ p : Equiv.Perm (Fin k), Preserves A p ∧ keep (pull p B))
    (test : Rel k → Rel k → Rel k → Prop)
    (invariant : ∀ p U V W, test U V W → test (pull p U) (pull p V) (pull p W))
    (B C : Rel k) (eb : Equivalence B) (ec : Equivalence C)
    (ok : test (Same A) B C) :
    ∃ p : Equiv.Perm (Fin k), Generated A p ∧ keep (pull p B) ∧
      test (Same A) (pull p B) (pull p C) ∧
      (∃! w, Growth w ∧ Encodes (pull p B) w) ∧
      (∃! w, Growth w ∧ Encodes (pull p C) w) := by
  obtain ⟨p,hp,hb⟩ := hits B eb
  have fixed : pull p (Same A) = Same A := by
    funext x y
    exact propext (hp x y)
  refine ⟨p,(stabilizer onto mono sizes p).mpr hp,hb,?_,
    unique_word _ (equiv_pull p eb),unique_word _ (equiv_pull p ec)⟩
  simpa only [fixed] using invariant p _ _ _ ok

/-- Coordinate growth is the restricted-growth test on the actual word. -/
theorem growth_iff (w : Fin k → ℕ) : Growth w ↔ RG (List.ofFn w) := by
  constructor
  · intro g l v t e x lt
    have size := congrArg List.length e
    simp only [List.length_ofFn,List.length_append,List.length_cons] at size
    have hi : l.length < k := by omega
    have hv : w ⟨l.length,hi⟩ = v := by
      have h := congrArg (fun L : List ℕ => L[l.length]?) e
      simpa only [List.getElem?_ofFn,dite_eq_left hi,List.getElem?_append_right le_rfl,
        Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] using h
    obtain ⟨j,hj,hx⟩ := g ⟨l.length,hi⟩ x (hv.symm ▸ lt)
    have h := congrArg (fun L : List ℕ => L[j.val]?) e
    have bound : j.val < l.length := hj
    apply List.mem_of_getElem? (i := j.val)
    simpa only [List.getElem?_ofFn,dite_eq_left j.isLt,List.getElem?_append_left bound,
      hx,eq_comm] using h
  intro rg i x hx
  have hi : i.val < (List.ofFn w).length := by simp
  have e := (List.take_append_drop i.val (List.ofFn w)).symm
  rw [List.drop_eq_getElem_cons hi, List.getElem_ofFn] at e
  obtain ⟨j,hj,eq⟩ := List.mem_take_iff_getElem.mp (rg _ _ _ e x hx)
  rw [List.getElem_ofFn] at eq
  exact ⟨⟨j,lt_trans (lt_min_iff.mp hj).1 i.isLt⟩,(lt_min_iff.mp hj).1,eq⟩

/-- The list predicate used by the search gives a unique encoding per partition. -/
theorem unique_rg (R : Rel k) (eq : Equivalence R) :
    ∃! w, RG (List.ofFn w) ∧ Encodes R w := by
  simpa only [← growth_iff] using unique_word R eq

end Hamming.Partition
