module
public import Hamming.Model

@[expose] public section
namespace Hamming.Boxes
def box (a b c : ℕ) : List Row :=
  (List.range a).flatMap fun i =>
  (List.range b).flatMap fun j =>
  (List.range c).map fun k => (i,j,k)

theorem in_box (a b c : ℕ) (x : Row) : x ∈ box a b c ↔ Inside a b c x := by
  rcases x with ⟨i,j,k⟩
  simp [box,Inside]

-- Bit i corresponds to the i-th possible second endpoint.
def band (z : Row) (d : ℕ) : List Row → ℕ
  | [] => 0
  | y::ys => (band z d ys <<< 1) |||
      (if y = z ∨ D y z = d then 1 else 0)

def chooseBand (z : Row) (d : ℕ) (xs : List Row) : ℕ :=
  match d with
  | 0 => band z 0 xs
  | 1 => band z 1 xs
  | 2 => band z 2 xs
  | 3 => band z 3 xs
  | n => band z n xs

theorem chooseBand_eq (z : Row) (d : ℕ) (xs : List Row) :
    chooseBand z d xs = band z d xs := by unfold chooseBand; split <;> rfl

def cover (xs : List Row) (x : Row) : List Row → ℕ
  | [] => 0
  | z::zs => if x = z then 2^xs.length-1 else
    chooseBand z (D x z) xs ||| cover xs x zs

def checkBox (a b c : ℕ) (rows : List Row) : Bool :=
  let xs := box a b c
  xs.all fun x => cover xs x rows == 2^xs.length-1

theorem band_hit (z y : Row) (d i : ℕ) (xs : List Row) (hy : xs[i]? = some y)
    (h : (band z d xs).testBit i = true) : y = z ∨ D y z = d := by
  induction xs generalizing i with
  | nil => simp at hy
  | cons w ws ih =>
    rw [band, Nat.testBit_or, Nat.testBit_shiftLeft] at h
    cases i with
    | zero =>
      simp at hy
      subst w
      split at h
      · assumption
      · simp at h
    | succ i =>
      apply ih i (by simpa using hy)
      split at h <;> simpa [Nat.testBit_succ] using h

theorem cover_hit (x y : Row) (i : ℕ) (xs L : List Row) (hy : xs[i]? = some y)
    (h : (cover xs x L).testBit i = true) :
    ∃ z ∈ L, x = z ∨ y = z ∨ D x z = D y z := by
  induction L with
  | nil => simp [cover] at h
  | cons z zs ih =>
    rw [cover] at h
    split at h
    · exact ⟨z, by simp, .inl (by assumption)⟩
    · rw [chooseBand_eq, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with hl | hr
      · exact ⟨z,by simp,.inr ((band_hit z y _ i xs hy hl).imp_right Eq.symm)⟩
      · obtain ⟨r,hr,hw⟩ := ih hr
        exact ⟨r,List.mem_cons_of_mem _ hr,hw⟩

theorem certified {a b c : ℕ} {L : List Row}
    (ok : checkBox a b c L = true) : EqualList a b c L := by
  intro x y hx hy
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ((in_box a b c y).mpr hy)
  apply cover_hit x y i _ L hi
  have hn := (List.getElem?_eq_some_iff.mp hi).choose
  have hh := List.all_eq_true.mp ok x ((in_box a b c x).mpr hx)
  rw [beq_iff_eq.mp hh,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hn

def failure (a b c : ℕ) (L : List Row) (x y : Row) : Bool :=
    (x.1 < a && x.2.1 < b && x.2.2 < c) &&
    (y.1 < a && y.2.1 < b && y.2.2 < c) &&
    L.all fun z => x != z && y != z && D x z != D y z

theorem rejected {a b c : ℕ} {L : List Row} {x y : Row}
    (bad : failure a b c L x y = true) : ¬ EqualList a b c L := by
  intro ok
  simp only [failure, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, bne_iff_ne] at bad
  obtain ⟨⟨⟨⟨hx,hy⟩,hz⟩,⟨⟨hu,hv⟩,hw⟩⟩,hbad⟩ := bad
  obtain ⟨z,hz',h⟩ := ok x y ⟨hx,hy,hz⟩ ⟨hu,hv,hw⟩
  obtain ⟨⟨p,q⟩,r⟩ := hbad z hz'
  exact h.elim p (fun h => h.elim q r)
end Hamming.Boxes

namespace Hamming.Boxes
variable {a b c d e f : ℕ} {L : List Row}

theorem restrict (h : EqualList d e f L) (ha : a ≤ d) (hb : b ≤ e) (hc : c ≤ f) :
    EqualList a b c L := by
  intro x y hx hy
  exact h x y ⟨hx.1.trans_le ha,hx.2.1.trans_le hb,hx.2.2.trans_le hc⟩
    ⟨hy.1.trans_le ha,hy.2.1.trans_le hb,hy.2.2.trans_le hc⟩

def cap (a b c : ℕ) (x : Row) : Row :=
  (min a x.1, min b x.2.1, min c x.2.2)

theorem extend (n : L ≠ []) (h : EqualList d e f L)
    (ha : ∀ z ∈ L, a ≤ d ∨ z.1+1 < d)
    (hb : ∀ z ∈ L, b ≤ e ∨ z.2.1+1 < e)
    (hc : ∀ z ∈ L, c ≤ f ∨ z.2.2+1 < f) :
    EqualList a b c L := by
  intro x y hx hy
  let g := cap (d-1) (e-1) (f-1)
  have hn := List.exists_mem_of_ne_nil L n
  obtain ⟨v,hv⟩ := hn
  have := ha v hv
  have := hb v hv
  have := hc v hv
  unfold Inside at hx hy
  have fits (p : Row) : Inside d e f (g p) := by
    simp only [Inside,g,cap]
    omega
  obtain ⟨z,hz,ht⟩ := h _ _ (fits x) (fits y)
  have := ha z hz
  have := hb z hz
  have := hc z hz
  have same (p : Row) (hp : Inside a b c p) : (g p = z ↔ p = z) ∧ D (g p) z = D p z := by
    unfold Inside at hp
    have h1 : (g p).1 = z.1 ↔ p.1 = z.1 := by simp only [g,cap]; omega
    have h2 : (g p).2.1 = z.2.1 ↔ p.2.1 = z.2.1 := by simp only [g,cap]; omega
    have h3 : (g p).2.2 = z.2.2 ↔ p.2.2 = z.2.2 := by simp only [g,cap]; omega
    simp only [Prod.ext_iff, D, h1, h2, h3, iff_self, and_self]
  rw [(same x hx).1,(same y hy).1,(same x hx).2,(same y hy).2] at ht
  exact ⟨z,hz,ht⟩
end Hamming.Boxes
