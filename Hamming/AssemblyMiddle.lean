module
public import Hamming.AssemblySurvival
public import Hamming.Formula
public import Hamming.Orbit
public import Hamming.Embedding
public import Hamming.Automorph
public import Hamming.Realize

@[expose] public section
namespace Hamming.Assembly

open Formula Orbit Realize
open scoped Classical
noncomputable section

/-- The coverage statement is the only enumeration input to the counting argument. -/
def Complete : Prop :=
  ∀ {a b c : ℕ} (S : Finset (Point a b c)),
    3 ≤ min (min a b) c → min (min a b) c ≤ 6 →
    Equalizes S → S.card = size (a,b,c) →
    ∃ t ∈ table, ∃ p : Presentation t.rows (a,b,c),
      image p = S ∧ t.rows.length = size (a,b,c)

theorem disjoint_count {A T : Type} [Fintype A] (P : T → A → Prop) (ts : List T)
    (hd : ts.Pairwise (fun s t => ∀ x, P s x → P t x → False)) :
    Fintype.card {x // ∃ t ∈ ts, P t x} =
      (ts.map fun t => Fintype.card {x // P t x}).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨sep,pw⟩ := List.pairwise_cons.mp hd
    rw [List.map_cons,List.sum_cons,← ih pw]
    rw [Fintype.card_subtype, Fintype.card_subtype (P t),
      Fintype.card_subtype (fun x => ∃ s ∈ ts, P s x)]
    have filters : Finset.univ.filter (fun x => ∃ s ∈ t :: ts, P s x) =
        Finset.univ.filter (P t) ∪ Finset.univ.filter (fun x => ∃ s ∈ ts, P s x) := by
      ext x
      simp
    rw [filters]
    apply Finset.card_union_of_disjoint
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨s,hs,hp⟩ := (Finset.mem_filter.mp hy).2
    exact sep s hs x (Finset.mem_filter.mp hx).2 hp

variable {u v : Row}

def Admitted (u v : Row) (t : Entry) (S : Finset (Pt u)) : Prop :=
  Survives (n:=u) v S ∧ ∃ p : Presentation t.rows u, image p = S

/-- A contribution before division counts exactly one stabilizer per image. -/
theorem presentation_count (h : Extends u v) (t : Entry) (ht : t ∈ table) :
    presentations t u v =
      Fintype.card {S // Admitted u v t S} * t.group := by
  have oc := orbit_count t.rows u (Survives (n:=u) v) (verified t ht).rows.1
  have ec := Embedding.total_card (n:=u) (m:=v) (verified t ht) h.1 h.2.1 h.2.2
  rw [Automorph.table_card t ht] at oc
  rw [presentations_perm,← ec,oc]
  exact congrArg (· * t.group) (Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl)))

theorem divides (h : Extends u v) (t : Entry) (ht : t ∈ table) :
    t.group ∣ presentations t u v := by
  rw [presentation_count h t ht]
  exact dvd_mul_left _ _

private def ClassOf (u v : Row) (t : Entry) (S : Finset (Pt u)) : Prop :=
  t.rows.length = size u ∧ Admitted u v t S

private theorem class_card (h : Extends u v) (t : Entry) (ht : t ∈ table) :
    Fintype.card {S // ClassOf u v t S} =
      if t.rows.length = size u then presentations t u v / t.group else 0 := by
  by_cases len : t.rows.length = size u
  · rw [ite_eq_left len, presentation_count h t ht, Nat.mul_div_cancel _ (group_pos t ht)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => and_iff_right len))
  · rw [ite_eq_right len]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_,hs⟩ => len hs.1⟩

private theorem partition (C : Complete) (lo : 3 ≤ minSide u) (hi : minSide u ≤ 6)
    (h : Extends u v) (S : Finset (Pt u)) :
    (Basis S ∧ Equalizes (S.image (incl h))) ↔ ∃ t ∈ table, ClassOf u v t S := by
  have pos : 0 < size u := by
    unfold size value
    split_ifs <;> omega
  have test (hs : S.card = size u) := survives_iff h S (Finset.card_pos.mp (hs ▸ pos))
  rw [basis_iff (exact_min lo)]
  constructor
  · rintro ⟨⟨eq,hs⟩,sv⟩
    obtain ⟨t,ht,p,hp,hlen⟩ := C S lo hi eq hs
    exact ⟨t,ht,hlen,(test hs).mpr sv,p,hp⟩
  · rintro ⟨t,ht,hlen,sv,p,hp⟩
    have hs : S.card = size u := by rw [← hp,image_card p (verified t ht).rows.1,hlen]
    have eq := (test hs).mp sv
    exact ⟨⟨restrict h eq,hs⟩,eq⟩

private theorem disjoint_classes (u v : Row) :
    table.Pairwise (fun t s => ∀ S, ClassOf u v t S → ClassOf u v s S → False) := by
  refine Realize.distinct.imp_of_mem ?_
  rintro t s ht hs diff S ⟨_,_,p,hp⟩ ⟨_,_,q,hq⟩
  exact diff (same_of_image_eq p q (verified t ht).rows.1 (verified s hs).rows.1
    (hp.trans hq.symm))

theorem weighted_of_complete (C : Complete) (lo : 3 ≤ minSide u) (hi : minSide u ≤ 6)
    (h : Extends u v) : R h = weighted u v := by
  have decomp : R h = Fintype.card {S // ∃ t ∈ table, ClassOf u v t S} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (partition C lo hi h))
  rw [decomp,disjoint_count _ _ (disjoint_classes u v),weighted]
  exact congrArg List.sum (List.map_congr_left (class_card h))

theorem survival_of_complete (C : Complete) (lo : 3 ≤ minSide u) (hi : minSide u ≤ 6)
    (h : Extends u v) : R h = surviving u v :=
  (weighted_of_complete C lo hi h).trans (weighted_eq lo hi h (fun t ht _ => divides h t ht))

theorem middle_of_complete (C : Complete) {a b c : ℕ}
    (lo : 3 ≤ min (min a b) c) (hi : min (min a b) c ≤ 6) :
    N a b c = Changes.count a b c := by
  have e := survival_of_complete (u:=(a,b,c)) C lo hi (Extends.refl (a,b,c))
  rw [R_self,surviving_same] at e
  exact e

/-- When all rows lie in a smaller box, pull their presentation back into
that box. No minimum assumption on the smaller box is needed. -/
theorem complete_smaller (C : Complete) {s u : Row}
    (lo : 3 ≤ minSide u) (hi : minSide u ≤ 6) (h : Extends s u)
    (S : Finset (Pt s)) (he : Equalizes (S.image (incl h))) (hk : S.card = size u) :
    ∃ t ∈ table, ∃ p : Presentation t.rows s, image p = S ∧ t.rows.length = size u := by
  obtain ⟨t,ht,p,hp,len⟩ := C _ lo hi he
    ((Finset.card_image_of_injective _ (incl_injective h)).trans hk)
  have liftRow (i : Fin t.rows.length) : ∃ x, incl h x = p.2.val i := by
    have hm : p.2.val i ∈ S.image (incl h) := hp ▸ (Orbit.mem_image p _).mpr ⟨i,rfl⟩
    obtain ⟨x,_,e⟩ := Finset.mem_image.mp hm
    exact ⟨x,e⟩
  let f := fun i => (liftRow i).choose
  have hf (i) : incl h (f i) = p.2.val i := (liftRow i).choose_spec
  have resp : Respects t.rows s p.1 f := by
    intro i j k
    have eq := p.2.property i j k
    rw [← hf, ← hf] at eq
    exact eq
  refine ⟨t,ht,⟨p.1,f,resp⟩,?_,len⟩
  apply Finset.image_injective (incl_injective h)
  change (Finset.univ.image f).image (incl h) = _
  rw [Finset.image_image,← hp]
  exact congrArg (Finset.image · Finset.univ) (funext hf)

end
end Hamming.Assembly
