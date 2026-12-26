module
public import Hamming.Automorph.Search

@[expose] public section
namespace Hamming.Automorph

private def Link (p q : Match) : Prop :=
  (p.1.1 = q.1.1 ↔ p.2.1 = q.2.1) ∧
  (p.1.2.1 = q.1.2.1 ↔ p.2.2.1 = q.2.2.1) ∧
  (p.1.2.2 = q.1.2.2 ↔ p.2.2.2 = q.2.2.2)

private theorem Link.symm {p q} (h : Link p q) : Link q p :=
  ⟨eq_comm.trans (h.1.trans eq_comm), eq_comm.trans (h.2.1.trans eq_comm),
    eq_comm.trans (h.2.2.trans eq_comm)⟩

private theorem test_iff (x y : Row) (q : Match) : test x y q = true ↔ Link (x,y) q := by
  have bit (a b c d : ℕ) : ((a == b) == (c == d)) = true ↔ (a = b ↔ c = d) := by
    rw [beq_iff_eq, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  simp only [test, Link, Bool.and_eq_true, bit, and_assoc]

-- P is the list of new source-target pairs. H contains all previous pairs.
private def Compatible (P H : List Match) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P ++ H, Link p q

private theorem extend (x y : Row) (P H : List Match) :
    Compatible ((x,y) :: P) H ↔
      H.all (test x y) = true ∧ Compatible P ((x,y) :: H) := by
  rw [List.all_eq_true]
  simp only [test_iff]
  constructor
  · intro h
    refine ⟨fun q hq => h _ (by simp) q (by simp [hq]), ?_⟩
    intro p hp q hq
    apply h _ (by simp [hp])
    simpa [or_left_comm, or_assoc] using hq
  · rintro ⟨h, h'⟩ p hp q hq
    rcases List.mem_cons.mp hp with rfl | hp
    · simp only [List.cons_append, List.mem_cons, List.mem_append] at hq
      rcases hq with rfl | hq | hq
      · simp [Link]
      · exact (h' _ hq _ (by simp)).symm
      exact h q hq
    apply h' _ hp
    simpa [or_left_comm, or_assoc] using hq

private theorem mem_paths {X Y Z : List Row} {H : List Match} (len : X.length = Y.length) :
    Z ∈ paths X Y H ↔ Z.Perm Y ∧ Compatible (X.zip Z) H := by
  induction X generalizing Y Z H with
  | nil =>
    have emp : Y = [] := List.length_eq_zero_iff.mp len.symm
    simp [emp, paths, Compatible]
  | cons x X ih =>
    rw [paths]
    constructor
    · intro h
      obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp h
      obtain ⟨hy,fit⟩ := List.mem_filter.mp hy
      obtain ⟨Z,hZ,rfl⟩ := List.mem_map.mp h
      have le : X.length = (Y.erase y).length := by
        rw [List.length_erase_of_mem hy, ← len, List.length_cons, Nat.add_sub_cancel]
      obtain ⟨perm,ok⟩ := (ih le).mp hZ
      exact ⟨(perm.cons y).trans (List.perm_cons_erase hy).symm, (extend ..).mpr ⟨fit,ok⟩⟩
    · rintro ⟨perm, ok⟩
      cases Z with
      | nil => have := perm.length_eq; simp at this len; omega
      | cons y Z =>
        have hy : y ∈ Y := perm.mem_iff.mp (by simp)
        have le : X.length = (Y.erase y).length := by
          rw [List.length_erase_of_mem hy, ← len, List.length_cons, Nat.add_sub_cancel]
        obtain ⟨fit,ok⟩ := (extend x y (X.zip Z) H).mp ok
        refine List.mem_flatMap.mpr ⟨y, List.mem_filter.mpr ⟨hy, fit⟩,
          List.mem_map.mpr ⟨Z, (ih le).mpr ⟨?_,ok⟩, rfl⟩⟩
        exact (perm.trans (List.perm_cons_erase hy)).cons_inv

private theorem distinct_paths (X Y : List Row) (H : List Match) (nd : Y.Nodup) :
    (paths X Y H).Nodup := by
  induction X generalizing Y H with
  | nil => simp [paths]
  | cons x X ih =>
    rw [paths, List.nodup_flatMap]
    refine ⟨fun y _ => (ih _ _ (nd.erase y)).map (fun _ _ e => (List.cons.inj e).2), ?_⟩
    apply List.Pairwise.imp _ (nd.filter _)
    intro u v ne z hu hv
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨t,_,e⟩ := List.mem_map.mp hv
    exact ne (List.cons.inj e).1.symm

private theorem count_paths (X Y : List Row) (H : List Match) :
    (paths X Y H).length = count X Y H := by
  induction X generalizing Y H with
  | nil => simp [paths, count]
  | cons x X ih =>
    rw [paths, count, List.length_flatMap]
    simp only [List.length_map, ih]
    suffices ∀ V : List Row,
        ((V.filter fun y => H.all (test x y)).map
          (fun y => count X (Y.erase y) ((x,y)::H))).sum =
        (V.map (fun y => if H.all (test x y) then count X (Y.erase y) ((x,y)::H)
          else 0)).sum from this Y
    intro V
    induction V with
    | nil => rfl
    | cons y V ih =>
      by_cases h : H.all (test x y) = true <;> simp [h, ih]

private def column (σ : Equiv.Perm Axis) : Order := (σ 0, σ 1, σ 2)

private theorem column_mem (σ : Equiv.Perm Axis) : column σ ∈ indices := by
  have all : ∀ p : Order, p.1 ≠ p.2.1 → p.1 ≠ p.2.2 → p.2.1 ≠ p.2.2 → p ∈ indices :=
    by rintro ⟨x,y,z⟩; revert x y z; decide +kernel
  exact all (column σ) (σ.injective.ne (by decide : (0:Axis) ≠ 1))
    (σ.injective.ne (by decide : (0:Axis) ≠ 2)) (σ.injective.ne (by decide : (1:Axis) ≠ 2))

private theorem column_inj : Function.Injective column := by
  intro σ τ e
  obtain ⟨h0,h1,h2⟩ := (show σ 0 = τ 0 ∧ σ 1 = τ 1 ∧ σ 2 = τ 2 by
    simpa [column] using e)
  apply Equiv.ext
  intro i
  rcases (show ∀ k : Axis, k = 0 ∨ k = 1 ∨ k = 2 by decide) i with rfl|rfl|rfl <;> assumption

private theorem column_onto (p : Order) (hp : p ∈ indices) :
    ∃ σ : Equiv.Perm Axis, column σ = p := by
  let f (q : Order) (i : Axis) : Axis := if i.val = 0 then q.1
    else if i.val = 1 then q.2.1 else q.2.2
  have all : ∀ q ∈ indices, ∀ i j, f q i = f q j → i = j := by
    unfold f
    decide +kernel
  have bij : Function.Bijective (f p) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j => all p hp i j,rfl⟩
  exact ⟨Equiv.ofBijective _ bij, rfl⟩

private def imageRows (L : List Row) (ρ : Equiv.Perm (Fin L.length)) :=
  List.ofFn (fun i => L.get (ρ i))

private theorem image_perm {L : List Row} (nd : L.Nodup) (ρ : Equiv.Perm (Fin L.length)) :
    (imageRows L ρ).Perm L := by
  have inj : Function.Injective (fun i => L.get (ρ i)) :=
    fun _ _ h => ρ.injective (nd.get_inj_iff.mp h)
  apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr inj) nd).mpr
  intro x
  rw [List.mem_ofFn, List.mem_iff_get]
  exact ⟨fun ⟨i,hi⟩ => ⟨ρ i,hi⟩, fun ⟨i,hi⟩ => ⟨ρ.symm i, by simpa using hi⟩⟩

private theorem image_inj {L : List Row} (nd : L.Nodup) : Function.Injective (imageRows L) := by
  intro ρ τ e
  have h := List.ofFn_injective e
  exact Equiv.ext fun i => nd.get_inj_iff.mp (congrFun h i)

private theorem image_onto {L Z : List Row} (nd : L.Nodup) (h : Z.Perm L) :
    ∃ ρ, imageRows L ρ = Z := by
  have hz := h.nodup_iff.mpr nd
  let f (i : Fin L.length) := Z.get (i.cast h.length_eq.symm)
  have inL (i) : f i ∈ L := h.mem_iff.mp (List.get_mem _ _)
  let g (i) := Classical.choose (List.mem_iff_get.mp (inL i))
  have hit (i) : L.get (g i) = f i := Classical.choose_spec (List.mem_iff_get.mp (inL i))
  have inj : Function.Injective g := by
    intro i j eq
    have f_eq : f i = f j := (hit i).symm.trans (eq ▸ hit j)
    exact Fin.ext (congrArg (@Fin.val Z.length) (hz.get_inj_iff.mp f_eq))
  let ρ := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,rfl⟩)
  refine ⟨ρ, ?_⟩
  show List.ofFn (fun i => L.get (g i)) = Z
  rw [show (fun i => L.get (g i)) = f from funext hit]
  exact (List.ofFn_congr h.length_eq Z.get).symm.trans (List.ofFn_get Z)

private theorem zip_images (L : List Row) (p : Order) (ρ : Equiv.Perm (Fin L.length)) :
    (L.map (turn p)).zip (imageRows L ρ) =
      List.ofFn (fun i => (turn p (L.get i), L.get (ρ i))) := by
  have src : L.map (turn p) = List.ofFn (fun i => turn p (L.get i)) := by
    rw [← List.ofFn_get L] at *
    simp
  rw [src, imageRows, List.ofFn_eq_map, List.ofFn_eq_map, List.zip_map', List.ofFn_eq_map]

private theorem link_iff {L : List Row} (σ : Equiv.Perm Axis)
    (ρ : Equiv.Perm (Fin L.length)) :
    Compatible ((L.map (turn (column σ))).zip (imageRows L ρ)) [] ↔ Preserves L (σ,ρ) := by
  rw [zip_images]
  simp only [Compatible, List.append_nil, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff]
  constructor
  · intro h i j k
    rcases (show ∀ k : Axis, k = 0 ∨ k = 1 ∨ k = 2 by decide) k with rfl|rfl|rfl
    · exact (h i j).1
    · exact (h i j).2.1
    · exact (h i j).2.2
  · intro h i j
    exact ⟨h i j 0, h i j 1, h i j 2⟩

private def records (L : List Row) : List (Order × List Row) :=
  indices.flatMap fun p => (paths (L.map (turn p)) L []).map (p, ·)

private theorem records_spec {L : List Row} (p : Order) (Z : List Row) :
    (p,Z) ∈ records L ↔ p ∈ indices ∧ Z.Perm L ∧ Compatible ((L.map (turn p)).zip Z) [] := by
  unfold records
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨p,hp,Z,hZ,rfl,rfl⟩
    exact ⟨hp,(mem_paths (by simp)).mp hZ⟩
  · rintro ⟨hp,hZ⟩
    exact ⟨p,hp,Z,(mem_paths (by simp)).mpr hZ,rfl,rfl⟩

private theorem records_nodup {L : List Row} (nd : L.Nodup) : (records L).Nodup := by
  rw [records, List.nodup_flatMap]
  refine ⟨fun p _ => (distinct_paths _ _ _ nd).map (fun _ _ e => (Prod.mk.inj e).2), ?_⟩
  apply List.Pairwise.imp _ (show indices.Nodup by decide)
  intro p q ne z hp hq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨_,_,e⟩ := List.mem_map.mp hq
  exact ne (Prod.mk.inj e).1.symm

private theorem length_records (L : List Row) : (records L).length = order L := by
  simp only [records, List.length_flatMap, List.length_map, count_paths, order]

private def encode {L : List Row} (nd : L.Nodup) (s : Stabilizer L) :
    ↥(records L).toFinset :=
  ⟨(column s.val.1, imageRows L s.val.2), List.mem_toFinset.mpr
    ((records_spec _ _).mpr ⟨column_mem _, image_perm nd _, (link_iff _ _).mpr s.property⟩)⟩

private theorem bijective {L : List Row} (nd : L.Nodup) :
    Function.Bijective (encode nd) := by
  constructor
  · intro s t e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (congrArg Subtype.val e)
    exact Subtype.ext (Prod.ext (column_inj e₁) (image_inj nd e₂))
  · rintro ⟨⟨p,Z⟩,h⟩
    obtain ⟨hp,hZ,hC⟩ := (records_spec p Z).mp (List.mem_toFinset.mp h)
    obtain ⟨σ,rfl⟩ := column_onto p hp
    obtain ⟨ρ,rfl⟩ := image_onto nd hZ
    exact ⟨⟨(σ,ρ),(link_iff _ _).mp hC⟩,rfl⟩

open scoped Classical in
/-- Backtracking enumerates precisely the stabilizing pairs of permutations.
Distinct input rows let the list of target rows recover the row permutation. -/
theorem card_eq_order {L : List Row} (nd : L.Nodup) :
    Fintype.card (Stabilizer L) = order L := by
  rw [Fintype.card_congr (Equiv.ofBijective _ (bijective nd)), Fintype.card_coe,
    List.toFinset_card_of_nodup (records_nodup nd), length_records]

end Hamming.Automorph
