module
public import Hamming.AssemblyMiddle
public import Hamming.Loss

@[expose] public section
namespace Hamming.Assembly
open Formula Orbit
open scoped Classical
noncomputable section

variable {u v : Row}

def bases (u : Row) : Finset (Finset (Pt u)) := Finset.univ.filter Basis

theorem card_bases (u : Row) : (bases u).card = N u.1 u.2.1 u.2.2 :=
  (Fintype.card_subtype _).symm

theorem mem_bases {S : Finset (Pt u)} : S ∈ bases u ↔ Basis S := by simp [bases]

def active (h : Extends u v) : Finset (Finset (Pt u)) :=
  (bases u).filter fun S => Equalizes (S.image (incl h))

theorem card_active (h : Extends u v) : (active h).card = R h := by
  rw [R,Fintype.card_subtype,active,bases,Finset.filter_filter]

/-- Lost bases are old bases which cease to equalize in the larger box. -/
def lost (h : Extends u v) : ℕ := (bases u \ active h).card

/-- A new basis is one which is not the image of any old basis. -/
def fresh (h : Extends u v) : ℕ :=
  (bases v \ (bases u).image (Finset.image (incl h))).card

theorem lost_eq (h : Extends u v) : lost h = N u.1 u.2.1 u.2.2 - R h := by
  rw [lost,Finset.card_sdiff_of_subset (show active h ⊆ bases u from Finset.filter_subset _ _),
    card_bases,card_active]

theorem remains_basis {k : ℕ} (h : Extends u v)
    (old : Exact u.1 u.2.1 u.2.2 k) (new : Exact v.1 v.2.1 v.2.2 k)
    (S : Finset (Pt u)) (hs : Basis S) :
    Basis (S.image (incl h)) ↔ Equalizes (S.image (incl h)) := by
  rw [basis_iff new,Finset.card_image_of_injective _ (incl_injective h),((basis_iff old S).mp hs).2]
  simp

theorem fresh_eq {k : ℕ} (h : Extends u v)
    (old : Exact u.1 u.2.1 u.2.2 k) (new : Exact v.1 v.2.1 v.2.2 k) :
    fresh h = N v.1 v.2.1 v.2.2 - R h := by
  have inter : bases v ∩ (bases u).image (Finset.image (incl h)) =
      (active h).image (Finset.image (incl h)) := by
    ext S
    rw [Finset.mem_inter,Finset.mem_image,Finset.mem_image]
    constructor
    · rintro ⟨hv,T,ht,rfl⟩
      exact ⟨T, Finset.mem_filter.mpr ⟨ht,(mem_bases.mp hv).1⟩,rfl⟩
    · rintro ⟨T,ht,rfl⟩
      obtain ⟨hb,he⟩ := Finset.mem_filter.mp ht
      exact ⟨mem_bases.mpr ((remains_basis h old new T (mem_bases.mp hb)).mpr he), T,hb,rfl⟩
  have eq := Finset.card_sdiff_add_card_inter (bases v) ((bases u).image (Finset.image (incl h)))
  rw [inter, Finset.card_image_of_injective _ (Finset.image_injective (incl_injective h)),
    card_active, card_bases] at eq
  rw [fresh,← eq,Nat.add_sub_cancel]

theorem all_survive_iff (h : Extends u v) :
    R h = N u.1 u.2.1 u.2.2 ↔ ∀ S : Finset (Pt u), Basis S → Equalizes (S.image (incl h)) := by
  rw [← card_active,← card_bases u,active,Finset.card_filter_eq_iff]
  simp only [mem_bases]

theorem none_survive_iff (h : Extends u v) :
    R h = 0 ↔ ∀ S : Finset (Pt u), Basis S → ¬ Equalizes (S.image (incl h)) := by
  rw [R,Fintype.card_eq_zero_iff]
  exact ⟨fun empty S hs he => empty.false ⟨S,hs,he⟩, fun none => ⟨fun ⟨S,hs,he⟩ => none S hs he⟩⟩

/-- A seven-row diagonal remains a diagonal under any enlargement. -/
theorem large_survival (hu : 7 ≤ minSide u) (h : Extends u v) :
    R h = N u.1 u.2.1 u.2.2 := by
  apply (all_survive_iff h).mpr
  intro S hs
  have hk := ((basis_iff (exact_min (u:=u) (by omega)) S).mp hs).2
  rw [show size u = 7 by unfold size value; split_ifs <;> omega] at hk
  have sep (p) (hp : p ∈ S.image (incl h)) (q) (hq : q ∈ S.image (incl h)) (ne : p ≠ q) :
      dist p q = 3 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
    rw [dist_incl]
    exact seven_dist hu S hs.1 hk x hx y hy (fun eq => ne (congrArg (incl h) eq))
  apply Diagonal.sufficient ((Finset.card_image_of_injective _ (incl_injective h)).trans hk)
  all_goals
    intro p hp q hq eq
    by_contra ne
    have bad := sep p hp q hq ne
    unfold dist at bad
    split_ifs at bad <;> omega

theorem nonbinary_of_complete (C : Complete) {a b c : ℕ} (lo : 3 ≤ min (min a b) c) :
    N a b c = Changes.count a b c := by
  by_cases hi : min (min a b) c ≤ 6
  · exact middle_of_complete C lo hi
  exact large_count (by omega)

theorem survival_all_of_complete (C : Complete) (lo : 3 ≤ minSide u) (h : Extends u v) :
    R h = surviving u v := by
  by_cases hi : minSide u ≤ 6
  · exact survival_of_complete C lo hi h
  exact (large_survival (by omega) h).trans
    ((nonbinary_of_complete C lo).trans (Loss.six_to_seven (by omega) v).symm)

theorem total_of_complete (C : Complete) {x y n : ℕ}
    (hx : 2 ≤ x) (hxy : x ≤ y) (hn : 2 ≤ n) : N x y n = Changes.total x y n := by
  rw [Changes.total]
  split
  · next he =>
    subst x
    exact binary_count hxy hn
  split
  · next he =>
    subst n
    rw [(exchange23 x y 2).1,(exchange12 x 2 y).1]
    exact binary_count hx (hx.trans hxy)
  exact nonbinary_of_complete C (by omega)

theorem step (x y n : ℕ) : Extends (x,y,n) (x,y,n+1) :=
  ⟨le_rfl,le_rfl,Nat.le_succ _⟩

end
end Hamming.Assembly
