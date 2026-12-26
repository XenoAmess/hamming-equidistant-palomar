module
public import Hamming.AssemblyBase
public import Hamming.Survival

@[expose] public section
namespace Hamming.Assembly

open Formula Orbit
open scoped Classical
noncomputable section

variable {u v : Row}

/-- All three old alphabets embed as initial segments of the new ones. -/
def Extends (u v : Row) : Prop :=
  u.1 ≤ v.1 ∧ u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2

theorem Extends.refl (u : Row) : Extends u u := ⟨le_rfl,le_rfl,le_rfl⟩

def incl (h : Extends u v) (x : Pt u) : Pt v :=
  (Fin.castLE h.1 x.1, Fin.castLE h.2.1 x.2.1, Fin.castLE h.2.2 x.2.2)

/-- Count old bases whose images under the natural inclusion still equalize. -/
def R (h : Extends u v) : ℕ :=
  Fintype.card {S : Finset (Pt u) // Basis S ∧ Equalizes (S.image (incl h))}

theorem incl_injective (h : Extends u v) : Function.Injective (incl h) := by
  intro x y e
  have eq := congrArg (encode (n:=v)) e
  simpa [incl, encode, Prod.ext_iff, Fin.val_eq_val] using eq

theorem dist_incl (h : Extends u v) (x y : Pt u) :
    dist (incl h x) (incl h y) = dist x y := by
  simp [dist, incl]

theorem restrict (h : Extends u v) {S : Finset (Pt u)}
    (survives : Equalizes (S.image (incl h))) : Equalizes S := by
  have out (x) (hx : x ∉ S) : incl h x ∉ S.image (incl h) := by
    intro hm
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hm
    exact hx (incl_injective h he ▸ hz)
  intro x hx y hy ne
  obtain ⟨w,hw,he⟩ := survives _ (out x hx) _ (out y hy) (fun e => ne (incl_injective h e))
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
  exact ⟨z,hz,by rwa [dist_incl,dist_incl] at he⟩

/-- The unrestricted witness test on raw rows agrees with the outside-pair
condition on the image. The nonempty hypothesis is needed for repeated rows. -/
theorem survives_iff (h : Extends u v) (S : Finset (Pt u)) (hs : S.Nonempty) :
    Survives (n:=u) v S ↔ Equalizes (S.image (incl h)) := by
  have fits (x : Pt v) : Inside v.1 v.2.1 v.2.2 (encode (n:=v) x) :=
    ⟨x.1.isLt,x.2.1.isLt,x.2.2.isLt⟩
  have inj : Function.Injective (encode (n:=v)) := by
    intro x y eq
    simpa [encode, Prod.ext_iff, Fin.val_eq_val] using eq
  have onto (x : Row) (hx : Inside v.1 v.2.1 v.2.2 x) :
      ∃ p : Pt v, encode (n:=v) p = x :=
    ⟨(⟨x.1,hx.1⟩,⟨x.2.1,hx.2.1⟩,⟨x.2.2,hx.2.2⟩),rfl⟩
  have hd (x : Pt v) (z : Pt u) : D (encode (n:=v) x) (encode (n:=u) z) = dist x (incl h z) := by
    change D (encode (n:=v) x) (encode (n:=v) (incl h z)) = _
    simp [D,encode,dist,Fin.val_eq_val]
  constructor
  · intro ok x hx y hy _
    obtain ⟨z,hz,e⟩ := ok _ _ (fits x) (fits y)
    have mem : incl h z ∈ S.image (incl h) := Finset.mem_image_of_mem _ hz
    rcases e with e|e|e
    · exact (hx ((inj (show encode (n:=v) x = encode (n:=v) (incl h z) from e)).symm ▸ mem)).elim
    · exact (hy ((inj (show encode (n:=v) y = encode (n:=v) (incl h z) from e)).symm ▸ mem)).elim
    · exact ⟨_,mem,by rwa [hd,hd] at e⟩
  · intro ok x y hx hy
    obtain ⟨p,rfl⟩ := onto x hx
    obtain ⟨q,rfl⟩ := onto y hy
    by_cases hp : p ∈ S.image (incl h)
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
      exact ⟨z,hz,.inl rfl⟩
    by_cases hq : q ∈ S.image (incl h)
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq
      exact ⟨z,hz,.inr (.inl rfl)⟩
    by_cases ne : p = q
    · obtain ⟨z,hz⟩ := hs
      exact ⟨z,hz,.inr (.inr (by rw [ne]))⟩
    obtain ⟨w,hw,e⟩ := ok p hp q hq ne
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨z,hz,.inr (.inr (by rw [hd,hd,e]))⟩

theorem R_self (u : Row) : R (Extends.refl u) = N u.1 u.2.1 u.2.2 := by
  unfold R N
  refine Fintype.card_congr (Equiv.subtypeEquivRight ?_)
  intro S
  have eq : incl (Extends.refl u) = id := rfl
  rw [eq, Finset.image_id]
  exact ⟨And.left,fun h => ⟨h,h.1⟩⟩

end
end Hamming.Assembly
