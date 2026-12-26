module
public import Hamming.CrossArray
public import Hamming.CrossThird

@[expose] public section
/-! The independent weighted enumeration on prescribed supports.
Every quotient below is exact after collecting the third partitions
having the same intersection table and passing the specified test. -/

namespace Hamming.Cross
open Finset
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 512

variable {a b c : ℕ} {P : Family a b c}

def divisor (m : Matrix a b) := den (sizeKey m) * den (vectorKey m) * cellFactor m

def weight (m : Matrix a b) (P : Family a b c) :=
  Fintype.card (Partitions m P) * (a.factorial * b.factorial * c.factorial) / divisor m

theorem divisor_pos (m : Matrix a b) : 0 < divisor m :=
  Nat.mul_pos (Nat.mul_pos (prod_factorial_pos _ _) (prod_factorial_pos _ _)) (cell_pos m)

/-- Clearing the full denominator gives the coefficient for an arbitrary
intersection table, even when a single partition would have fractional weight. -/
theorem weight_identity (m : Matrix a b) (hP : Stable P) :
    Fintype.card (Assignments m P) * divisor m =
      Fintype.card (Partitions m P) * (a.factorial * b.factorial * c.factorial) := by
  rw [Fintype.card_prod,Fintype.card_prod,divisor,
    ← tied_count (sizeKey m), ← tied_count (vectorKey m)]
  calc
    _ = Fintype.card (Labelled m P) * cellFactor m *
      ((Fintype.card (Tied (sizeKey m)) * den (sizeKey m)) *
       (Fintype.card (Tied (vectorKey m)) * den (vectorKey m))) := by ac_rfl
    _ = _ := by rw [← third_count m hP]; ac_rfl

theorem weight_eq (m : Matrix a b) (hP : Stable P) :
    weight m P = Fintype.card (Assignments m P) := by
  rw [weight, ← weight_identity m hP, Nat.mul_div_cancel _ (divisor_pos m)]

/-- This order of operations divides the third-column sum first. -/
theorem weight_staged (m : Matrix a b) (hP : Stable P) :
    weight m P = Fintype.card (Partitions m P) * c.factorial / cellFactor m *
      (a.factorial / den (sizeKey m)) * (b.factorial / den (vectorKey m)) := by
  have h₁ : 0 < den (sizeKey m) := prod_factorial_pos _ _
  have h₂ : 0 < den (vectorKey m) := prod_factorial_pos _ _
  rw [weight_eq m hP, Fintype.card_prod,Fintype.card_prod,third_count m hP,
    ← tied_count (sizeKey m), ← tied_count (vectorKey m),
    Nat.mul_div_cancel _ (cell_pos m), Nat.mul_div_cancel _ h₁, Nat.mul_div_cancel _ h₂]
  ac_rfl

def census (k : ℕ) (P : Family a b c) :=
  ∑ d : Table a b c k, weight (natMatrix d.val) P

/-- No orbit catalogue is used. Sorting the first two columns and running
through the unlabelled third partitions counts every set exactly once. -/
theorem second_enumeration (k : ℕ) (hP : Stable P) :
    Fintype.card (Fixed k P) = census k P := by
  rw [fixed_card k hP, census]
  exact sum_congr rfl fun d _ => (weight_eq (natMatrix d.val) hP).symm

theorem stable_equalizes : Stable (Equalizes (a:=a) (b:=b) (c:=c)) := by
  intro p q r S h x hx y hy hxy
  let e := p.prodCongr (q.prodCongr r)
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  have ho (t : Point a b c) (ht : e t ∉ rename p q r S) : t ∉ S :=
    fun hmem => ht (mem_image_of_mem _ hmem)
  obtain ⟨z,hz,he⟩ := h u (ho u hx) v (ho v hy) (fun eq => hxy (congrArg e eq))
  refine ⟨e z,mem_image_of_mem _ hz,?_⟩
  simpa [dist,e] using he

variable {x y z : ℕ}

/-- A prescribed support may fill an axis or have any number of spares. -/
def tested (u : Fin a ↪ Fin x) (v : Fin b ↪ Fin y) (w : Fin c ↪ Fin z) :
    Family a b c :=
  fun S => Equalizes (S.image fun t => (u t.1, v t.2.1, w t.2.2))

theorem stable_tested (u : Fin a ↪ Fin x) (v : Fin b ↪ Fin y) (w : Fin c ↪ Fin z) :
    Stable (tested u v w) := by
  intro p q r S h
  obtain ⟨p',hp⟩ := Equiv.Perm.exists_extending_pair u (u ∘ p) u.injective
    (u.injective.comp p.injective)
  obtain ⟨q',hq⟩ := Equiv.Perm.exists_extending_pair v (v ∘ q) v.injective
    (v.injective.comp q.injective)
  obtain ⟨r',hr⟩ := Equiv.Perm.exists_extending_pair w (w ∘ r) w.injective
    (w.injective.comp r.injective)
  unfold tested at h ⊢
  have he := stable_equalizes p' q' r' _ h
  simpa only [rename,image_image,Function.comp_def,hp,hq,hr] using he

theorem equalizer_enumeration (k : ℕ) (u : Fin a ↪ Fin x) (v : Fin b ↪ Fin y)
    (w : Fin c ↪ Fin z) :
    Fintype.card (Fixed k (tested u v w)) = census k (tested u v w) :=
  second_enumeration k (stable_tested u v w)

/-- Prior to the test the weighted enumeration recovers every subset. -/
theorem unfiltered (a b c k : ℕ) :
    (a*b*c).choose k =
      ∑ i : Fin (a+1), ∑ j : Fin (b+1), ∑ t : Fin (c+1),
        a.choose i * b.choose j * c.choose t *
          census k (fun _ : Finset (Point i j t) => True) := by
  rw [all_supports]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
  rw [← second_enumeration (P:=fun _ : Finset (Point i j t) => True) k (fun _ _ _ _ h => h)]
  congr 2
  exact Subsingleton.elim _ _

/-- Three diagonal cells, each using all three labels, give weight 1/6
per unlabelled partition before summation. -/
def threeDiagonal : Matrix 3 3 := fun i j => if i = j then 3 else 0

theorem fractional_example :
    Admissible 9 threeDiagonal ∧
    Nonempty (Partitions threeDiagonal (fun _ : Finset (Point 3 3 3) => True)) ∧
    divisor threeDiagonal = 1296 ∧
    ¬ divisor threeDiagonal ∣ (3).factorial * (3).factorial * (3).factorial := by
  refine ⟨?_,?_,by decide +kernel,by decide +kernel⟩
  · unfold Admissible Ordered Antitone
    decide +kernel
  · have t (i j) : threeDiagonal i j ≤ 3 := by unfold threeDiagonal; split <;> decide
    let f : Slot threeDiagonal → Fin 3 := fun u =>
      ⟨u.2.2.val,lt_of_lt_of_le u.2.2.isLt (t _ _)⟩
    have inj : Distinct f := fun _ _ _ _ e => Fin.ext (congrArg (@Fin.val 3) e)
    have surj : Function.Surjective f := fun x => ⟨⟨0,0,x⟩,rfl⟩
    exact ⟨forgetNames ⟨f,inj,surj,trivial⟩⟩

end
end Hamming.Cross
