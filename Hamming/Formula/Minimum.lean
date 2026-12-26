module
public import Hamming.Formula.Zero
public import Hamming.Formula.Invert

@[expose] public section
namespace Hamming.Formula

open Assembly Orbit Realize Embedding
open scoped Classical
noncomputable section

def multiplicities (k : ℕ) (s : Row) : ℕ :=
  ((List.range k).map fun i => ([s.1,s.2.1,s.2.2].count (i+1)).factorial).prod

theorem minimum_assignments : ∀ t ∈ table,
    prescribed t t.support (leastBox t.rows.length t.support) =
      factorials t.support * multiplicities t.rows.length t.support := by decide +kernel

theorem minimum_inclusion (t : Entry) : Extends t.support (leastBox t.rows.length t.support) :=
  ⟨le_max_right .., le_max_right .., le_max_right ..⟩

theorem minimum_contribution (t : Entry) (ht : t ∈ table) :
    Fintype.card {S : Finset (Pt t.support) //
      (Equalizes (S.image (incl (minimum_inclusion t))) ∧ FullSupport t.support S) ∧
        ∃ p : Presentation t.rows t.support, image p = S} * t.group =
      factorials t.support * multiplicities t.rows.length t.support := by
  let v := leastBox t.rows.length t.support
  let P := fun S : Finset (Pt t.support) => Survives (n:=t.support) v S ∧ FullSupport t.support S
  have h := minimum_inclusion t
  have hq := orbit_count t.rows t.support P (verified t ht).rows.1
  rw [Automorph.table_card t ht] at hq
  have hc := fixed_card (verified t ht) h.1 h.2.1 h.2.2
  rw [← prescribed_perm, minimum_assignments t ht] at hc
  have cc {A B : Type} {i : Fintype A} {j : Fintype B} (e : A ≃ B) :
      @Fintype.card A i = @Fintype.card B j := @Fintype.card_congr A B i j e
  refine Eq.trans ?_ (hq.symm.trans ?_)
  · apply congrArg (· * t.group)
    apply cc
    apply Equiv.subtypeEquivRight
    intro S
    by_cases r : ∃ p : Presentation t.rows t.support, image p = S
    · obtain ⟨p,ep⟩ := r
      have pos : 0 < t.rows.length := by
        have lo := (verified t ht).fields.2.1
        omega
      have ne : S.Nonempty := Finset.card_pos.mp (by
        rw [← ep, image_card p (verified t ht).rows.1]
        exact pos)
      unfold P
      rw [← Assembly.survives_iff h S ne]
    · simp [r]
  · exact (cc (Equiv.refl _)).trans hc

theorem fullMask_box : ∀ p ∈ Changes.fixed,
    ambient p (fullMask p) = leastBox p.1 p.2.1 := by decide +kernel

/-- A single template may give a negative coefficient before aggregation. -/
theorem negative_example :
    coefficient (fun x => if accepts e1 (7 - encodeSubset x) then 1 else 0)
      ({0,1} : Finset (Fin 3)) = -1 := by decide +kernel

end
end Hamming.Formula
