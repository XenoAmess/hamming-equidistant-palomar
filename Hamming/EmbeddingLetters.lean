module
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
/-! An assignment of letters that preserves and reflects equality is equivalent
to an injection of the support. It extends to a relabelling of any larger side. -/

namespace Hamming.Embedding
open scoped Classical
noncomputable section

variable {ι : Type} {s n m : ℕ} {f : ι → ℕ}

abbrev Assignment (n : ℕ) (f : ι → ℕ) :=
  {g : ι → Fin n // ∀ i j, g i = g j ↔ f i = f j}

structure Covers (f : ι → ℕ) (s : ℕ) : Prop where
  bound : ∀ i, f i < s
  full : ∀ a : Fin s, ∃ i, f i = a.val

def Covers.letter (h : Covers f s) (i : ι) : Fin s := ⟨f i, h.bound i⟩

def Covers.assign (h : Covers f s) (e : Fin s ↪ Fin n) : Assignment n f :=
  ⟨fun i => e (h.letter i), fun _ _ => e.injective.eq_iff.trans Fin.val_inj.symm⟩

theorem Covers.bijective (h : Covers f s) (n : ℕ) :
    Function.Bijective (h.assign (n:=n)) := by
  constructor
  · intro e e' he
    apply DFunLike.ext
    intro a
    obtain ⟨i, hi⟩ := h.full a
    rw [← show h.letter i = a from Fin.ext hi]
    exact congrFun (congrArg Subtype.val he) i
  · intro g
    let r := fun a => (h.full a).choose
    have hr (a : Fin s) : f (r a) = a.val := (h.full a).choose_spec
    let e : Fin s ↪ Fin n :=
      ⟨fun a => g.val (r a), fun a b hab =>
        Fin.ext ((hr a).symm.trans (((g.property _ _).mp hab).trans (hr b)))⟩
    refine ⟨e, Subtype.ext (funext fun i => ?_)⟩
    exact (g.property _ _).mpr (hr (h.letter i))

theorem Covers.card (h : Covers f s) (n : ℕ) [Fintype (Assignment n f)] :
    Fintype.card (Assignment n f) = n.descFactorial s := by
  rw [← Fintype.card_congr (Equiv.ofBijective _ (h.bijective n)),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- A larger alphabet has a permutation matching every assigned letter,
including when the support fills the whole alphabet. -/
theorem Covers.relabel (h : Covers f s) (g : Assignment n f) (hn : n ≤ m) :
    s ≤ m ∧ ∃ e : Equiv.Perm ℕ, (∀ x, e x < m ↔ x < m) ∧
      ∀ i, e (f i) = (g.val i).val := by
  obtain ⟨a, rfl⟩ := (h.bijective n).surjective g
  let b := a.trans (Fin.castLEEmb hn)
  have hs : s ≤ m := by simpa using Fintype.card_le_of_embedding b
  let c := Fin.castLEEmb hs
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair c b c.injective b.injective
  refine ⟨hs, e.extendDomain Fin.equivSubtype, ?_, ?_⟩
  · intro x
    by_cases hx : x < m
    · rw [Equiv.Perm.extendDomain_apply_subtype e Fin.equivSubtype hx]
      exact iff_of_true (Fin.equivSubtype (e (Fin.equivSubtype.symm ⟨x, hx⟩))).property hx
    · rw [Equiv.Perm.extendDomain_apply_not_subtype e Fin.equivSubtype hx]
  · intro i
    have eq := e.extendDomain_apply_image Fin.equivSubtype (c (h.letter i))
    rw [he] at eq
    exact eq

end
end Hamming.Embedding
