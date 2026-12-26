module
public import Hamming.Bridge.Transport
public import Hamming.Bridge.Match7
public import Hamming.Bridge.Match8
public import Hamming.Bridge.Match9

@[expose] public section
namespace Hamming.Bridge
open Equality

/-- Interface to the independent census for one range of side lengths. -/
def Enumeration (P : ℕ → Prop) (k : ℕ) (ts : List (List Row)) : Prop :=
  ∀ {a b c : ℕ} (S : Finset (Point a b c)), P a → a ≤ b → a ≤ c → Equalizes S →
    S.card = k → ∃ L ∈ ts, Renamed S L ∧ L.Nodup ∧ EqualList a b c L

private theorem apply_enumeration {P : ℕ → Prop} {k : ℕ} {ts : List (List Row)}
    (C : Enumeration P k ts) (M : ∀ t ∈ ts, Covered t)
    {a b c : ℕ} (S : Finset (Point a b c)) (ha : P a) (hb : a ≤ b) (hc : a ≤ c)
    (he : Equalizes S) (hk : S.card = k) : Realized S k := by
  obtain ⟨L,hL,origin,_,_⟩ := C S ha hb hc he hk
  exact realize_of_renamed (M L hL) origin hk

variable (C7 : Enumeration (· = 3) 7 list7) (C8 : Enumeration (· = 4) 8 list8)
  (C9 : Enumeration (fun a => 5 ≤ a ∧ a ≤ 6) 9 list9)
include C7 C8 C9

private theorem first_shortest {a b c : ℕ} (S : Finset (Point a b c))
    (ha : 3 ≤ a) (ha' : a ≤ 6) (hb : a ≤ b) (hc : a ≤ c)
    (he : Equalizes S) (hk : S.card = value a a a) : Realized S (value a a a) := by
  rcases show a = 3 ∨ a = 4 ∨ (5 ≤ a ∧ a ≤ 6) by omega with rfl | rfl | h
  · exact apply_enumeration C7 covered7 S rfl hb hc he hk
  · exact apply_enumeration C8 covered8 S rfl hb hc he hk
  · have val : value a a a = 9 := by unfold value; split_ifs <;> omega
    rw [val] at hk ⊢
    exact apply_enumeration C9 covered9 S h hb hc he hk

theorem complete_of_cover {a b c : ℕ} (S : Finset (Point a b c))
    (ha : 3 ≤ min (min a b) c) (ha' : min (min a b) c ≤ 6)
    (he : Equalizes S)
    (hk : S.card = value (min (min a b) c) (min (min a b) c) (min (min a b) c)) :
    Realized S (value (min (min a b) c) (min (min a b) c) (min (min a b) c)) := by
  have short := @first_shortest C7 C8 C9
  by_cases x : min (min a b) c = a
  · rw [x] at ha ha' hk ⊢
    exact short S ha ha' (by omega) (by omega) he hk
  obtain ⟨he', hk'⟩ := rotated he hk
  apply realized_of_rotated
  by_cases y : min (min a b) c = b
  · rw [y] at ha ha' hk' ⊢
    exact short _ ha ha' (by omega) (by omega) he' hk'
  have z : min (min a b) c = c := by omega
  rw [z] at ha ha' hk' ⊢
  obtain ⟨he'', hk''⟩ := rotated he' hk'
  exact realized_of_rotated (short _ ha ha' (by omega) (by omega) he'' hk'')

end Hamming.Bridge
