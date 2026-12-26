module
public import Hamming.Bridge.Assemble
public import Hamming.Equality

@[expose] public section
namespace Hamming.Bridge

/-- Every minimum equalizer in the catalogue range comes from a presentation.
The shortest side may occur in any position, including ties. -/
theorem complete {a b c : ℕ} (S : Finset (Point a b c))
    (ha : 3 ≤ min (min a b) c) (ha' : min (min a b) c ≤ 6)
    (he : Equalizes S)
    (hk : S.card = value (min (min a b) c) (min (min a b) c) (min (min a b) c)) :
    ∃ e ∈ Realize.table, ∃ p : Orbit.Presentation e.rows (a,b,c),
      Orbit.image p = S ∧
      e.rows.length = value (min (min a b) c) (min (min a b) c) (min (min a b) c) :=
  complete_of_cover (@Equality.cover7) (@Equality.cover8) (@Equality.cover9) S ha ha' he hk

end Hamming.Bridge
