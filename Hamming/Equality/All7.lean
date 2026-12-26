module
public import Hamming.EqualityAssembly
public import Hamming.Equality.M7_0
public import Hamming.Equality.M7_1
public import Hamming.Equality.M7_2
public import Hamming.Equality.M7_3
public import Hamming.Equality.M7_4
public import Hamming.Equality.M7_5
public import Hamming.Equality.M7_7
public import Hamming.Equality.M7_8

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem b7_0 : Block 7 aL7_0 l7_0 :=
  block vL7_0 dL7_0 mL7_0 vE7_0 oE7_0 (by decide +kernel)
theorem b7_1 : Block 7 aL7_1 l7_1 :=
  block vL7_1 dL7_1 mL7_1 vE7_1 oE7_1 (by decide +kernel)
theorem b7_2 : Block 7 aL7_2 l7_2 :=
  block vL7_2 dL7_2 mL7_2 vE7_2 oE7_2 (by decide +kernel)
theorem b7_3 : Block 7 aL7_3 l7_3 :=
  block vL7_3 dL7_3 mL7_3 vE7_3 oE7_3 (by decide +kernel)
theorem b7_4 : Block 7 aL7_4 l7_4 :=
  block vL7_4 dL7_4 mL7_4 vE7_4 oE7_4 (by decide +kernel)
theorem b7_5 : Block 7 aL7_5 l7_5 :=
  block vL7_5 dL7_5 mL7_5 vE7_5 oE7_5 (by decide +kernel)
theorem b7_7 : Block 7 aL7_7 l7_7 :=
  block vL7_7 dL7_7 mL7_7 vE7_7 oE7_7 (by decide +kernel)
theorem b7_8 : Block 7 aL7_8 l7_8 :=
  block vL7_8 dL7_8 mL7_8 vE7_8 oE7_8 (by decide +kernel)

theorem cover7 {a b c : ℕ} (S : Finset (Point a b c)) (ha : a = 3)
    (hb : a ≤ b) (hc : a ≤ c) (he : Equalizes S) (hk : S.card = 7) :
    ∃ L ∈ list7, Renamed S L ∧ L.Nodup ∧ EqualList a b c L := by
  exact conclude (cap := 3) (push b7_0 (push b7_1 (push b7_2 (push b7_3 (push b7_4 (push b7_5 (push b7_7 (push b7_8 (zero 7)))))))))
    (beq_iff_eq.mp (by decide +kernel)) S he hk
    (by omega) (by omega) (by omega) (by omega) (by omega)

end Hamming.Equality
