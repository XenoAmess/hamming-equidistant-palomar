module
public import Hamming.EqualityAssembly
public import Hamming.Equality.M8_0
public import Hamming.Equality.M8_1
public import Hamming.Equality.M8_2
public import Hamming.Equality.M8_3
public import Hamming.Equality.M8_4
public import Hamming.Equality.M8_5
public import Hamming.Equality.M8_6
public import Hamming.Equality.M8_7
public import Hamming.Equality.M8_8
public import Hamming.Equality.M8_9
public import Hamming.Equality.M8_10
public import Hamming.Equality.M8_12
public import Hamming.Equality.M8_13
public import Hamming.Equality.M8_14
public import Hamming.Equality.M8_17

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem b8_0 : Block 8 aL8_0 l8_0 :=
  block vL8_0 dL8_0 mL8_0 vE8_0 oE8_0 (by decide +kernel)
theorem b8_1 : Block 8 aL8_1 l8_1 :=
  block vL8_1 dL8_1 mL8_1 vE8_1 oE8_1 (by decide +kernel)
theorem b8_2 : Block 8 aL8_2 l8_2 :=
  block vL8_2 dL8_2 mL8_2 vE8_2 oE8_2 (by decide +kernel)
theorem b8_3 : Block 8 aL8_3 l8_3 :=
  block vL8_3 dL8_3 mL8_3 vE8_3 oE8_3 (by decide +kernel)
theorem b8_4 : Block 8 aL8_4 l8_4 :=
  block vL8_4 dL8_4 mL8_4 vE8_4 oE8_4 (by decide +kernel)
theorem b8_5 : Block 8 aL8_5 l8_5 :=
  block vL8_5 dL8_5 mL8_5 vE8_5 oE8_5 (by decide +kernel)
theorem b8_6 : Block 8 aL8_6 l8_6 :=
  block vL8_6 dL8_6 mL8_6 vE8_6 oE8_6 (by decide +kernel)
theorem b8_7 : Block 8 aL8_7 l8_7 :=
  block vL8_7 dL8_7 mL8_7 vE8_7 oE8_7 (by decide +kernel)
theorem b8_8 : Block 8 aL8_8 l8_8 :=
  block vL8_8 dL8_8 mL8_8 vE8_8 oE8_8 (by decide +kernel)
theorem b8_9 : Block 8 aL8_9 l8_9 :=
  block vL8_9 dL8_9 mL8_9 vE8_9 oE8_9 (by decide +kernel)
theorem b8_10 : Block 8 aL8_10 l8_10 :=
  block vL8_10 dL8_10 mL8_10 vE8_10 oE8_10 (by decide +kernel)
theorem b8_12 : Block 8 aL8_12 l8_12 :=
  block vL8_12 dL8_12 mL8_12 vE8_12 oE8_12 (by decide +kernel)
theorem b8_13 : Block 8 aL8_13 l8_13 :=
  block vL8_13 dL8_13 mL8_13 vE8_13 oE8_13 (by decide +kernel)
theorem b8_14 : Block 8 aL8_14 l8_14 :=
  block vL8_14 dL8_14 mL8_14 vE8_14 oE8_14 (by decide +kernel)
theorem b8_17 : Block 8 aL8_17 l8_17 :=
  block vL8_17 dL8_17 mL8_17 vE8_17 oE8_17 (by decide +kernel)

theorem cover8 {a b c : ℕ} (S : Finset (Point a b c)) (ha : a = 4)
    (hb : a ≤ b) (hc : a ≤ c) (he : Equalizes S) (hk : S.card = 8) :
    ∃ L ∈ list8, Renamed S L ∧ L.Nodup ∧ EqualList a b c L := by
  exact conclude (cap := 4) (push b8_0 (push b8_1 (push b8_2 (push b8_3 (push b8_4 (push b8_5 (push b8_6 (push b8_7 (push b8_8 (push b8_9 (push b8_10 (push b8_12 (push b8_13 (push b8_14 (push b8_17 (zero 8))))))))))))))))
    (beq_iff_eq.mp (by decide +kernel)) S he hk
    (by omega) (by omega) (by omega) (by omega) (by omega)

end Hamming.Equality
