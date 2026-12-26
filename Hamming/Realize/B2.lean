module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid21 : Valid e21 :=
  certify e21 7 Flags.rows21 (by decide +kernel)
    Flags.flag21_0 Flags.flag21_1 Flags.flag21_2 Flags.flag21_3 Flags.flag21_4 Flags.flag21_5 Flags.flag21_6 Flags.flag21_7

theorem valid22 : Valid e22 :=
  certify e22 7 Flags.rows22 (by decide +kernel)
    Flags.flag22_0 Flags.flag22_1 Flags.flag22_2 Flags.flag22_3 Flags.flag22_4 Flags.flag22_5 Flags.flag22_6 Flags.flag22_7

theorem valid23 : Valid e23 :=
  certify e23 7 Flags.rows23 (by decide +kernel)
    Flags.flag23_0 Flags.flag23_1 Flags.flag23_2 Flags.flag23_3 Flags.flag23_4 Flags.flag23_5 Flags.flag23_6 Flags.flag23_7

theorem valid24 : Valid e24 :=
  certify e24 7 Flags.rows24 (by decide +kernel)
    Flags.flag24_0 Flags.flag24_1 Flags.flag24_2 Flags.flag24_3 Flags.flag24_4 Flags.flag24_5 Flags.flag24_6 Flags.flag24_7

theorem valid25 : Valid e25 :=
  certify e25 7 Flags.rows25 (by decide +kernel)
    Flags.flag25_0 Flags.flag25_1 Flags.flag25_2 Flags.flag25_3 Flags.flag25_4 Flags.flag25_5 Flags.flag25_6 Flags.flag25_7

theorem valid26 : Valid e26 :=
  certify e26 7 Flags.rows26 (by decide +kernel)
    Flags.flag26_0 Flags.flag26_1 Flags.flag26_2 Flags.flag26_3 Flags.flag26_4 Flags.flag26_5 Flags.flag26_6 Flags.flag26_7

theorem valid27 : Valid e27 :=
  certify e27 7 Flags.rows27 (by decide +kernel)
    Flags.flag27_0 Flags.flag27_1 Flags.flag27_2 Flags.flag27_3 Flags.flag27_4 Flags.flag27_5 Flags.flag27_6 Flags.flag27_7

theorem valid28 : Valid e28 :=
  certify e28 7 Flags.rows28 (by decide +kernel)
    Flags.flag28_0 Flags.flag28_1 Flags.flag28_2 Flags.flag28_3 Flags.flag28_4 Flags.flag28_5 Flags.flag28_6 Flags.flag28_7

theorem valid29 : Valid e29 :=
  certify e29 7 Flags.rows29 (by decide +kernel)
    Flags.flag29_0 Flags.flag29_1 Flags.flag29_2 Flags.flag29_3 Flags.flag29_4 Flags.flag29_5 Flags.flag29_6 Flags.flag29_7

theorem valid30 : Valid e30 :=
  certify e30 7 Flags.rows30 (by decide +kernel)
    Flags.flag30_0 Flags.flag30_1 Flags.flag30_2 Flags.flag30_3 Flags.flag30_4 Flags.flag30_5 Flags.flag30_6 Flags.flag30_7

end Hamming.Realize
