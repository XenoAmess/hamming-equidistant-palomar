module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid31 : Valid e31 :=
  certify e31 7 Flags.rows31 (by decide +kernel)
    Flags.flag31_0 Flags.flag31_1 Flags.flag31_2 Flags.flag31_3 Flags.flag31_4 Flags.flag31_5 Flags.flag31_6 Flags.flag31_7

theorem valid32 : Valid e32 :=
  certify e32 7 Flags.rows32 (by decide +kernel)
    Flags.flag32_0 Flags.flag32_1 Flags.flag32_2 Flags.flag32_3 Flags.flag32_4 Flags.flag32_5 Flags.flag32_6 Flags.flag32_7

theorem valid33 : Valid e33 :=
  certify e33 7 Flags.rows33 (by decide +kernel)
    Flags.flag33_0 Flags.flag33_1 Flags.flag33_2 Flags.flag33_3 Flags.flag33_4 Flags.flag33_5 Flags.flag33_6 Flags.flag33_7

theorem valid34 : Valid e34 :=
  certify e34 7 Flags.rows34 (by decide +kernel)
    Flags.flag34_0 Flags.flag34_1 Flags.flag34_2 Flags.flag34_3 Flags.flag34_4 Flags.flag34_5 Flags.flag34_6 Flags.flag34_7

theorem valid35 : Valid e35 :=
  certify e35 7 Flags.rows35 (by decide +kernel)
    Flags.flag35_0 Flags.flag35_1 Flags.flag35_2 Flags.flag35_3 Flags.flag35_4 Flags.flag35_5 Flags.flag35_6 Flags.flag35_7

theorem valid36 : Valid e36 :=
  certify e36 7 Flags.rows36 (by decide +kernel)
    Flags.flag36_0 Flags.flag36_1 Flags.flag36_2 Flags.flag36_3 Flags.flag36_4 Flags.flag36_5 Flags.flag36_6 Flags.flag36_7

theorem valid37 : Valid e37 :=
  certify e37 7 Flags.rows37 (by decide +kernel)
    Flags.flag37_0 Flags.flag37_1 Flags.flag37_2 Flags.flag37_3 Flags.flag37_4 Flags.flag37_5 Flags.flag37_6 Flags.flag37_7

theorem valid38 : Valid e38 :=
  certify e38 7 Flags.rows38 (by decide +kernel)
    Flags.flag38_0 Flags.flag38_1 Flags.flag38_2 Flags.flag38_3 Flags.flag38_4 Flags.flag38_5 Flags.flag38_6 Flags.flag38_7

theorem valid39 : Valid e39 :=
  certify e39 7 Flags.rows39 (by decide +kernel)
    Flags.flag39_0 Flags.flag39_1 Flags.flag39_2 Flags.flag39_3 Flags.flag39_4 Flags.flag39_5 Flags.flag39_6 Flags.flag39_7

theorem valid40 : Valid e40 :=
  certify e40 7 Flags.rows40 (by decide +kernel)
    Flags.flag40_0 Flags.flag40_1 Flags.flag40_2 Flags.flag40_3 Flags.flag40_4 Flags.flag40_5 Flags.flag40_6 Flags.flag40_7

end Hamming.Realize
