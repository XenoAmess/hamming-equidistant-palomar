module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid1 : Valid e1 :=
  certify e1 7 Flags.rows1 (by decide +kernel)
    Flags.flag1_0 Flags.flag1_1 Flags.flag1_2 Flags.flag1_3 Flags.flag1_4 Flags.flag1_5 Flags.flag1_6 Flags.flag1_7

theorem valid2 : Valid e2 :=
  certify e2 7 Flags.rows2 (by decide +kernel)
    Flags.flag2_0 Flags.flag2_1 Flags.flag2_2 Flags.flag2_3 Flags.flag2_4 Flags.flag2_5 Flags.flag2_6 Flags.flag2_7

theorem valid3 : Valid e3 :=
  certify e3 7 Flags.rows3 (by decide +kernel)
    Flags.flag3_0 Flags.flag3_1 Flags.flag3_2 Flags.flag3_3 Flags.flag3_4 Flags.flag3_5 Flags.flag3_6 Flags.flag3_7

theorem valid4 : Valid e4 :=
  certify e4 7 Flags.rows4 (by decide +kernel)
    Flags.flag4_0 Flags.flag4_1 Flags.flag4_2 Flags.flag4_3 Flags.flag4_4 Flags.flag4_5 Flags.flag4_6 Flags.flag4_7

theorem valid5 : Valid e5 :=
  certify e5 7 Flags.rows5 (by decide +kernel)
    Flags.flag5_0 Flags.flag5_1 Flags.flag5_2 Flags.flag5_3 Flags.flag5_4 Flags.flag5_5 Flags.flag5_6 Flags.flag5_7

theorem valid6 : Valid e6 :=
  certify e6 7 Flags.rows6 (by decide +kernel)
    Flags.flag6_0 Flags.flag6_1 Flags.flag6_2 Flags.flag6_3 Flags.flag6_4 Flags.flag6_5 Flags.flag6_6 Flags.flag6_7

theorem valid7 : Valid e7 :=
  certify e7 7 Flags.rows7 (by decide +kernel)
    Flags.flag7_0 Flags.flag7_1 Flags.flag7_2 Flags.flag7_3 Flags.flag7_4 Flags.flag7_5 Flags.flag7_6 Flags.flag7_7

theorem valid8 : Valid e8 :=
  certify e8 7 Flags.rows8 (by decide +kernel)
    Flags.flag8_0 Flags.flag8_1 Flags.flag8_2 Flags.flag8_3 Flags.flag8_4 Flags.flag8_5 Flags.flag8_6 Flags.flag8_7

theorem valid9 : Valid e9 :=
  certify e9 7 Flags.rows9 (by decide +kernel)
    Flags.flag9_0 Flags.flag9_1 Flags.flag9_2 Flags.flag9_3 Flags.flag9_4 Flags.flag9_5 Flags.flag9_6 Flags.flag9_7

theorem valid10 : Valid e10 :=
  certify e10 7 Flags.rows10 (by decide +kernel)
    Flags.flag10_0 Flags.flag10_1 Flags.flag10_2 Flags.flag10_3 Flags.flag10_4 Flags.flag10_5 Flags.flag10_6 Flags.flag10_7

end Hamming.Realize
