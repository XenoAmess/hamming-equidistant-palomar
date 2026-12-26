module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid61 : Valid e61 :=
  certify e61 7 Flags.rows61 (by decide +kernel)
    Flags.flag61_0 Flags.flag61_1 Flags.flag61_2 Flags.flag61_3 Flags.flag61_4 Flags.flag61_5 Flags.flag61_6 Flags.flag61_7

theorem valid62 : Valid e62 :=
  certify e62 7 Flags.rows62 (by decide +kernel)
    Flags.flag62_0 Flags.flag62_1 Flags.flag62_2 Flags.flag62_3 Flags.flag62_4 Flags.flag62_5 Flags.flag62_6 Flags.flag62_7

theorem valid63 : Valid e63 :=
  certify e63 7 Flags.rows63 (by decide +kernel)
    Flags.flag63_0 Flags.flag63_1 Flags.flag63_2 Flags.flag63_3 Flags.flag63_4 Flags.flag63_5 Flags.flag63_6 Flags.flag63_7

theorem valid64 : Valid e64 :=
  certify e64 7 Flags.rows64 (by decide +kernel)
    Flags.flag64_0 Flags.flag64_1 Flags.flag64_2 Flags.flag64_3 Flags.flag64_4 Flags.flag64_5 Flags.flag64_6 Flags.flag64_7

theorem valid65 : Valid e65 :=
  certify e65 7 Flags.rows65 (by decide +kernel)
    Flags.flag65_0 Flags.flag65_1 Flags.flag65_2 Flags.flag65_3 Flags.flag65_4 Flags.flag65_5 Flags.flag65_6 Flags.flag65_7

theorem valid66 : Valid e66 :=
  certify e66 7 Flags.rows66 (by decide +kernel)
    Flags.flag66_0 Flags.flag66_1 Flags.flag66_2 Flags.flag66_3 Flags.flag66_4 Flags.flag66_5 Flags.flag66_6 Flags.flag66_7

theorem valid67 : Valid e67 :=
  certify e67 7 Flags.rows67 (by decide +kernel)
    Flags.flag67_0 Flags.flag67_1 Flags.flag67_2 Flags.flag67_3 Flags.flag67_4 Flags.flag67_5 Flags.flag67_6 Flags.flag67_7

theorem valid68 : Valid e68 :=
  certify e68 7 Flags.rows68 (by decide +kernel)
    Flags.flag68_0 Flags.flag68_1 Flags.flag68_2 Flags.flag68_3 Flags.flag68_4 Flags.flag68_5 Flags.flag68_6 Flags.flag68_7

theorem valid69 : Valid e69 :=
  certify e69 7 Flags.rows69 (by decide +kernel)
    Flags.flag69_0 Flags.flag69_1 Flags.flag69_2 Flags.flag69_3 Flags.flag69_4 Flags.flag69_5 Flags.flag69_6 Flags.flag69_7

theorem valid70 : Valid e70 :=
  certify e70 7 Flags.rows70 (by decide +kernel)
    Flags.flag70_0 Flags.flag70_1 Flags.flag70_2 Flags.flag70_3 Flags.flag70_4 Flags.flag70_5 Flags.flag70_6 Flags.flag70_7

end Hamming.Realize
