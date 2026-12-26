module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid81 : Valid e81 :=
  certify e81 7 Flags.rows81 (by decide +kernel)
    Flags.flag81_0 Flags.flag81_1 Flags.flag81_2 Flags.flag81_3 Flags.flag81_4 Flags.flag81_5 Flags.flag81_6 Flags.flag81_7

theorem valid82 : Valid e82 :=
  certify e82 7 Flags.rows82 (by decide +kernel)
    Flags.flag82_0 Flags.flag82_1 Flags.flag82_2 Flags.flag82_3 Flags.flag82_4 Flags.flag82_5 Flags.flag82_6 Flags.flag82_7

theorem valid83 : Valid e83 :=
  certify e83 7 Flags.rows83 (by decide +kernel)
    Flags.flag83_0 Flags.flag83_1 Flags.flag83_2 Flags.flag83_3 Flags.flag83_4 Flags.flag83_5 Flags.flag83_6 Flags.flag83_7

theorem valid84 : Valid e84 :=
  certify e84 7 Flags.rows84 (by decide +kernel)
    Flags.flag84_0 Flags.flag84_1 Flags.flag84_2 Flags.flag84_3 Flags.flag84_4 Flags.flag84_5 Flags.flag84_6 Flags.flag84_7

theorem valid85 : Valid e85 :=
  certify e85 7 Flags.rows85 (by decide +kernel)
    Flags.flag85_0 Flags.flag85_1 Flags.flag85_2 Flags.flag85_3 Flags.flag85_4 Flags.flag85_5 Flags.flag85_6 Flags.flag85_7

theorem valid86 : Valid e86 :=
  certify e86 7 Flags.rows86 (by decide +kernel)
    Flags.flag86_0 Flags.flag86_1 Flags.flag86_2 Flags.flag86_3 Flags.flag86_4 Flags.flag86_5 Flags.flag86_6 Flags.flag86_7

theorem valid87 : Valid e87 :=
  certify e87 7 Flags.rows87 (by decide +kernel)
    Flags.flag87_0 Flags.flag87_1 Flags.flag87_2 Flags.flag87_3 Flags.flag87_4 Flags.flag87_5 Flags.flag87_6 Flags.flag87_7

theorem valid88 : Valid e88 :=
  certify e88 7 Flags.rows88 (by decide +kernel)
    Flags.flag88_0 Flags.flag88_1 Flags.flag88_2 Flags.flag88_3 Flags.flag88_4 Flags.flag88_5 Flags.flag88_6 Flags.flag88_7

theorem valid89 : Valid e89 :=
  certify e89 7 Flags.rows89 (by decide +kernel)
    Flags.flag89_0 Flags.flag89_1 Flags.flag89_2 Flags.flag89_3 Flags.flag89_4 Flags.flag89_5 Flags.flag89_6 Flags.flag89_7

theorem valid90 : Valid e90 :=
  certify e90 7 Flags.rows90 (by decide +kernel)
    Flags.flag90_0 Flags.flag90_1 Flags.flag90_2 Flags.flag90_3 Flags.flag90_4 Flags.flag90_5 Flags.flag90_6 Flags.flag90_7

end Hamming.Realize
