module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid131 : Valid e131 :=
  certify e131 7 Flags.rows131 (by decide +kernel)
    Flags.flag131_0 Flags.flag131_1 Flags.flag131_2 Flags.flag131_3 Flags.flag131_4 Flags.flag131_5 Flags.flag131_6 Flags.flag131_7

theorem valid132 : Valid e132 :=
  certify e132 7 Flags.rows132 (by decide +kernel)
    Flags.flag132_0 Flags.flag132_1 Flags.flag132_2 Flags.flag132_3 Flags.flag132_4 Flags.flag132_5 Flags.flag132_6 Flags.flag132_7

theorem valid133 : Valid e133 :=
  certify e133 7 Flags.rows133 (by decide +kernel)
    Flags.flag133_0 Flags.flag133_1 Flags.flag133_2 Flags.flag133_3 Flags.flag133_4 Flags.flag133_5 Flags.flag133_6 Flags.flag133_7

theorem valid134 : Valid e134 :=
  certify e134 7 Flags.rows134 (by decide +kernel)
    Flags.flag134_0 Flags.flag134_1 Flags.flag134_2 Flags.flag134_3 Flags.flag134_4 Flags.flag134_5 Flags.flag134_6 Flags.flag134_7

theorem valid135 : Valid e135 :=
  certify e135 7 Flags.rows135 (by decide +kernel)
    Flags.flag135_0 Flags.flag135_1 Flags.flag135_2 Flags.flag135_3 Flags.flag135_4 Flags.flag135_5 Flags.flag135_6 Flags.flag135_7

theorem valid136 : Valid e136 :=
  certify e136 7 Flags.rows136 (by decide +kernel)
    Flags.flag136_0 Flags.flag136_1 Flags.flag136_2 Flags.flag136_3 Flags.flag136_4 Flags.flag136_5 Flags.flag136_6 Flags.flag136_7

theorem valid137 : Valid e137 :=
  certify e137 8 Flags.rows137 (by decide +kernel)
    Flags.flag137_0 Flags.flag137_1 Flags.flag137_2 Flags.flag137_3 Flags.flag137_4 Flags.flag137_5 Flags.flag137_6 Flags.flag137_7

theorem valid138 : Valid e138 :=
  certify e138 8 Flags.rows138 (by decide +kernel)
    Flags.flag138_0 Flags.flag138_1 Flags.flag138_2 Flags.flag138_3 Flags.flag138_4 Flags.flag138_5 Flags.flag138_6 Flags.flag138_7

theorem valid139 : Valid e139 :=
  certify e139 8 Flags.rows139 (by decide +kernel)
    Flags.flag139_0 Flags.flag139_1 Flags.flag139_2 Flags.flag139_3 Flags.flag139_4 Flags.flag139_5 Flags.flag139_6 Flags.flag139_7

theorem valid140 : Valid e140 :=
  certify e140 8 Flags.rows140 (by decide +kernel)
    Flags.flag140_0 Flags.flag140_1 Flags.flag140_2 Flags.flag140_3 Flags.flag140_4 Flags.flag140_5 Flags.flag140_6 Flags.flag140_7

end Hamming.Realize
