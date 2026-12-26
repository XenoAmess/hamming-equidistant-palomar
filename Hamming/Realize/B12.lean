module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid121 : Valid e121 :=
  certify e121 7 Flags.rows121 (by decide +kernel)
    Flags.flag121_0 Flags.flag121_1 Flags.flag121_2 Flags.flag121_3 Flags.flag121_4 Flags.flag121_5 Flags.flag121_6 Flags.flag121_7

theorem valid122 : Valid e122 :=
  certify e122 7 Flags.rows122 (by decide +kernel)
    Flags.flag122_0 Flags.flag122_1 Flags.flag122_2 Flags.flag122_3 Flags.flag122_4 Flags.flag122_5 Flags.flag122_6 Flags.flag122_7

theorem valid123 : Valid e123 :=
  certify e123 7 Flags.rows123 (by decide +kernel)
    Flags.flag123_0 Flags.flag123_1 Flags.flag123_2 Flags.flag123_3 Flags.flag123_4 Flags.flag123_5 Flags.flag123_6 Flags.flag123_7

theorem valid124 : Valid e124 :=
  certify e124 7 Flags.rows124 (by decide +kernel)
    Flags.flag124_0 Flags.flag124_1 Flags.flag124_2 Flags.flag124_3 Flags.flag124_4 Flags.flag124_5 Flags.flag124_6 Flags.flag124_7

theorem valid125 : Valid e125 :=
  certify e125 7 Flags.rows125 (by decide +kernel)
    Flags.flag125_0 Flags.flag125_1 Flags.flag125_2 Flags.flag125_3 Flags.flag125_4 Flags.flag125_5 Flags.flag125_6 Flags.flag125_7

theorem valid126 : Valid e126 :=
  certify e126 7 Flags.rows126 (by decide +kernel)
    Flags.flag126_0 Flags.flag126_1 Flags.flag126_2 Flags.flag126_3 Flags.flag126_4 Flags.flag126_5 Flags.flag126_6 Flags.flag126_7

theorem valid127 : Valid e127 :=
  certify e127 7 Flags.rows127 (by decide +kernel)
    Flags.flag127_0 Flags.flag127_1 Flags.flag127_2 Flags.flag127_3 Flags.flag127_4 Flags.flag127_5 Flags.flag127_6 Flags.flag127_7

theorem valid128 : Valid e128 :=
  certify e128 7 Flags.rows128 (by decide +kernel)
    Flags.flag128_0 Flags.flag128_1 Flags.flag128_2 Flags.flag128_3 Flags.flag128_4 Flags.flag128_5 Flags.flag128_6 Flags.flag128_7

theorem valid129 : Valid e129 :=
  certify e129 7 Flags.rows129 (by decide +kernel)
    Flags.flag129_0 Flags.flag129_1 Flags.flag129_2 Flags.flag129_3 Flags.flag129_4 Flags.flag129_5 Flags.flag129_6 Flags.flag129_7

theorem valid130 : Valid e130 :=
  certify e130 7 Flags.rows130 (by decide +kernel)
    Flags.flag130_0 Flags.flag130_1 Flags.flag130_2 Flags.flag130_3 Flags.flag130_4 Flags.flag130_5 Flags.flag130_6 Flags.flag130_7

end Hamming.Realize
