module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid211 : Valid e211 :=
  certify e211 9 Flags.rows211 (by decide +kernel)
    Flags.flag211_0 Flags.flag211_1 Flags.flag211_2 Flags.flag211_3 Flags.flag211_4 Flags.flag211_5 Flags.flag211_6 Flags.flag211_7

theorem valid212 : Valid e212 :=
  certify e212 9 Flags.rows212 (by decide +kernel)
    Flags.flag212_0 Flags.flag212_1 Flags.flag212_2 Flags.flag212_3 Flags.flag212_4 Flags.flag212_5 Flags.flag212_6 Flags.flag212_7

theorem valid213 : Valid e213 :=
  certify e213 9 Flags.rows213 (by decide +kernel)
    Flags.flag213_0 Flags.flag213_1 Flags.flag213_2 Flags.flag213_3 Flags.flag213_4 Flags.flag213_5 Flags.flag213_6 Flags.flag213_7

theorem valid214 : Valid e214 :=
  certify e214 9 Flags.rows214 (by decide +kernel)
    Flags.flag214_0 Flags.flag214_1 Flags.flag214_2 Flags.flag214_3 Flags.flag214_4 Flags.flag214_5 Flags.flag214_6 Flags.flag214_7

theorem valid215 : Valid e215 :=
  certify e215 9 Flags.rows215 (by decide +kernel)
    Flags.flag215_0 Flags.flag215_1 Flags.flag215_2 Flags.flag215_3 Flags.flag215_4 Flags.flag215_5 Flags.flag215_6 Flags.flag215_7

theorem valid216 : Valid e216 :=
  certify e216 9 Flags.rows216 (by decide +kernel)
    Flags.flag216_0 Flags.flag216_1 Flags.flag216_2 Flags.flag216_3 Flags.flag216_4 Flags.flag216_5 Flags.flag216_6 Flags.flag216_7

theorem valid217 : Valid e217 :=
  certify e217 9 Flags.rows217 (by decide +kernel)
    Flags.flag217_0 Flags.flag217_1 Flags.flag217_2 Flags.flag217_3 Flags.flag217_4 Flags.flag217_5 Flags.flag217_6 Flags.flag217_7

theorem valid218 : Valid e218 :=
  certify e218 9 Flags.rows218 (by decide +kernel)
    Flags.flag218_0 Flags.flag218_1 Flags.flag218_2 Flags.flag218_3 Flags.flag218_4 Flags.flag218_5 Flags.flag218_6 Flags.flag218_7

theorem valid219 : Valid e219 :=
  certify e219 9 Flags.rows219 (by decide +kernel)
    Flags.flag219_0 Flags.flag219_1 Flags.flag219_2 Flags.flag219_3 Flags.flag219_4 Flags.flag219_5 Flags.flag219_6 Flags.flag219_7

end Hamming.Realize
