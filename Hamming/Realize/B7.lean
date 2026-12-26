module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid71 : Valid e71 :=
  certify e71 7 Flags.rows71 (by decide +kernel)
    Flags.flag71_0 Flags.flag71_1 Flags.flag71_2 Flags.flag71_3 Flags.flag71_4 Flags.flag71_5 Flags.flag71_6 Flags.flag71_7

theorem valid72 : Valid e72 :=
  certify e72 7 Flags.rows72 (by decide +kernel)
    Flags.flag72_0 Flags.flag72_1 Flags.flag72_2 Flags.flag72_3 Flags.flag72_4 Flags.flag72_5 Flags.flag72_6 Flags.flag72_7

theorem valid73 : Valid e73 :=
  certify e73 7 Flags.rows73 (by decide +kernel)
    Flags.flag73_0 Flags.flag73_1 Flags.flag73_2 Flags.flag73_3 Flags.flag73_4 Flags.flag73_5 Flags.flag73_6 Flags.flag73_7

theorem valid74 : Valid e74 :=
  certify e74 7 Flags.rows74 (by decide +kernel)
    Flags.flag74_0 Flags.flag74_1 Flags.flag74_2 Flags.flag74_3 Flags.flag74_4 Flags.flag74_5 Flags.flag74_6 Flags.flag74_7

theorem valid75 : Valid e75 :=
  certify e75 7 Flags.rows75 (by decide +kernel)
    Flags.flag75_0 Flags.flag75_1 Flags.flag75_2 Flags.flag75_3 Flags.flag75_4 Flags.flag75_5 Flags.flag75_6 Flags.flag75_7

theorem valid76 : Valid e76 :=
  certify e76 7 Flags.rows76 (by decide +kernel)
    Flags.flag76_0 Flags.flag76_1 Flags.flag76_2 Flags.flag76_3 Flags.flag76_4 Flags.flag76_5 Flags.flag76_6 Flags.flag76_7

theorem valid77 : Valid e77 :=
  certify e77 7 Flags.rows77 (by decide +kernel)
    Flags.flag77_0 Flags.flag77_1 Flags.flag77_2 Flags.flag77_3 Flags.flag77_4 Flags.flag77_5 Flags.flag77_6 Flags.flag77_7

theorem valid78 : Valid e78 :=
  certify e78 7 Flags.rows78 (by decide +kernel)
    Flags.flag78_0 Flags.flag78_1 Flags.flag78_2 Flags.flag78_3 Flags.flag78_4 Flags.flag78_5 Flags.flag78_6 Flags.flag78_7

theorem valid79 : Valid e79 :=
  certify e79 7 Flags.rows79 (by decide +kernel)
    Flags.flag79_0 Flags.flag79_1 Flags.flag79_2 Flags.flag79_3 Flags.flag79_4 Flags.flag79_5 Flags.flag79_6 Flags.flag79_7

theorem valid80 : Valid e80 :=
  certify e80 7 Flags.rows80 (by decide +kernel)
    Flags.flag80_0 Flags.flag80_1 Flags.flag80_2 Flags.flag80_3 Flags.flag80_4 Flags.flag80_5 Flags.flag80_6 Flags.flag80_7

end Hamming.Realize
