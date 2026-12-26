module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid91 : Valid e91 :=
  certify e91 7 Flags.rows91 (by decide +kernel)
    Flags.flag91_0 Flags.flag91_1 Flags.flag91_2 Flags.flag91_3 Flags.flag91_4 Flags.flag91_5 Flags.flag91_6 Flags.flag91_7

theorem valid92 : Valid e92 :=
  certify e92 7 Flags.rows92 (by decide +kernel)
    Flags.flag92_0 Flags.flag92_1 Flags.flag92_2 Flags.flag92_3 Flags.flag92_4 Flags.flag92_5 Flags.flag92_6 Flags.flag92_7

theorem valid93 : Valid e93 :=
  certify e93 7 Flags.rows93 (by decide +kernel)
    Flags.flag93_0 Flags.flag93_1 Flags.flag93_2 Flags.flag93_3 Flags.flag93_4 Flags.flag93_5 Flags.flag93_6 Flags.flag93_7

theorem valid94 : Valid e94 :=
  certify e94 7 Flags.rows94 (by decide +kernel)
    Flags.flag94_0 Flags.flag94_1 Flags.flag94_2 Flags.flag94_3 Flags.flag94_4 Flags.flag94_5 Flags.flag94_6 Flags.flag94_7

theorem valid95 : Valid e95 :=
  certify e95 7 Flags.rows95 (by decide +kernel)
    Flags.flag95_0 Flags.flag95_1 Flags.flag95_2 Flags.flag95_3 Flags.flag95_4 Flags.flag95_5 Flags.flag95_6 Flags.flag95_7

theorem valid96 : Valid e96 :=
  certify e96 7 Flags.rows96 (by decide +kernel)
    Flags.flag96_0 Flags.flag96_1 Flags.flag96_2 Flags.flag96_3 Flags.flag96_4 Flags.flag96_5 Flags.flag96_6 Flags.flag96_7

theorem valid97 : Valid e97 :=
  certify e97 7 Flags.rows97 (by decide +kernel)
    Flags.flag97_0 Flags.flag97_1 Flags.flag97_2 Flags.flag97_3 Flags.flag97_4 Flags.flag97_5 Flags.flag97_6 Flags.flag97_7

theorem valid98 : Valid e98 :=
  certify e98 7 Flags.rows98 (by decide +kernel)
    Flags.flag98_0 Flags.flag98_1 Flags.flag98_2 Flags.flag98_3 Flags.flag98_4 Flags.flag98_5 Flags.flag98_6 Flags.flag98_7

theorem valid99 : Valid e99 :=
  certify e99 7 Flags.rows99 (by decide +kernel)
    Flags.flag99_0 Flags.flag99_1 Flags.flag99_2 Flags.flag99_3 Flags.flag99_4 Flags.flag99_5 Flags.flag99_6 Flags.flag99_7

theorem valid100 : Valid e100 :=
  certify e100 7 Flags.rows100 (by decide +kernel)
    Flags.flag100_0 Flags.flag100_1 Flags.flag100_2 Flags.flag100_3 Flags.flag100_4 Flags.flag100_5 Flags.flag100_6 Flags.flag100_7

end Hamming.Realize
