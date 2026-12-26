module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid11 : Valid e11 :=
  certify e11 7 Flags.rows11 (by decide +kernel)
    Flags.flag11_0 Flags.flag11_1 Flags.flag11_2 Flags.flag11_3 Flags.flag11_4 Flags.flag11_5 Flags.flag11_6 Flags.flag11_7

theorem valid12 : Valid e12 :=
  certify e12 7 Flags.rows12 (by decide +kernel)
    Flags.flag12_0 Flags.flag12_1 Flags.flag12_2 Flags.flag12_3 Flags.flag12_4 Flags.flag12_5 Flags.flag12_6 Flags.flag12_7

theorem valid13 : Valid e13 :=
  certify e13 7 Flags.rows13 (by decide +kernel)
    Flags.flag13_0 Flags.flag13_1 Flags.flag13_2 Flags.flag13_3 Flags.flag13_4 Flags.flag13_5 Flags.flag13_6 Flags.flag13_7

theorem valid14 : Valid e14 :=
  certify e14 7 Flags.rows14 (by decide +kernel)
    Flags.flag14_0 Flags.flag14_1 Flags.flag14_2 Flags.flag14_3 Flags.flag14_4 Flags.flag14_5 Flags.flag14_6 Flags.flag14_7

theorem valid15 : Valid e15 :=
  certify e15 7 Flags.rows15 (by decide +kernel)
    Flags.flag15_0 Flags.flag15_1 Flags.flag15_2 Flags.flag15_3 Flags.flag15_4 Flags.flag15_5 Flags.flag15_6 Flags.flag15_7

theorem valid16 : Valid e16 :=
  certify e16 7 Flags.rows16 (by decide +kernel)
    Flags.flag16_0 Flags.flag16_1 Flags.flag16_2 Flags.flag16_3 Flags.flag16_4 Flags.flag16_5 Flags.flag16_6 Flags.flag16_7

theorem valid17 : Valid e17 :=
  certify e17 7 Flags.rows17 (by decide +kernel)
    Flags.flag17_0 Flags.flag17_1 Flags.flag17_2 Flags.flag17_3 Flags.flag17_4 Flags.flag17_5 Flags.flag17_6 Flags.flag17_7

theorem valid18 : Valid e18 :=
  certify e18 7 Flags.rows18 (by decide +kernel)
    Flags.flag18_0 Flags.flag18_1 Flags.flag18_2 Flags.flag18_3 Flags.flag18_4 Flags.flag18_5 Flags.flag18_6 Flags.flag18_7

theorem valid19 : Valid e19 :=
  certify e19 7 Flags.rows19 (by decide +kernel)
    Flags.flag19_0 Flags.flag19_1 Flags.flag19_2 Flags.flag19_3 Flags.flag19_4 Flags.flag19_5 Flags.flag19_6 Flags.flag19_7

theorem valid20 : Valid e20 :=
  certify e20 7 Flags.rows20 (by decide +kernel)
    Flags.flag20_0 Flags.flag20_1 Flags.flag20_2 Flags.flag20_3 Flags.flag20_4 Flags.flag20_5 Flags.flag20_6 Flags.flag20_7

end Hamming.Realize
