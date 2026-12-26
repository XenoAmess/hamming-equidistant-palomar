module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid51 : Valid e51 :=
  certify e51 7 Flags.rows51 (by decide +kernel)
    Flags.flag51_0 Flags.flag51_1 Flags.flag51_2 Flags.flag51_3 Flags.flag51_4 Flags.flag51_5 Flags.flag51_6 Flags.flag51_7

theorem valid52 : Valid e52 :=
  certify e52 7 Flags.rows52 (by decide +kernel)
    Flags.flag52_0 Flags.flag52_1 Flags.flag52_2 Flags.flag52_3 Flags.flag52_4 Flags.flag52_5 Flags.flag52_6 Flags.flag52_7

theorem valid53 : Valid e53 :=
  certify e53 7 Flags.rows53 (by decide +kernel)
    Flags.flag53_0 Flags.flag53_1 Flags.flag53_2 Flags.flag53_3 Flags.flag53_4 Flags.flag53_5 Flags.flag53_6 Flags.flag53_7

theorem valid54 : Valid e54 :=
  certify e54 7 Flags.rows54 (by decide +kernel)
    Flags.flag54_0 Flags.flag54_1 Flags.flag54_2 Flags.flag54_3 Flags.flag54_4 Flags.flag54_5 Flags.flag54_6 Flags.flag54_7

theorem valid55 : Valid e55 :=
  certify e55 7 Flags.rows55 (by decide +kernel)
    Flags.flag55_0 Flags.flag55_1 Flags.flag55_2 Flags.flag55_3 Flags.flag55_4 Flags.flag55_5 Flags.flag55_6 Flags.flag55_7

theorem valid56 : Valid e56 :=
  certify e56 7 Flags.rows56 (by decide +kernel)
    Flags.flag56_0 Flags.flag56_1 Flags.flag56_2 Flags.flag56_3 Flags.flag56_4 Flags.flag56_5 Flags.flag56_6 Flags.flag56_7

theorem valid57 : Valid e57 :=
  certify e57 7 Flags.rows57 (by decide +kernel)
    Flags.flag57_0 Flags.flag57_1 Flags.flag57_2 Flags.flag57_3 Flags.flag57_4 Flags.flag57_5 Flags.flag57_6 Flags.flag57_7

theorem valid58 : Valid e58 :=
  certify e58 7 Flags.rows58 (by decide +kernel)
    Flags.flag58_0 Flags.flag58_1 Flags.flag58_2 Flags.flag58_3 Flags.flag58_4 Flags.flag58_5 Flags.flag58_6 Flags.flag58_7

theorem valid59 : Valid e59 :=
  certify e59 7 Flags.rows59 (by decide +kernel)
    Flags.flag59_0 Flags.flag59_1 Flags.flag59_2 Flags.flag59_3 Flags.flag59_4 Flags.flag59_5 Flags.flag59_6 Flags.flag59_7

theorem valid60 : Valid e60 :=
  certify e60 7 Flags.rows60 (by decide +kernel)
    Flags.flag60_0 Flags.flag60_1 Flags.flag60_2 Flags.flag60_3 Flags.flag60_4 Flags.flag60_5 Flags.flag60_6 Flags.flag60_7

end Hamming.Realize
