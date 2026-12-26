module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid201 : Valid e201 :=
  certify e201 9 Flags.rows201 (by decide +kernel)
    Flags.flag201_0 Flags.flag201_1 Flags.flag201_2 Flags.flag201_3 Flags.flag201_4 Flags.flag201_5 Flags.flag201_6 Flags.flag201_7

theorem valid202 : Valid e202 :=
  certify e202 9 Flags.rows202 (by decide +kernel)
    Flags.flag202_0 Flags.flag202_1 Flags.flag202_2 Flags.flag202_3 Flags.flag202_4 Flags.flag202_5 Flags.flag202_6 Flags.flag202_7

theorem valid203 : Valid e203 :=
  certify e203 9 Flags.rows203 (by decide +kernel)
    Flags.flag203_0 Flags.flag203_1 Flags.flag203_2 Flags.flag203_3 Flags.flag203_4 Flags.flag203_5 Flags.flag203_6 Flags.flag203_7

theorem valid204 : Valid e204 :=
  certify e204 9 Flags.rows204 (by decide +kernel)
    Flags.flag204_0 Flags.flag204_1 Flags.flag204_2 Flags.flag204_3 Flags.flag204_4 Flags.flag204_5 Flags.flag204_6 Flags.flag204_7

theorem valid205 : Valid e205 :=
  certify e205 9 Flags.rows205 (by decide +kernel)
    Flags.flag205_0 Flags.flag205_1 Flags.flag205_2 Flags.flag205_3 Flags.flag205_4 Flags.flag205_5 Flags.flag205_6 Flags.flag205_7

theorem valid206 : Valid e206 :=
  certify e206 9 Flags.rows206 (by decide +kernel)
    Flags.flag206_0 Flags.flag206_1 Flags.flag206_2 Flags.flag206_3 Flags.flag206_4 Flags.flag206_5 Flags.flag206_6 Flags.flag206_7

theorem valid207 : Valid e207 :=
  certify e207 9 Flags.rows207 (by decide +kernel)
    Flags.flag207_0 Flags.flag207_1 Flags.flag207_2 Flags.flag207_3 Flags.flag207_4 Flags.flag207_5 Flags.flag207_6 Flags.flag207_7

theorem valid208 : Valid e208 :=
  certify e208 9 Flags.rows208 (by decide +kernel)
    Flags.flag208_0 Flags.flag208_1 Flags.flag208_2 Flags.flag208_3 Flags.flag208_4 Flags.flag208_5 Flags.flag208_6 Flags.flag208_7

theorem valid209 : Valid e209 :=
  certify e209 9 Flags.rows209 (by decide +kernel)
    Flags.flag209_0 Flags.flag209_1 Flags.flag209_2 Flags.flag209_3 Flags.flag209_4 Flags.flag209_5 Flags.flag209_6 Flags.flag209_7

theorem valid210 : Valid e210 :=
  certify e210 9 Flags.rows210 (by decide +kernel)
    Flags.flag210_0 Flags.flag210_1 Flags.flag210_2 Flags.flag210_3 Flags.flag210_4 Flags.flag210_5 Flags.flag210_6 Flags.flag210_7

end Hamming.Realize
