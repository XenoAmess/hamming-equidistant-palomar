module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid151 : Valid e151 :=
  certify e151 9 Flags.rows151 (by decide +kernel)
    Flags.flag151_0 Flags.flag151_1 Flags.flag151_2 Flags.flag151_3 Flags.flag151_4 Flags.flag151_5 Flags.flag151_6 Flags.flag151_7

theorem valid152 : Valid e152 :=
  certify e152 9 Flags.rows152 (by decide +kernel)
    Flags.flag152_0 Flags.flag152_1 Flags.flag152_2 Flags.flag152_3 Flags.flag152_4 Flags.flag152_5 Flags.flag152_6 Flags.flag152_7

theorem valid153 : Valid e153 :=
  certify e153 9 Flags.rows153 (by decide +kernel)
    Flags.flag153_0 Flags.flag153_1 Flags.flag153_2 Flags.flag153_3 Flags.flag153_4 Flags.flag153_5 Flags.flag153_6 Flags.flag153_7

theorem valid154 : Valid e154 :=
  certify e154 9 Flags.rows154 (by decide +kernel)
    Flags.flag154_0 Flags.flag154_1 Flags.flag154_2 Flags.flag154_3 Flags.flag154_4 Flags.flag154_5 Flags.flag154_6 Flags.flag154_7

theorem valid155 : Valid e155 :=
  certify e155 9 Flags.rows155 (by decide +kernel)
    Flags.flag155_0 Flags.flag155_1 Flags.flag155_2 Flags.flag155_3 Flags.flag155_4 Flags.flag155_5 Flags.flag155_6 Flags.flag155_7

theorem valid156 : Valid e156 :=
  certify e156 9 Flags.rows156 (by decide +kernel)
    Flags.flag156_0 Flags.flag156_1 Flags.flag156_2 Flags.flag156_3 Flags.flag156_4 Flags.flag156_5 Flags.flag156_6 Flags.flag156_7

theorem valid157 : Valid e157 :=
  certify e157 9 Flags.rows157 (by decide +kernel)
    Flags.flag157_0 Flags.flag157_1 Flags.flag157_2 Flags.flag157_3 Flags.flag157_4 Flags.flag157_5 Flags.flag157_6 Flags.flag157_7

theorem valid158 : Valid e158 :=
  certify e158 9 Flags.rows158 (by decide +kernel)
    Flags.flag158_0 Flags.flag158_1 Flags.flag158_2 Flags.flag158_3 Flags.flag158_4 Flags.flag158_5 Flags.flag158_6 Flags.flag158_7

theorem valid159 : Valid e159 :=
  certify e159 9 Flags.rows159 (by decide +kernel)
    Flags.flag159_0 Flags.flag159_1 Flags.flag159_2 Flags.flag159_3 Flags.flag159_4 Flags.flag159_5 Flags.flag159_6 Flags.flag159_7

theorem valid160 : Valid e160 :=
  certify e160 9 Flags.rows160 (by decide +kernel)
    Flags.flag160_0 Flags.flag160_1 Flags.flag160_2 Flags.flag160_3 Flags.flag160_4 Flags.flag160_5 Flags.flag160_6 Flags.flag160_7

end Hamming.Realize
