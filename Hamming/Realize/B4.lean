module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid41 : Valid e41 :=
  certify e41 7 Flags.rows41 (by decide +kernel)
    Flags.flag41_0 Flags.flag41_1 Flags.flag41_2 Flags.flag41_3 Flags.flag41_4 Flags.flag41_5 Flags.flag41_6 Flags.flag41_7

theorem valid42 : Valid e42 :=
  certify e42 7 Flags.rows42 (by decide +kernel)
    Flags.flag42_0 Flags.flag42_1 Flags.flag42_2 Flags.flag42_3 Flags.flag42_4 Flags.flag42_5 Flags.flag42_6 Flags.flag42_7

theorem valid43 : Valid e43 :=
  certify e43 7 Flags.rows43 (by decide +kernel)
    Flags.flag43_0 Flags.flag43_1 Flags.flag43_2 Flags.flag43_3 Flags.flag43_4 Flags.flag43_5 Flags.flag43_6 Flags.flag43_7

theorem valid44 : Valid e44 :=
  certify e44 7 Flags.rows44 (by decide +kernel)
    Flags.flag44_0 Flags.flag44_1 Flags.flag44_2 Flags.flag44_3 Flags.flag44_4 Flags.flag44_5 Flags.flag44_6 Flags.flag44_7

theorem valid45 : Valid e45 :=
  certify e45 7 Flags.rows45 (by decide +kernel)
    Flags.flag45_0 Flags.flag45_1 Flags.flag45_2 Flags.flag45_3 Flags.flag45_4 Flags.flag45_5 Flags.flag45_6 Flags.flag45_7

theorem valid46 : Valid e46 :=
  certify e46 7 Flags.rows46 (by decide +kernel)
    Flags.flag46_0 Flags.flag46_1 Flags.flag46_2 Flags.flag46_3 Flags.flag46_4 Flags.flag46_5 Flags.flag46_6 Flags.flag46_7

theorem valid47 : Valid e47 :=
  certify e47 7 Flags.rows47 (by decide +kernel)
    Flags.flag47_0 Flags.flag47_1 Flags.flag47_2 Flags.flag47_3 Flags.flag47_4 Flags.flag47_5 Flags.flag47_6 Flags.flag47_7

theorem valid48 : Valid e48 :=
  certify e48 7 Flags.rows48 (by decide +kernel)
    Flags.flag48_0 Flags.flag48_1 Flags.flag48_2 Flags.flag48_3 Flags.flag48_4 Flags.flag48_5 Flags.flag48_6 Flags.flag48_7

theorem valid49 : Valid e49 :=
  certify e49 7 Flags.rows49 (by decide +kernel)
    Flags.flag49_0 Flags.flag49_1 Flags.flag49_2 Flags.flag49_3 Flags.flag49_4 Flags.flag49_5 Flags.flag49_6 Flags.flag49_7

theorem valid50 : Valid e50 :=
  certify e50 7 Flags.rows50 (by decide +kernel)
    Flags.flag50_0 Flags.flag50_1 Flags.flag50_2 Flags.flag50_3 Flags.flag50_4 Flags.flag50_5 Flags.flag50_6 Flags.flag50_7

end Hamming.Realize
