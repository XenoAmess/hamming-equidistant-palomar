module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid111 : Valid e111 :=
  certify e111 7 Flags.rows111 (by decide +kernel)
    Flags.flag111_0 Flags.flag111_1 Flags.flag111_2 Flags.flag111_3 Flags.flag111_4 Flags.flag111_5 Flags.flag111_6 Flags.flag111_7

theorem valid112 : Valid e112 :=
  certify e112 7 Flags.rows112 (by decide +kernel)
    Flags.flag112_0 Flags.flag112_1 Flags.flag112_2 Flags.flag112_3 Flags.flag112_4 Flags.flag112_5 Flags.flag112_6 Flags.flag112_7

theorem valid113 : Valid e113 :=
  certify e113 7 Flags.rows113 (by decide +kernel)
    Flags.flag113_0 Flags.flag113_1 Flags.flag113_2 Flags.flag113_3 Flags.flag113_4 Flags.flag113_5 Flags.flag113_6 Flags.flag113_7

theorem valid114 : Valid e114 :=
  certify e114 7 Flags.rows114 (by decide +kernel)
    Flags.flag114_0 Flags.flag114_1 Flags.flag114_2 Flags.flag114_3 Flags.flag114_4 Flags.flag114_5 Flags.flag114_6 Flags.flag114_7

theorem valid115 : Valid e115 :=
  certify e115 7 Flags.rows115 (by decide +kernel)
    Flags.flag115_0 Flags.flag115_1 Flags.flag115_2 Flags.flag115_3 Flags.flag115_4 Flags.flag115_5 Flags.flag115_6 Flags.flag115_7

theorem valid116 : Valid e116 :=
  certify e116 7 Flags.rows116 (by decide +kernel)
    Flags.flag116_0 Flags.flag116_1 Flags.flag116_2 Flags.flag116_3 Flags.flag116_4 Flags.flag116_5 Flags.flag116_6 Flags.flag116_7

theorem valid117 : Valid e117 :=
  certify e117 7 Flags.rows117 (by decide +kernel)
    Flags.flag117_0 Flags.flag117_1 Flags.flag117_2 Flags.flag117_3 Flags.flag117_4 Flags.flag117_5 Flags.flag117_6 Flags.flag117_7

theorem valid118 : Valid e118 :=
  certify e118 7 Flags.rows118 (by decide +kernel)
    Flags.flag118_0 Flags.flag118_1 Flags.flag118_2 Flags.flag118_3 Flags.flag118_4 Flags.flag118_5 Flags.flag118_6 Flags.flag118_7

theorem valid119 : Valid e119 :=
  certify e119 7 Flags.rows119 (by decide +kernel)
    Flags.flag119_0 Flags.flag119_1 Flags.flag119_2 Flags.flag119_3 Flags.flag119_4 Flags.flag119_5 Flags.flag119_6 Flags.flag119_7

theorem valid120 : Valid e120 :=
  certify e120 7 Flags.rows120 (by decide +kernel)
    Flags.flag120_0 Flags.flag120_1 Flags.flag120_2 Flags.flag120_3 Flags.flag120_4 Flags.flag120_5 Flags.flag120_6 Flags.flag120_7

end Hamming.Realize
