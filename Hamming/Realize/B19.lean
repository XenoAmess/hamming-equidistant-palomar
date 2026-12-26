module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid191 : Valid e191 :=
  certify e191 9 Flags.rows191 (by decide +kernel)
    Flags.flag191_0 Flags.flag191_1 Flags.flag191_2 Flags.flag191_3 Flags.flag191_4 Flags.flag191_5 Flags.flag191_6 Flags.flag191_7

theorem valid192 : Valid e192 :=
  certify e192 9 Flags.rows192 (by decide +kernel)
    Flags.flag192_0 Flags.flag192_1 Flags.flag192_2 Flags.flag192_3 Flags.flag192_4 Flags.flag192_5 Flags.flag192_6 Flags.flag192_7

theorem valid193 : Valid e193 :=
  certify e193 9 Flags.rows193 (by decide +kernel)
    Flags.flag193_0 Flags.flag193_1 Flags.flag193_2 Flags.flag193_3 Flags.flag193_4 Flags.flag193_5 Flags.flag193_6 Flags.flag193_7

theorem valid194 : Valid e194 :=
  certify e194 9 Flags.rows194 (by decide +kernel)
    Flags.flag194_0 Flags.flag194_1 Flags.flag194_2 Flags.flag194_3 Flags.flag194_4 Flags.flag194_5 Flags.flag194_6 Flags.flag194_7

theorem valid195 : Valid e195 :=
  certify e195 9 Flags.rows195 (by decide +kernel)
    Flags.flag195_0 Flags.flag195_1 Flags.flag195_2 Flags.flag195_3 Flags.flag195_4 Flags.flag195_5 Flags.flag195_6 Flags.flag195_7

theorem valid196 : Valid e196 :=
  certify e196 9 Flags.rows196 (by decide +kernel)
    Flags.flag196_0 Flags.flag196_1 Flags.flag196_2 Flags.flag196_3 Flags.flag196_4 Flags.flag196_5 Flags.flag196_6 Flags.flag196_7

theorem valid197 : Valid e197 :=
  certify e197 9 Flags.rows197 (by decide +kernel)
    Flags.flag197_0 Flags.flag197_1 Flags.flag197_2 Flags.flag197_3 Flags.flag197_4 Flags.flag197_5 Flags.flag197_6 Flags.flag197_7

theorem valid198 : Valid e198 :=
  certify e198 9 Flags.rows198 (by decide +kernel)
    Flags.flag198_0 Flags.flag198_1 Flags.flag198_2 Flags.flag198_3 Flags.flag198_4 Flags.flag198_5 Flags.flag198_6 Flags.flag198_7

theorem valid199 : Valid e199 :=
  certify e199 9 Flags.rows199 (by decide +kernel)
    Flags.flag199_0 Flags.flag199_1 Flags.flag199_2 Flags.flag199_3 Flags.flag199_4 Flags.flag199_5 Flags.flag199_6 Flags.flag199_7

theorem valid200 : Valid e200 :=
  certify e200 9 Flags.rows200 (by decide +kernel)
    Flags.flag200_0 Flags.flag200_1 Flags.flag200_2 Flags.flag200_3 Flags.flag200_4 Flags.flag200_5 Flags.flag200_6 Flags.flag200_7

end Hamming.Realize
