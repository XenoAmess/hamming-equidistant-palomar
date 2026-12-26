module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid171 : Valid e171 :=
  certify e171 9 Flags.rows171 (by decide +kernel)
    Flags.flag171_0 Flags.flag171_1 Flags.flag171_2 Flags.flag171_3 Flags.flag171_4 Flags.flag171_5 Flags.flag171_6 Flags.flag171_7

theorem valid172 : Valid e172 :=
  certify e172 9 Flags.rows172 (by decide +kernel)
    Flags.flag172_0 Flags.flag172_1 Flags.flag172_2 Flags.flag172_3 Flags.flag172_4 Flags.flag172_5 Flags.flag172_6 Flags.flag172_7

theorem valid173 : Valid e173 :=
  certify e173 9 Flags.rows173 (by decide +kernel)
    Flags.flag173_0 Flags.flag173_1 Flags.flag173_2 Flags.flag173_3 Flags.flag173_4 Flags.flag173_5 Flags.flag173_6 Flags.flag173_7

theorem valid174 : Valid e174 :=
  certify e174 9 Flags.rows174 (by decide +kernel)
    Flags.flag174_0 Flags.flag174_1 Flags.flag174_2 Flags.flag174_3 Flags.flag174_4 Flags.flag174_5 Flags.flag174_6 Flags.flag174_7

theorem valid175 : Valid e175 :=
  certify e175 9 Flags.rows175 (by decide +kernel)
    Flags.flag175_0 Flags.flag175_1 Flags.flag175_2 Flags.flag175_3 Flags.flag175_4 Flags.flag175_5 Flags.flag175_6 Flags.flag175_7

theorem valid176 : Valid e176 :=
  certify e176 9 Flags.rows176 (by decide +kernel)
    Flags.flag176_0 Flags.flag176_1 Flags.flag176_2 Flags.flag176_3 Flags.flag176_4 Flags.flag176_5 Flags.flag176_6 Flags.flag176_7

theorem valid177 : Valid e177 :=
  certify e177 9 Flags.rows177 (by decide +kernel)
    Flags.flag177_0 Flags.flag177_1 Flags.flag177_2 Flags.flag177_3 Flags.flag177_4 Flags.flag177_5 Flags.flag177_6 Flags.flag177_7

theorem valid178 : Valid e178 :=
  certify e178 9 Flags.rows178 (by decide +kernel)
    Flags.flag178_0 Flags.flag178_1 Flags.flag178_2 Flags.flag178_3 Flags.flag178_4 Flags.flag178_5 Flags.flag178_6 Flags.flag178_7

theorem valid179 : Valid e179 :=
  certify e179 9 Flags.rows179 (by decide +kernel)
    Flags.flag179_0 Flags.flag179_1 Flags.flag179_2 Flags.flag179_3 Flags.flag179_4 Flags.flag179_5 Flags.flag179_6 Flags.flag179_7

theorem valid180 : Valid e180 :=
  certify e180 9 Flags.rows180 (by decide +kernel)
    Flags.flag180_0 Flags.flag180_1 Flags.flag180_2 Flags.flag180_3 Flags.flag180_4 Flags.flag180_5 Flags.flag180_6 Flags.flag180_7

end Hamming.Realize
