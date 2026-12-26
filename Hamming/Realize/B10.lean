module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid101 : Valid e101 :=
  certify e101 7 Flags.rows101 (by decide +kernel)
    Flags.flag101_0 Flags.flag101_1 Flags.flag101_2 Flags.flag101_3 Flags.flag101_4 Flags.flag101_5 Flags.flag101_6 Flags.flag101_7

theorem valid102 : Valid e102 :=
  certify e102 7 Flags.rows102 (by decide +kernel)
    Flags.flag102_0 Flags.flag102_1 Flags.flag102_2 Flags.flag102_3 Flags.flag102_4 Flags.flag102_5 Flags.flag102_6 Flags.flag102_7

theorem valid103 : Valid e103 :=
  certify e103 7 Flags.rows103 (by decide +kernel)
    Flags.flag103_0 Flags.flag103_1 Flags.flag103_2 Flags.flag103_3 Flags.flag103_4 Flags.flag103_5 Flags.flag103_6 Flags.flag103_7

theorem valid104 : Valid e104 :=
  certify e104 7 Flags.rows104 (by decide +kernel)
    Flags.flag104_0 Flags.flag104_1 Flags.flag104_2 Flags.flag104_3 Flags.flag104_4 Flags.flag104_5 Flags.flag104_6 Flags.flag104_7

theorem valid105 : Valid e105 :=
  certify e105 7 Flags.rows105 (by decide +kernel)
    Flags.flag105_0 Flags.flag105_1 Flags.flag105_2 Flags.flag105_3 Flags.flag105_4 Flags.flag105_5 Flags.flag105_6 Flags.flag105_7

theorem valid106 : Valid e106 :=
  certify e106 7 Flags.rows106 (by decide +kernel)
    Flags.flag106_0 Flags.flag106_1 Flags.flag106_2 Flags.flag106_3 Flags.flag106_4 Flags.flag106_5 Flags.flag106_6 Flags.flag106_7

theorem valid107 : Valid e107 :=
  certify e107 7 Flags.rows107 (by decide +kernel)
    Flags.flag107_0 Flags.flag107_1 Flags.flag107_2 Flags.flag107_3 Flags.flag107_4 Flags.flag107_5 Flags.flag107_6 Flags.flag107_7

theorem valid108 : Valid e108 :=
  certify e108 7 Flags.rows108 (by decide +kernel)
    Flags.flag108_0 Flags.flag108_1 Flags.flag108_2 Flags.flag108_3 Flags.flag108_4 Flags.flag108_5 Flags.flag108_6 Flags.flag108_7

theorem valid109 : Valid e109 :=
  certify e109 7 Flags.rows109 (by decide +kernel)
    Flags.flag109_0 Flags.flag109_1 Flags.flag109_2 Flags.flag109_3 Flags.flag109_4 Flags.flag109_5 Flags.flag109_6 Flags.flag109_7

theorem valid110 : Valid e110 :=
  certify e110 7 Flags.rows110 (by decide +kernel)
    Flags.flag110_0 Flags.flag110_1 Flags.flag110_2 Flags.flag110_3 Flags.flag110_4 Flags.flag110_5 Flags.flag110_6 Flags.flag110_7

end Hamming.Realize
