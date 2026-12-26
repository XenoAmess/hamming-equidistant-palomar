module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid161 : Valid e161 :=
  certify e161 9 Flags.rows161 (by decide +kernel)
    Flags.flag161_0 Flags.flag161_1 Flags.flag161_2 Flags.flag161_3 Flags.flag161_4 Flags.flag161_5 Flags.flag161_6 Flags.flag161_7

theorem valid162 : Valid e162 :=
  certify e162 9 Flags.rows162 (by decide +kernel)
    Flags.flag162_0 Flags.flag162_1 Flags.flag162_2 Flags.flag162_3 Flags.flag162_4 Flags.flag162_5 Flags.flag162_6 Flags.flag162_7

theorem valid163 : Valid e163 :=
  certify e163 9 Flags.rows163 (by decide +kernel)
    Flags.flag163_0 Flags.flag163_1 Flags.flag163_2 Flags.flag163_3 Flags.flag163_4 Flags.flag163_5 Flags.flag163_6 Flags.flag163_7

theorem valid164 : Valid e164 :=
  certify e164 9 Flags.rows164 (by decide +kernel)
    Flags.flag164_0 Flags.flag164_1 Flags.flag164_2 Flags.flag164_3 Flags.flag164_4 Flags.flag164_5 Flags.flag164_6 Flags.flag164_7

theorem valid165 : Valid e165 :=
  certify e165 9 Flags.rows165 (by decide +kernel)
    Flags.flag165_0 Flags.flag165_1 Flags.flag165_2 Flags.flag165_3 Flags.flag165_4 Flags.flag165_5 Flags.flag165_6 Flags.flag165_7

theorem valid166 : Valid e166 :=
  certify e166 9 Flags.rows166 (by decide +kernel)
    Flags.flag166_0 Flags.flag166_1 Flags.flag166_2 Flags.flag166_3 Flags.flag166_4 Flags.flag166_5 Flags.flag166_6 Flags.flag166_7

theorem valid167 : Valid e167 :=
  certify e167 9 Flags.rows167 (by decide +kernel)
    Flags.flag167_0 Flags.flag167_1 Flags.flag167_2 Flags.flag167_3 Flags.flag167_4 Flags.flag167_5 Flags.flag167_6 Flags.flag167_7

theorem valid168 : Valid e168 :=
  certify e168 9 Flags.rows168 (by decide +kernel)
    Flags.flag168_0 Flags.flag168_1 Flags.flag168_2 Flags.flag168_3 Flags.flag168_4 Flags.flag168_5 Flags.flag168_6 Flags.flag168_7

theorem valid169 : Valid e169 :=
  certify e169 9 Flags.rows169 (by decide +kernel)
    Flags.flag169_0 Flags.flag169_1 Flags.flag169_2 Flags.flag169_3 Flags.flag169_4 Flags.flag169_5 Flags.flag169_6 Flags.flag169_7

theorem valid170 : Valid e170 :=
  certify e170 9 Flags.rows170 (by decide +kernel)
    Flags.flag170_0 Flags.flag170_1 Flags.flag170_2 Flags.flag170_3 Flags.flag170_4 Flags.flag170_5 Flags.flag170_6 Flags.flag170_7

end Hamming.Realize
