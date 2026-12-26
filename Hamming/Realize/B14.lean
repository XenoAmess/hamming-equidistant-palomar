module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid141 : Valid e141 :=
  certify e141 8 Flags.rows141 (by decide +kernel)
    Flags.flag141_0 Flags.flag141_1 Flags.flag141_2 Flags.flag141_3 Flags.flag141_4 Flags.flag141_5 Flags.flag141_6 Flags.flag141_7

theorem valid142 : Valid e142 :=
  certify e142 8 Flags.rows142 (by decide +kernel)
    Flags.flag142_0 Flags.flag142_1 Flags.flag142_2 Flags.flag142_3 Flags.flag142_4 Flags.flag142_5 Flags.flag142_6 Flags.flag142_7

theorem valid143 : Valid e143 :=
  certify e143 8 Flags.rows143 (by decide +kernel)
    Flags.flag143_0 Flags.flag143_1 Flags.flag143_2 Flags.flag143_3 Flags.flag143_4 Flags.flag143_5 Flags.flag143_6 Flags.flag143_7

theorem valid144 : Valid e144 :=
  certify e144 8 Flags.rows144 (by decide +kernel)
    Flags.flag144_0 Flags.flag144_1 Flags.flag144_2 Flags.flag144_3 Flags.flag144_4 Flags.flag144_5 Flags.flag144_6 Flags.flag144_7

theorem valid145 : Valid e145 :=
  certify e145 8 Flags.rows145 (by decide +kernel)
    Flags.flag145_0 Flags.flag145_1 Flags.flag145_2 Flags.flag145_3 Flags.flag145_4 Flags.flag145_5 Flags.flag145_6 Flags.flag145_7

theorem valid146 : Valid e146 :=
  certify e146 8 Flags.rows146 (by decide +kernel)
    Flags.flag146_0 Flags.flag146_1 Flags.flag146_2 Flags.flag146_3 Flags.flag146_4 Flags.flag146_5 Flags.flag146_6 Flags.flag146_7

theorem valid147 : Valid e147 :=
  certify e147 8 Flags.rows147 (by decide +kernel)
    Flags.flag147_0 Flags.flag147_1 Flags.flag147_2 Flags.flag147_3 Flags.flag147_4 Flags.flag147_5 Flags.flag147_6 Flags.flag147_7

theorem valid148 : Valid e148 :=
  certify e148 8 Flags.rows148 (by decide +kernel)
    Flags.flag148_0 Flags.flag148_1 Flags.flag148_2 Flags.flag148_3 Flags.flag148_4 Flags.flag148_5 Flags.flag148_6 Flags.flag148_7

theorem valid149 : Valid e149 :=
  certify e149 9 Flags.rows149 (by decide +kernel)
    Flags.flag149_0 Flags.flag149_1 Flags.flag149_2 Flags.flag149_3 Flags.flag149_4 Flags.flag149_5 Flags.flag149_6 Flags.flag149_7

theorem valid150 : Valid e150 :=
  certify e150 9 Flags.rows150 (by decide +kernel)
    Flags.flag150_0 Flags.flag150_1 Flags.flag150_2 Flags.flag150_3 Flags.flag150_4 Flags.flag150_5 Flags.flag150_6 Flags.flag150_7

end Hamming.Realize
