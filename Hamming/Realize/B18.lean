module
public import Hamming.Realize.Check

@[expose] public section
namespace Hamming.Realize

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem valid181 : Valid e181 :=
  certify e181 9 Flags.rows181 (by decide +kernel)
    Flags.flag181_0 Flags.flag181_1 Flags.flag181_2 Flags.flag181_3 Flags.flag181_4 Flags.flag181_5 Flags.flag181_6 Flags.flag181_7

theorem valid182 : Valid e182 :=
  certify e182 9 Flags.rows182 (by decide +kernel)
    Flags.flag182_0 Flags.flag182_1 Flags.flag182_2 Flags.flag182_3 Flags.flag182_4 Flags.flag182_5 Flags.flag182_6 Flags.flag182_7

theorem valid183 : Valid e183 :=
  certify e183 9 Flags.rows183 (by decide +kernel)
    Flags.flag183_0 Flags.flag183_1 Flags.flag183_2 Flags.flag183_3 Flags.flag183_4 Flags.flag183_5 Flags.flag183_6 Flags.flag183_7

theorem valid184 : Valid e184 :=
  certify e184 9 Flags.rows184 (by decide +kernel)
    Flags.flag184_0 Flags.flag184_1 Flags.flag184_2 Flags.flag184_3 Flags.flag184_4 Flags.flag184_5 Flags.flag184_6 Flags.flag184_7

theorem valid185 : Valid e185 :=
  certify e185 9 Flags.rows185 (by decide +kernel)
    Flags.flag185_0 Flags.flag185_1 Flags.flag185_2 Flags.flag185_3 Flags.flag185_4 Flags.flag185_5 Flags.flag185_6 Flags.flag185_7

theorem valid186 : Valid e186 :=
  certify e186 9 Flags.rows186 (by decide +kernel)
    Flags.flag186_0 Flags.flag186_1 Flags.flag186_2 Flags.flag186_3 Flags.flag186_4 Flags.flag186_5 Flags.flag186_6 Flags.flag186_7

theorem valid187 : Valid e187 :=
  certify e187 9 Flags.rows187 (by decide +kernel)
    Flags.flag187_0 Flags.flag187_1 Flags.flag187_2 Flags.flag187_3 Flags.flag187_4 Flags.flag187_5 Flags.flag187_6 Flags.flag187_7

theorem valid188 : Valid e188 :=
  certify e188 9 Flags.rows188 (by decide +kernel)
    Flags.flag188_0 Flags.flag188_1 Flags.flag188_2 Flags.flag188_3 Flags.flag188_4 Flags.flag188_5 Flags.flag188_6 Flags.flag188_7

theorem valid189 : Valid e189 :=
  certify e189 9 Flags.rows189 (by decide +kernel)
    Flags.flag189_0 Flags.flag189_1 Flags.flag189_2 Flags.flag189_3 Flags.flag189_4 Flags.flag189_5 Flags.flag189_6 Flags.flag189_7

theorem valid190 : Valid e190 :=
  certify e190 9 Flags.rows190 (by decide +kernel)
    Flags.flag190_0 Flags.flag190_1 Flags.flag190_2 Flags.flag190_3 Flags.flag190_4 Flags.flag190_5 Flags.flag190_6 Flags.flag190_7

end Hamming.Realize
