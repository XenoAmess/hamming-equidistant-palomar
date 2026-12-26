module
public import Hamming.Automorph.Search
public import Hamming.Realize.Data

@[expose] public section
namespace Hamming.Automorph
open Realize

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem order_3 : order e3.rows = e3.group := by decide +kernel
theorem order_9 : order e9.rows = e9.group := by decide +kernel
theorem order_15 : order e15.rows = e15.group := by decide +kernel
theorem order_21 : order e21.rows = e21.group := by decide +kernel
theorem order_27 : order e27.rows = e27.group := by decide +kernel
theorem order_33 : order e33.rows = e33.group := by decide +kernel
theorem order_39 : order e39.rows = e39.group := by decide +kernel
theorem order_45 : order e45.rows = e45.group := by decide +kernel
theorem order_51 : order e51.rows = e51.group := by decide +kernel
theorem order_57 : order e57.rows = e57.group := by decide +kernel
theorem order_63 : order e63.rows = e63.group := by decide +kernel
theorem order_69 : order e69.rows = e69.group := by decide +kernel
theorem order_75 : order e75.rows = e75.group := by decide +kernel
theorem order_81 : order e81.rows = e81.group := by decide +kernel
theorem order_87 : order e87.rows = e87.group := by decide +kernel
theorem order_93 : order e93.rows = e93.group := by decide +kernel
theorem order_99 : order e99.rows = e99.group := by decide +kernel
theorem order_105 : order e105.rows = e105.group := by decide +kernel
theorem order_111 : order e111.rows = e111.group := by decide +kernel
theorem order_117 : order e117.rows = e117.group := by decide +kernel
theorem order_123 : order e123.rows = e123.group := by decide +kernel
theorem order_129 : order e129.rows = e129.group := by decide +kernel
theorem order_135 : order e135.rows = e135.group := by decide +kernel
theorem order_141 : order e141.rows = e141.group := by decide +kernel
theorem order_147 : order e147.rows = e147.group := by decide +kernel
theorem order_153 : order e153.rows = e153.group := by decide +kernel
theorem order_159 : order e159.rows = e159.group := by decide +kernel
theorem order_165 : order e165.rows = e165.group := by decide +kernel
theorem order_171 : order e171.rows = e171.group := by decide +kernel
theorem order_177 : order e177.rows = e177.group := by decide +kernel
theorem order_183 : order e183.rows = e183.group := by decide +kernel
theorem order_189 : order e189.rows = e189.group := by decide +kernel
theorem order_195 : order e195.rows = e195.group := by decide +kernel
theorem order_201 : order e201.rows = e201.group := by decide +kernel
theorem order_207 : order e207.rows = e207.group := by decide +kernel
theorem order_213 : order e213.rows = e213.group := by decide +kernel
theorem order_219 : order e219.rows = e219.group := by decide +kernel

end Hamming.Automorph
