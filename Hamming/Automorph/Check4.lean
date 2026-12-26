module
public import Hamming.Automorph.Search
public import Hamming.Realize.Data

@[expose] public section
namespace Hamming.Automorph
open Realize

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem order_5 : order e5.rows = e5.group := by decide +kernel
theorem order_11 : order e11.rows = e11.group := by decide +kernel
theorem order_17 : order e17.rows = e17.group := by decide +kernel
theorem order_23 : order e23.rows = e23.group := by decide +kernel
theorem order_29 : order e29.rows = e29.group := by decide +kernel
theorem order_35 : order e35.rows = e35.group := by decide +kernel
theorem order_41 : order e41.rows = e41.group := by decide +kernel
theorem order_47 : order e47.rows = e47.group := by decide +kernel
theorem order_53 : order e53.rows = e53.group := by decide +kernel
theorem order_59 : order e59.rows = e59.group := by decide +kernel
theorem order_65 : order e65.rows = e65.group := by decide +kernel
theorem order_71 : order e71.rows = e71.group := by decide +kernel
theorem order_77 : order e77.rows = e77.group := by decide +kernel
theorem order_83 : order e83.rows = e83.group := by decide +kernel
theorem order_89 : order e89.rows = e89.group := by decide +kernel
theorem order_95 : order e95.rows = e95.group := by decide +kernel
theorem order_101 : order e101.rows = e101.group := by decide +kernel
theorem order_107 : order e107.rows = e107.group := by decide +kernel
theorem order_113 : order e113.rows = e113.group := by decide +kernel
theorem order_119 : order e119.rows = e119.group := by decide +kernel
theorem order_125 : order e125.rows = e125.group := by decide +kernel
theorem order_131 : order e131.rows = e131.group := by decide +kernel
theorem order_137 : order e137.rows = e137.group := by decide +kernel
theorem order_143 : order e143.rows = e143.group := by decide +kernel
theorem order_149 : order e149.rows = e149.group := by decide +kernel
theorem order_155 : order e155.rows = e155.group := by decide +kernel
theorem order_161 : order e161.rows = e161.group := by decide +kernel
theorem order_167 : order e167.rows = e167.group := by decide +kernel
theorem order_173 : order e173.rows = e173.group := by decide +kernel
theorem order_179 : order e179.rows = e179.group := by decide +kernel
theorem order_185 : order e185.rows = e185.group := by decide +kernel
theorem order_191 : order e191.rows = e191.group := by decide +kernel
theorem order_197 : order e197.rows = e197.group := by decide +kernel
theorem order_203 : order e203.rows = e203.group := by decide +kernel
theorem order_209 : order e209.rows = e209.group := by decide +kernel
theorem order_215 : order e215.rows = e215.group := by decide +kernel

end Hamming.Automorph
