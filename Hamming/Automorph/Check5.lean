module
public import Hamming.Automorph.Search
public import Hamming.Realize.Data

@[expose] public section
namespace Hamming.Automorph
open Realize

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem order_6 : order e6.rows = e6.group := by decide +kernel
theorem order_12 : order e12.rows = e12.group := by decide +kernel
theorem order_18 : order e18.rows = e18.group := by decide +kernel
theorem order_24 : order e24.rows = e24.group := by decide +kernel
theorem order_30 : order e30.rows = e30.group := by decide +kernel
theorem order_36 : order e36.rows = e36.group := by decide +kernel
theorem order_42 : order e42.rows = e42.group := by decide +kernel
theorem order_48 : order e48.rows = e48.group := by decide +kernel
theorem order_54 : order e54.rows = e54.group := by decide +kernel
theorem order_60 : order e60.rows = e60.group := by decide +kernel
theorem order_66 : order e66.rows = e66.group := by decide +kernel
theorem order_72 : order e72.rows = e72.group := by decide +kernel
theorem order_78 : order e78.rows = e78.group := by decide +kernel
theorem order_84 : order e84.rows = e84.group := by decide +kernel
theorem order_90 : order e90.rows = e90.group := by decide +kernel
theorem order_96 : order e96.rows = e96.group := by decide +kernel
theorem order_102 : order e102.rows = e102.group := by decide +kernel
theorem order_108 : order e108.rows = e108.group := by decide +kernel
theorem order_114 : order e114.rows = e114.group := by decide +kernel
theorem order_120 : order e120.rows = e120.group := by decide +kernel
theorem order_126 : order e126.rows = e126.group := by decide +kernel
theorem order_132 : order e132.rows = e132.group := by decide +kernel
theorem order_138 : order e138.rows = e138.group := by decide +kernel
theorem order_144 : order e144.rows = e144.group := by decide +kernel
theorem order_150 : order e150.rows = e150.group := by decide +kernel
theorem order_156 : order e156.rows = e156.group := by decide +kernel
theorem order_162 : order e162.rows = e162.group := by decide +kernel
theorem order_168 : order e168.rows = e168.group := by decide +kernel
theorem order_174 : order e174.rows = e174.group := by decide +kernel
theorem order_180 : order e180.rows = e180.group := by decide +kernel
theorem order_186 : order e186.rows = e186.group := by decide +kernel
theorem order_192 : order e192.rows = e192.group := by decide +kernel
theorem order_198 : order e198.rows = e198.group := by decide +kernel
theorem order_204 : order e204.rows = e204.group := by decide +kernel
theorem order_210 : order e210.rows = e210.group := by decide +kernel
theorem order_216 : order e216.rows = e216.group := by decide +kernel

end Hamming.Automorph
