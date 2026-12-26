module
public import Hamming.Automorph.Search
public import Hamming.Realize.Data

@[expose] public section
namespace Hamming.Automorph
open Realize

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem order_2 : order e2.rows = e2.group := by decide +kernel
theorem order_8 : order e8.rows = e8.group := by decide +kernel
theorem order_14 : order e14.rows = e14.group := by decide +kernel
theorem order_20 : order e20.rows = e20.group := by decide +kernel
theorem order_26 : order e26.rows = e26.group := by decide +kernel
theorem order_32 : order e32.rows = e32.group := by decide +kernel
theorem order_38 : order e38.rows = e38.group := by decide +kernel
theorem order_44 : order e44.rows = e44.group := by decide +kernel
theorem order_50 : order e50.rows = e50.group := by decide +kernel
theorem order_56 : order e56.rows = e56.group := by decide +kernel
theorem order_62 : order e62.rows = e62.group := by decide +kernel
theorem order_68 : order e68.rows = e68.group := by decide +kernel
theorem order_74 : order e74.rows = e74.group := by decide +kernel
theorem order_80 : order e80.rows = e80.group := by decide +kernel
theorem order_86 : order e86.rows = e86.group := by decide +kernel
theorem order_92 : order e92.rows = e92.group := by decide +kernel
theorem order_98 : order e98.rows = e98.group := by decide +kernel
theorem order_104 : order e104.rows = e104.group := by decide +kernel
theorem order_110 : order e110.rows = e110.group := by decide +kernel
theorem order_116 : order e116.rows = e116.group := by decide +kernel
theorem order_122 : order e122.rows = e122.group := by decide +kernel
theorem order_128 : order e128.rows = e128.group := by decide +kernel
theorem order_134 : order e134.rows = e134.group := by decide +kernel
theorem order_140 : order e140.rows = e140.group := by decide +kernel
theorem order_146 : order e146.rows = e146.group := by decide +kernel
theorem order_152 : order e152.rows = e152.group := by decide +kernel
theorem order_158 : order e158.rows = e158.group := by decide +kernel
theorem order_164 : order e164.rows = e164.group := by decide +kernel
theorem order_170 : order e170.rows = e170.group := by decide +kernel
theorem order_176 : order e176.rows = e176.group := by decide +kernel
theorem order_182 : order e182.rows = e182.group := by decide +kernel
theorem order_188 : order e188.rows = e188.group := by decide +kernel
theorem order_194 : order e194.rows = e194.group := by decide +kernel
theorem order_200 : order e200.rows = e200.group := by decide +kernel
theorem order_206 : order e206.rows = e206.group := by decide +kernel
theorem order_212 : order e212.rows = e212.group := by decide +kernel
theorem order_218 : order e218.rows = e218.group := by decide +kernel

end Hamming.Automorph
