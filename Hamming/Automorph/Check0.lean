module
public import Hamming.Automorph.Search
public import Hamming.Realize.Data

@[expose] public section
namespace Hamming.Automorph
open Realize

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem order_1 : order e1.rows = e1.group := by decide +kernel
theorem order_7 : order e7.rows = e7.group := by decide +kernel
theorem order_13 : order e13.rows = e13.group := by decide +kernel
theorem order_19 : order e19.rows = e19.group := by decide +kernel
theorem order_25 : order e25.rows = e25.group := by decide +kernel
theorem order_31 : order e31.rows = e31.group := by decide +kernel
theorem order_37 : order e37.rows = e37.group := by decide +kernel
theorem order_43 : order e43.rows = e43.group := by decide +kernel
theorem order_49 : order e49.rows = e49.group := by decide +kernel
theorem order_55 : order e55.rows = e55.group := by decide +kernel
theorem order_61 : order e61.rows = e61.group := by decide +kernel
theorem order_67 : order e67.rows = e67.group := by decide +kernel
theorem order_73 : order e73.rows = e73.group := by decide +kernel
theorem order_79 : order e79.rows = e79.group := by decide +kernel
theorem order_85 : order e85.rows = e85.group := by decide +kernel
theorem order_91 : order e91.rows = e91.group := by decide +kernel
theorem order_97 : order e97.rows = e97.group := by decide +kernel
theorem order_103 : order e103.rows = e103.group := by decide +kernel
theorem order_109 : order e109.rows = e109.group := by decide +kernel
theorem order_115 : order e115.rows = e115.group := by decide +kernel
theorem order_121 : order e121.rows = e121.group := by decide +kernel
theorem order_127 : order e127.rows = e127.group := by decide +kernel
theorem order_133 : order e133.rows = e133.group := by decide +kernel
theorem order_139 : order e139.rows = e139.group := by decide +kernel
theorem order_145 : order e145.rows = e145.group := by decide +kernel
theorem order_151 : order e151.rows = e151.group := by decide +kernel
theorem order_157 : order e157.rows = e157.group := by decide +kernel
theorem order_163 : order e163.rows = e163.group := by decide +kernel
theorem order_169 : order e169.rows = e169.group := by decide +kernel
theorem order_175 : order e175.rows = e175.group := by decide +kernel
theorem order_181 : order e181.rows = e181.group := by decide +kernel
theorem order_187 : order e187.rows = e187.group := by decide +kernel
theorem order_193 : order e193.rows = e193.group := by decide +kernel
theorem order_199 : order e199.rows = e199.group := by decide +kernel
theorem order_205 : order e205.rows = e205.group := by decide +kernel
theorem order_211 : order e211.rows = e211.group := by decide +kernel
theorem order_217 : order e217.rows = e217.group := by decide +kernel

end Hamming.Automorph
