module
public import Hamming.Automorph.Search
public import Hamming.Realize.Data

@[expose] public section
namespace Hamming.Automorph
open Realize

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem order_4 : order e4.rows = e4.group := by decide +kernel
theorem order_10 : order e10.rows = e10.group := by decide +kernel
theorem order_16 : order e16.rows = e16.group := by decide +kernel
theorem order_22 : order e22.rows = e22.group := by decide +kernel
theorem order_28 : order e28.rows = e28.group := by decide +kernel
theorem order_34 : order e34.rows = e34.group := by decide +kernel
theorem order_40 : order e40.rows = e40.group := by decide +kernel
theorem order_46 : order e46.rows = e46.group := by decide +kernel
theorem order_52 : order e52.rows = e52.group := by decide +kernel
theorem order_58 : order e58.rows = e58.group := by decide +kernel
theorem order_64 : order e64.rows = e64.group := by decide +kernel
theorem order_70 : order e70.rows = e70.group := by decide +kernel
theorem order_76 : order e76.rows = e76.group := by decide +kernel
theorem order_82 : order e82.rows = e82.group := by decide +kernel
theorem order_88 : order e88.rows = e88.group := by decide +kernel
theorem order_94 : order e94.rows = e94.group := by decide +kernel
theorem order_100 : order e100.rows = e100.group := by decide +kernel
theorem order_106 : order e106.rows = e106.group := by decide +kernel
theorem order_112 : order e112.rows = e112.group := by decide +kernel
theorem order_118 : order e118.rows = e118.group := by decide +kernel
theorem order_124 : order e124.rows = e124.group := by decide +kernel
theorem order_130 : order e130.rows = e130.group := by decide +kernel
theorem order_136 : order e136.rows = e136.group := by decide +kernel
theorem order_142 : order e142.rows = e142.group := by decide +kernel
theorem order_148 : order e148.rows = e148.group := by decide +kernel
theorem order_154 : order e154.rows = e154.group := by decide +kernel
theorem order_160 : order e160.rows = e160.group := by decide +kernel
theorem order_166 : order e166.rows = e166.group := by decide +kernel
theorem order_172 : order e172.rows = e172.group := by decide +kernel
theorem order_178 : order e178.rows = e178.group := by decide +kernel
theorem order_184 : order e184.rows = e184.group := by decide +kernel
theorem order_190 : order e190.rows = e190.group := by decide +kernel
theorem order_196 : order e196.rows = e196.group := by decide +kernel
theorem order_202 : order e202.rows = e202.group := by decide +kernel
theorem order_208 : order e208.rows = e208.group := by decide +kernel
theorem order_214 : order e214.rows = e214.group := by decide +kernel

end Hamming.Automorph
