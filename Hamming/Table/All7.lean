module
public import Hamming.Combine
public import Hamming.Table.CR7_0
public import Hamming.Table.CR7_1
public import Hamming.Table.CR7_2
public import Hamming.Table.CR7_3
public import Hamming.Table.CR7_4
public import Hamming.Table.CR7_5
public import Hamming.Table.CR7_6
public import Hamming.Table.CR7_7
public import Hamming.Table.CR7_8
public import Hamming.Table.CR7_9
public import Hamming.Table.CR7_10
public import Hamming.Table.CR7_11
public import Hamming.Table.CR7_12
public import Hamming.Table.CR7_13

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem all7 : All 7 := discharge (add cR7_0 (add cR7_1 (add cR7_2 (add cR7_3 (add cR7_4 (add cR7_5 (add cR7_6 (add cR7_7 (add cR7_8 (add cR7_9 (add cR7_10 (add cR7_11 (add cR7_12 (add cR7_13 (empty 7))))))))))))))) (by decide +kernel)
end Hamming.Mask
