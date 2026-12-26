module
public import Hamming.Combine
public import Hamming.Table.CR6_0
public import Hamming.Table.CR6_1
public import Hamming.Table.CR6_2
public import Hamming.Table.CR6_3
public import Hamming.Table.CR6_4
public import Hamming.Table.CR6_5
public import Hamming.Table.CR6_6
public import Hamming.Table.CR6_7
public import Hamming.Table.CR6_8
public import Hamming.Table.CR6_9
public import Hamming.Table.CR6_10

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem all6 : All 6 := discharge (add cR6_0 (add cR6_1 (add cR6_2 (add cR6_3 (add cR6_4 (add cR6_5 (add cR6_6 (add cR6_7 (add cR6_8 (add cR6_9 (add cR6_10 (empty 6)))))))))))) (by decide +kernel)
end Hamming.Mask
