module
public import Hamming.Combine
public import Hamming.Table.CR8_0
public import Hamming.Table.CR8_1
public import Hamming.Table.CR8_2
public import Hamming.Table.CR8_3
public import Hamming.Table.CR8_4
public import Hamming.Table.CR8_5
public import Hamming.Table.CR8_6
public import Hamming.Table.CR8_7
public import Hamming.Table.CR8_8
public import Hamming.Table.CR8_9
public import Hamming.Table.CR8_10
public import Hamming.Table.CR8_11
public import Hamming.Table.CR8_12
public import Hamming.Table.CR8_13
public import Hamming.Table.CR8_14
public import Hamming.Table.CR8_15
public import Hamming.Table.CR8_16
public import Hamming.Table.CR8_17
public import Hamming.Table.CR8_18
public import Hamming.Table.CR8_19

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem all8 : All 8 := discharge (add cR8_0 (add cR8_1 (add cR8_2 (add cR8_3 (add cR8_4 (add cR8_5 (add cR8_6 (add cR8_7 (add cR8_8 (add cR8_9 (add cR8_10 (add cR8_11 (add cR8_12 (add cR8_13 (add cR8_14 (add cR8_15 (add cR8_16 (add cR8_17 (add cR8_18 (add cR8_19 (empty 8))))))))))))))))))))) (by decide +kernel)
end Hamming.Mask
