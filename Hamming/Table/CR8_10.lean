module
public import Hamming.Exhaust
public import Hamming.Table.R8_10

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR8_10 : Closed 8 aR8_10 := assembled vR8_10 (by decide +kernel)
end Hamming.Mask
