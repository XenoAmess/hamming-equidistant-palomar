module
public import Hamming.Differences

@[expose] public section
namespace Hamming.Changes
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem slice6 : slice 6 = true := by decide +kernel
end Hamming.Changes
