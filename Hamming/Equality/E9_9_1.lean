module
public import Hamming.EqualityMask

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_9_1 : Word := [0, 0, 0, 0, 0, 1, 1, 2, 2]
def qE9_9_1_0 : Batch := [
([0, 1, 2, 3, 4, 5, 5, 5, 6], 0x425200085480000520003, []),
([0, 1, 2, 3, 4, 5, 5, 6, 6], 0x85840000610002, []),
([0, 1, 2, 3, 4, 5, 5, 6, 7], 0x85480000520002, []),
([0, 1, 2, 3, 4, 5, 6, 5, 6], 0x635001, []),
([0, 1, 2, 3, 4, 5, 6, 5, 7], 0x85498000526002, []),
([0, 1, 2, 3, 4, 5, 6, 7, 8], 0x625001, [])]
theorem vE9_9_1_0 : Checked 9 aE9_9_1 qE9_9_1_0 := batch (by decide +kernel)
end Hamming.Equality
