import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

namespace VerifiedChainspace.ChainspaceSoundnessExtractor

/-- Shard-1 commits the input burn while shard-2 aborts the output mint.
The global supply then falls by `v` and is not conserved. -/
theorem asymmetric_shard_decision_destroys_supply
    (v delta1 delta2 : ℤ)
    (hBurn : delta1 = -v) (hAbort : delta2 = 0) (hv : 0 < v) :
    delta1 + delta2 = -v ∧ delta1 + delta2 ≠ 0 := by
  omega

/-- Shard-1 aborts the input burn while shard-2 commits the output mint.
The global supply then rises by `v`. -/
theorem asymmetric_mint_without_burn_inflates_supply
    (v delta1 delta2 : ℤ)
    (hAbort : delta1 = 0) (hMint : delta2 = v) (hv : 0 < v) :
    delta1 + delta2 = v ∧ 0 < delta1 + delta2 := by
  omega

/-- One Boolean decision applied to both shards conserves supply:
a commit burns `v` on the input shard and mints `v` on the output shard,
and an abort applies a zero delta on both. -/
theorem sbac_uniform_decision_conserves_supply (dec : Bool) (v : ℤ) :
    (if dec then -v else (0 : ℤ)) + (if dec then v else 0) = 0 := by
  cases dec with
  | false =>
    show (0 : ℤ) + 0 = 0
    ring
  | true =>
    show (-v) + v = 0
    ring

/-- Two spent inputs, two created outputs, and a fee preserve the sum of balances
when the inputs equal the outputs plus the fee. -/
theorem multi_input_sum_matches_multi_output_sum
    (bal1 bal2 in1 in2 out1 out2 fee : ℤ)
    (hBalance : in1 + in2 = out1 + out2 + fee) :
    (bal1 - in1) + (bal2 - in2) + out1 + out2 + fee = bal1 + bal2 := by
  calc
    (bal1 - in1) + (bal2 - in2) + out1 + out2 + fee
        = bal1 + bal2 - (in1 + in2) + (out1 + out2 + fee) := by ring
    _ = bal1 + bal2 - (in1 + in2) + (in1 + in2) := by rw [hBalance]
    _ = bal1 + bal2 := by ring

end VerifiedChainspace.ChainspaceSoundnessExtractor
