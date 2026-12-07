import Mathlib.Data.Finset.Basic

namespace VerifiedChainspace.InactiveObjectDoubleSpend

/-- One commit step: drop consumed inputs and mint fresh outputs. -/
def consumeStep (active ins outs : Finset ℕ) : Finset ℕ :=
  (active \ ins) ∪ outs

/-- A consumed input stays inactive when it is not also minted as an output. -/
theorem consumed_input_inactive_if_disjoint_outs
    (active ins outs : Finset ℕ) (o : ℕ)
    (ho : o ∈ ins) (hdis : Disjoint ins outs) :
    o ∉ consumeStep active ins outs := by
  intro hmem
  rcases Finset.mem_union.mp hmem with hleft | hright
  · exact (Finset.mem_sdiff.mp hleft).2 ho
  · exact Finset.disjoint_left.mp hdis ho hright

/-- After a commit consumes `o`, a later transaction on the new active set cannot spend `o`. -/
theorem no_double_spend_after_commit
    (active ins1 outs1 ins2 : Finset ℕ) (o : ℕ)
    (ho : o ∈ ins1) (hdis : Disjoint ins1 outs1)
    (hsub : ins2 ⊆ consumeStep active ins1 outs1) :
    o ∉ ins2 := by
  intro hin
  exact consumed_input_inactive_if_disjoint_outs active ins1 outs1 o ho hdis (hsub hin)

/-- An active object that the transaction does not consume stays active. -/
theorem unconsumed_active_preserved
    (active ins outs : Finset ℕ) (o : ℕ)
    (hact : o ∈ active) (hnin : o ∉ ins) :
    o ∈ consumeStep active ins outs := by
  apply Finset.mem_union.mpr
  exact Or.inl (Finset.mem_sdiff.mpr ⟨hact, hnin⟩)

/-- Every freshly minted output is active after the commit step. -/
theorem fresh_outputs_become_active
    (active ins outs : Finset ℕ) (o : ℕ)
    (ho : o ∈ outs) :
    o ∈ consumeStep active ins outs := by
  apply Finset.mem_union.mpr
  exact Or.inr ho

/-- An aborted S-BAC decision leaves the active object set unchanged. -/
theorem abort_preserves_active_objects
    (active ins outs : Finset ℕ) (commit : Bool)
    (h : commit = false) :
    (if commit then consumeStep active ins outs else active) = active := by
  simp [h]

end VerifiedChainspace.InactiveObjectDoubleSpend
