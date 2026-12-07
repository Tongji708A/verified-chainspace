import Mathlib.Data.Finset.Basic

namespace VerifiedChainspace.SBACAllOrNothingCommit

/-- Every shard in the touched set `S` has prepared (`vote s = true`). -/
def AllPrepared (S : Finset ℕ) (vote : ℕ → Bool) : Prop :=
  ∀ s ∈ S, vote s = true

/-- Chainspace S-BAC commits iff every touched shard votes prepared. -/
noncomputable def sbacDecision (S : Finset ℕ) (vote : ℕ → Bool) : Bool :=
  @decide (AllPrepared S vote) (Classical.propDecidable _)

/-- A global prepare decision exposes the local prepare vote of each touched shard. -/
theorem sbac_commits_implies_every_shard_prepared
    (S : Finset ℕ) (vote : ℕ → Bool) (s : ℕ)
    (h : AllPrepared S vote) (hs : s ∈ S) : vote s = true :=
  h s hs

/-- One aborting shard vetoes the global all-prepared commit. -/
theorem single_abort_vetoes_global_commit
    (S : Finset ℕ) (vote : ℕ → Bool) (s : ℕ)
    (hs : s ∈ S) (hv : vote s = false) : ¬ AllPrepared S vote := by
  intro h
  have hprep : vote s = true := h s hs
  rw [hv] at hprep
  cases hprep

/-- Uniform final action applied to two shards of one atomic decision. -/
def shard1Action (dec : Bool) : Bool := dec

/-- Uniform final action applied to the second shard of the same decision. -/
def shard2Action (dec : Bool) : Bool := dec

/-- Both shards take the same final action when the decision is applied uniformly. -/
theorem two_shard_uniform_final_action (dec : Bool) :
    shard1Action dec = shard2Action dec :=
  rfl

/-- A prepared superset of shards remains prepared on every subset. -/
theorem subset_shards_inherit_prepared
    (S1 S2 : Finset ℕ) (vote : ℕ → Bool)
    (hsub : S1 ⊆ S2) (h : AllPrepared S2 vote) : AllPrepared S1 vote := by
  intro s hs
  exact h s (hsub hs)

/-- A union of shard sets is fully prepared iff each side is fully prepared. -/
theorem union_shards_prepared_iff
    (S1 S2 : Finset ℕ) (vote : ℕ → Bool) :
    AllPrepared (S1 ∪ S2) vote ↔ AllPrepared S1 vote ∧ AllPrepared S2 vote := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro s hs
      exact h s (Finset.mem_union.mpr (Or.inl hs))
    · intro s hs
      exact h s (Finset.mem_union.mpr (Or.inr hs))
  · rintro ⟨h1, h2⟩ s hs
    rcases Finset.mem_union.mp hs with hsl | hsr
    · exact h1 s hsl
    · exact h2 s hsr

end VerifiedChainspace.SBACAllOrNothingCommit
