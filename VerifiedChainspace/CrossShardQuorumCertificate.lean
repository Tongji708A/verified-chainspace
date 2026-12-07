import Mathlib.Data.Finset.Card

namespace VerifiedChainspace.CrossShardQuorumCertificate

/-- Two shard quorums of size `2f + 1` inside a universe of size `3f + 1`
intersect in at least one node outside a Byzantine set of size at most `f`. -/
theorem shard_quorum_honest_intersection
    (f : ℕ) (Q1 Q2 C U : Finset ℕ)
    (h1 : Q1 ⊆ U) (h2 : Q2 ⊆ U)
    (hU : U.card = 3 * f + 1)
    (hq1 : Q1.card ≥ 2 * f + 1)
    (hq2 : Q2.card ≥ 2 * f + 1)
    (hC : C.card ≤ f) :
    ∃ h ∈ Q1 ∩ Q2, h ∉ C := by
  have hunion_sub : Q1 ∪ Q2 ⊆ U := Finset.union_subset h1 h2
  have hunion_card : (Q1 ∪ Q2).card ≤ 3 * f + 1 := by
    simpa [hU] using Finset.card_le_card hunion_sub
  have hsum :
      (Q1 ∪ Q2).card + (Q1 ∩ Q2).card = Q1.card + Q2.card :=
    Finset.card_union_add_card_inter Q1 Q2
  have hinter : (Q1 ∩ Q2).card ≥ f + 1 := by
    omega
  by_contra hnone
  push Not at hnone
  have hsub : Q1 ∩ Q2 ⊆ C := by
    intro x hx
    exact hnone x hx
  have hcard : (Q1 ∩ Q2).card ≤ f :=
    le_trans (Finset.card_le_card hsub) hC
  omega

/-- Honest nodes cast a single vote bit, so an accept certificate and an abort
certificate on the same shard cannot both contain an honest common voter. -/
theorem no_conflicting_accept_and_abort_cert_on_shard
    (Q_acc Q_abt C : Finset ℕ) (honestVote : ℕ → Bool)
    (hacc : ∀ x ∈ Q_acc, x ∉ C → honestVote x = true)
    (habt : ∀ x ∈ Q_abt, x ∉ C → honestVote x = false)
    (hinter : ∃ h ∈ Q_acc ∩ Q_abt, h ∉ C) : False := by
  rcases hinter with ⟨h, hmem, hnin⟩
  rcases Finset.mem_inter.mp hmem with ⟨hacc_mem, habt_mem⟩
  have ht : honestVote h = true := hacc h hacc_mem hnin
  have hf : honestVote h = false := habt h habt_mem hnin
  rw [ht] at hf
  cases hf

/-- A pair of quorums is a strict majority of the shard universe. -/
theorem quorum_size_strict_majority (f : ℕ) :
    2 * (2 * f + 1) > 3 * f + 1 := by
  omega

/-- A set of at most `f` Byzantine nodes is too small to assemble a quorum. -/
theorem f_byzantine_cannot_forge_quorum (f : ℕ) :
    f < 2 * f + 1 := by
  omega

/-- After removing at most `f` Byzantine nodes, the remaining honest nodes
still form a quorum of size `2f + 1`. -/
theorem liveness_from_honest_nodes (f : ℕ) :
    (3 * f + 1) - f = 2 * f + 1 := by
  omega

end VerifiedChainspace.CrossShardQuorumCertificate
