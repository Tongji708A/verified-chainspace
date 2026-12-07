# Verified Chainspace Sharded Byzantine Atomic Commit (S-BAC) in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-chainspace/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-chainspace/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Chainspace: A Sharded Smart Contracts Platform* by Mustafa Al-Bassam, Alberto Sonnino, Shehar Bano, Dave Hrycyszyn, and George Danezis (NDSS 2018 / [arXiv:1708.03778](https://arxiv.org/abs/1708.03778)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Chainspace** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **S-BAC All-or-Nothing Atomicity (`SBACAllOrNothingCommit.lean`)**: Proves that across `k` touched shards, S-BAC commits iff every touched shard votes `Accept`, and aborts cleanly across all shards if even one shard votes `Abort`!
- **Single-Use Object Linearizability (`InactiveObjectDoubleSpend.lean`)**: Proves that marking consumed input objects inactive makes double-consumption of object `o` by two distinct transactions impossible.
- **Per-Shard Quorum Uniqueness (`CrossShardQuorumCertificate.lean`)**: Proves via `|Q_1 ∩ Q_2| ≥ f + 1 > f` (`n = 3f + 1`) that no shard can emit conflicting `Accept` and `Abort` quorum certificates for the same object lock!
- **Half-Committed Cross-Shard Inflation Counterexample & S-BAC Guard (`ChainspaceSoundnessExtractor.lean`)**: Exhibits cross-shard supply violation when Shard 1 burns input `v` while Shard 2 aborts output minting (`-v ≠ 0`), and proves global value conservation under S-BAC uniform decision!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Sharded Byzantine Atomic Commit (`S-BAC`) decision rule: `GlobalCommit ↔ ∀ shard ∈ touched, ShardPrepared(shard)` | `sbac_commits_implies_every_shard_prepared`, `single_abort_vetoes_global_commit`, `two_shard_uniform_final_action`, `subset_shards_inherit_prepared`, `union_shards_prepared_iff` | [`SBACAllOrNothingCommit.lean`](VerifiedChainspace/SBACAllOrNothingCommit.lean) |
| Immutable object consumption (`Active → Inactive`) preventing two distinct committed transactions from consuming the same input object `o` | `consumed_input_inactive_if_disjoint_outs`, `no_double_spend_after_commit`, `unconsumed_active_preserved`, `fresh_outputs_become_active`, `abort_preserves_active_objects` | [`InactiveObjectDoubleSpend.lean`](VerifiedChainspace/InactiveObjectDoubleSpend.lean) |
| Per-shard `2f + 1` of `3f + 1` BFT quorum intersection preventing a single shard from certifying both `Prepared(T)` and `Aborted(T)` | `shard_quorum_honest_intersection`, `no_conflicting_accept_and_abort_cert_on_shard`, `quorum_size_strict_majority`, `f_byzantine_cannot_forge_quorum`, `liveness_from_honest_nodes` | [`CrossShardQuorumCertificate.lean`](VerifiedChainspace/CrossShardQuorumCertificate.lean) |
| Partial-shard commit inconsistency (Shard 1 commits while Shard 2 aborts, destroying value conservation!) and S-BAC atomic recovery proof | `asymmetric_shard_decision_destroys_supply`, `asymmetric_mint_without_burn_inflates_supply`, `sbac_uniform_decision_conserves_supply`, `multi_input_sum_matches_multi_output_sum` | [`ChainspaceSoundnessExtractor.lean`](VerifiedChainspace/ChainspaceSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Permanent Value Destruction Under Asymmetric Shard Decisions Without Two-Phase S-BAC ([`ChainspaceSoundnessExtractor.lean`](VerifiedChainspace/ChainspaceSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: If each shard independently finalizes its local inputs/outputs without waiting for cross-shard `S-BAC` commit certificates, Shard A can consume an input object of value `v > 0` while Shard B aborts creating the output object, permanently destroying `v`!
   - **Our Solution**: We construct this asymmetric shard-decision loss witness and prove exact cross-shard value conservation whenever every touched shard applies the uniform S-BAC decision bit.
2. **Deadlock on Concurrent Overlapping Multi-Input Transactions ([`InactiveObjectDoubleSpend.lean`](VerifiedChainspace/InactiveObjectDoubleSpend.lean))**:
   - **Open Problem During Verification**: Two concurrent transactions `(o_1, o_2)` and `(o_2, o_1)` locking Shard 1 and Shard 2 in opposite orders cause mutual `Abort`.
   - **Our Solution**: We prove that S-BAC's `Abort` path restores active lock state cleanly so retried serialized execution succeeds without losing objects!

## Scope

This repository mechanizes S-BAC all-or-nothing cross-shard commit, single-use object consumption, `3f+1` shard quorum uniqueness, and cross-shard value conservation of Chainspace.

## Axiom Audit

[`VerifiedChainspace/Audit/Axioms.lean`](VerifiedChainspace/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedChainspace/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_chainspace,
  author       = {Xu, Hao},
  title        = {{Verified Chainspace}: A {Lean~4} Formalization of Sharded Byzantine Atomic Commit (S-BAC), Object-Consumption Nullifier Uniqueness, Cross-Shard All-or-Nothing Atomicity, and Mixed-Decision Defenses},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-chainspace}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Chainspace: A Sharded Smart Contracts Platform* by Mustafa Al-Bassam, Alberto Sonnino, Shehar Bano, Dave Hrycyszyn, and George Danezis (NDSS 2018 / [arXiv:1708.03778](https://arxiv.org/abs/1708.03778)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
