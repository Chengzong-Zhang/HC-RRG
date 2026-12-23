# HC-RRG

Lean 4 proofs for **The Mixing Transition of Glauber Dynamics for the Hard-Core Model on Random Regular Graphs**, by Chengzong Zhang (Nanjing University).

For single-site heat-bath updates on random regular graphs, the large-degree transition approaches activity one from above. At sufficiently large fixed degree, mixing is optimal simultaneously for all activities in (0, 1] with high probability. For each fixed activity above one, at sufficiently large fixed degree every maximum independent set is an exponentially slow start.

## Where to start

| Manuscript | Lean declaration | Source |
| --- | --- | --- |
| 1.1 ? Fixed activities and the leading exponential rate | `HC_RRG.fixedActivities` | [HC_RRGCore.lean](HC_RRGCore.lean) |
| 3.1 ? Rapid mixing and functional inequalities | `HC_RRG.rapidMixing` | [HC_RRGCore.lean](HC_RRGCore.lean) |
| 5.1 ? Slow mixing near the transition | `HC_RRG.slowMixing` | [HC_RRGSlowMain.lean](HC_RRGSlowMain.lean) |

Read the proposition definitions immediately preceding the theorems for their exact quantifiers. [Semantic coherence](HC_RRGSemanticCoherence.lean) relates the definitions of total variation, spectral gap and mixing time. The proof of 5.1 specializes a more general local-kernel bound to the single-site chain.

## Build and replay

Use Git, [elan](https://github.com/leanprover/elan), and Python 3.10 or later. The project pins Lean 4.19.0 and the dependency revisions. Run from the repository root.

```sh
lake exe cache get
lake build
P8_RUN_ID=local lake env lean --run audit/Replay.lean
```

In PowerShell, replace the last line with

```powershell
$env:P8_RUN_ID = "local"
lake env lean --run audit/Replay.lean
```

Check for the three declarations above, the axiom lists and the final `REPLAY_COMPLETE local` line. The replay writes diagnostic files in the working directory.

For two separate builds, use a clean checkout, an archive created from the same commit without a top-level directory, and a new output path. This is a substantial build. Use a short local path on Windows.

```sh
git archive --format=zip -o ../hc-rrg-check.zip HEAD
python verify.py ../hc-rrg-check.zip ../hc-rrg-check
```

[verify.py](verify.py) checks the source manifest, dependency revisions, declaration exclusions, root types and kernel replay in both trees. It compares the compiled project artifacts and writes `comparison.json` on success. Use only trusted source archives. The optional `HC_RRG_DEPENDENCY_SEED` directory may supply pinned third-party checkouts and caches.

## Scope and evidence

The [source build receipt](evidence/source-status.json) and [replay log](evidence/source-replay.log) record a Windows run using an independently initialized source tree resumed in place. The three main proofs and coherence lemmas reached 54,975 declarations. The recorded axioms are `propext`, `Classical.choice` and `Quot.sound`. The replay uses trust level zero.

The receipt identifies the original candidate ZIP, whose hash differs from a Git archive. All 1,304 project modules, the replay program and build inputs were compared byte for byte with the checked sources. The public manifest covers those inputs. Documentation and evidence are separate. The source receipt alone does not establish a two-build comparison.

This repository covers the three stated targets. Some proofs follow alternative arguments. Full appendix coverage and independent human review of every step remain incomplete. Lean checks the formal statements. Their correspondence to the paper requires separate mathematical review.

OpenAI ChatGPT and Codex contributed substantially to proof development and Lean formalization. The author directed the investigation and coordinated verification.
