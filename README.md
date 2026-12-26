# HC-RRG Lean proofs for Hexagon 2612.06521v1

The public TeX SHA-256 is 1829c6658d5c57ace003d99dc37f5e4b08805b572bc61994d145c21fcd42c2be.

HC_RRGHexagon.lean imports the proofs. The correspondence table hexagon-roots.tsv maps the 32 numbered statements and two Claims to their Lean declarations.

Build with Lean 4.19.0 and the dependency revisions pinned in lake-manifest.json.

    lake exe cache get
    lake build

For an independent sequential build and trust-zero replay, use Python 3.11+ with the recorded Windows Lean binary and a cache of the pinned third-party packages.

    python verify-hexagon.py --lean LEAN_EXE --dependency-cache LAKE_PACKAGES --output NEW_VERIFICATION_DIRECTORY

The verifier can resume a partial build by checking prior object digests. It writes receipt.json after the complete source build and replay succeed.
