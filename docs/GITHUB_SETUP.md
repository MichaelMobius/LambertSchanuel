# GitHub setup

1. Create a private, empty repository named `LambertSchanuel` (no initial README).
2. Extract this archive into a local directory, preserving `.github/` and `.gitignore`.
3. From that directory, initialize and push:

```bash
git init -b main
git add .
git commit -m "Initialize Lean formalization and verification workflows"
git remote add origin https://github.com/YOUR-USERNAME/LambertSchanuel.git
git push -u origin main
```

4. In Actions, open `Lean CI - local proof candidates`. Download logs from the run's Artifacts section and the generated `lake-manifest.json` when available. Resolve compile errors before committing the lockfile. A successful run only checks the named lemmas; the propositions in `Targets.lean` are not theorems with proofs.
5. After local candidate CI succeeds, manually start `Lean CI - pinned OpenAI bridge` via Run workflow. Initially leave `include_discrepancy` unchecked. Check billing and disk/CPU/RAM before attempting this large build. If the hosted job exceeds limits, use a suitably provisioned runner or verified compatible compiled artifacts. Do not silently drop dependencies or skip the axiom audit.
6. Retain the first failed run's logs for diagnosis. Do not publish the repository as a completed formalization until the paper's actual theorem statements have proof terms and their transitive axioms have been audited.
