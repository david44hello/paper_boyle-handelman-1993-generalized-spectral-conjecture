# Comparator Verification (`comparator/`)

This directory provides whole-library `lake comparator` scaffolding comparing all **25** mapped theorem declarations in `Challenge.lean` (with proofs left open as `sorry`) against the proved solution module `BoyleHandelmanGSC.Paper.Statements` in `../lean/`.

## Contents

- `Challenge.lean` — All 25 mapped theorem statements matching `../lean/BoyleHandelmanGSC/Paper/Statements.lean` verbatim with open proofs.
- `comparator.json` — Target list naming all 25 declarations in `BoyleHandelmanGSC`.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` — Standalone Lean 4 (`v4.35.0`) workspace importing `../lean` and `comparator`.

## How to verify

From this directory (`comparator/`), after building `../lean` (`cd ../lean && bash scripts/check.sh`):

```sh
lake --no-cache build Challenge
lake comparator --config=comparator.json
```

For the 6-flagship standalone Mathlib-only Palomar challenge (`RegistryChallenge.lean` vs. `RegistrySolution.lean`), see `../lean/comparator.json`. For independent kernel replay across `leanchecker` and `nanoda` (`0.4.32`), see `../lean/scripts/kernel_replay.sh`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
