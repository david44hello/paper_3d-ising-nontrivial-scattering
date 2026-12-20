# Lake Comparator Configuration

This directory contains the independent `lake comparator` challenge file (`Challenge.lean`),
the target configuration (`comparator.json`), and the comparator Lake configuration (`lakefile.toml`).

## Running locally

Stage a temporary working copy of `lean/` (preserving `lake-manifest.json`), copy `Challenge.lean`,
`comparator.json`, and `comparator/lakefile.toml` into that staged `lean/` directory, and run from
inside `lean/`:

```bash
lake comparator
lake comparator --paranoid
```

Both commands read `comparator.json` in `lean/` by default. To use a separate configuration file
(for example, with standalone `nanoda_bin` 0.4.32 configured via `external_kernels` and
`enable_nanoda` omitted or `false`), pass `--config <file>` from inside `lean/`:

```bash
lake comparator --config standalone.json
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
