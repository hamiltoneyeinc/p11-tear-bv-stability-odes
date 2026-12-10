#!/usr/bin/env bash
# Open reproducibility replay script for Project P11 (Lane A Open Authority).
# Replays the standalone float64 JAX lubrication PDE + 2D Fourier wave-optics worker
# and checks staged SHA-256 receipt integrity.
set -euo pipefail
python3 sim/p11_sandbox_worker.py /tmp/p11_replay_sim.json
python3 - << 'PY'
import hashlib, json
from pathlib import Path
rec = json.loads(Path("evidence/receipt.json").read_text(encoding="utf-8"))
for rel, exp in rec["files_sha256"].items():
    act = hashlib.sha256(Path(rel).read_bytes()).hexdigest()
    assert act == exp, f"SHA-256 mismatch for {rel}: {act} != {exp}"
print(f"P11_OPEN_RECEIPT_OK: {len(rec['files_sha256'])} staged files verified.")
PY
