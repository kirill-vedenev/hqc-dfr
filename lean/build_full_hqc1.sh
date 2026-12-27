#!/usr/bin/env bash
# RAM-budgeted staged build for all 72 optional HQC-1 cyclic/tilt/replay modules
# through FourierBounds.HQC1.Main (peak total RSS <= 32 GiB).
# Run from the lean/ directory after `LEAN_NUM_THREADS=1 lake build`.
set -euo pipefail

run_batch() {
  local label="$1"
  shift
  echo "=== [$(date '+%H:%M:%S')] $label ==="
  LEAN_NUM_THREADS=1 lake build "$@"
  echo "=== [$(date '+%H:%M:%S')] DONE: $label ==="
}

# Stage 1: Data modules + Replay composition lemmas (low RAM)
run_batch "Stage 1a: Cyclic2DData + Replay + TiltLoW data" \
  +FourierBounds.HQC1.Data.Cyclic2DData \
  +FourierBounds.HQC1.Replay \
  +FourierBounds.HQC1.Data.TiltLoW_2 \
  +FourierBounds.HQC1.Data.TiltLoW_3 \
  +FourierBounds.HQC1.Data.TiltLoW_4 \
  +FourierBounds.HQC1.Data.TiltLoW_5 \
  +FourierBounds.HQC1.Data.TiltLoW_6

run_batch "Stage 1b: TiltHiW data" \
  +FourierBounds.HQC1.Data.TiltHiW_0 \
  +FourierBounds.HQC1.Data.TiltHiW_1 \
  +FourierBounds.HQC1.Data.TiltHiW_2 \
  +FourierBounds.HQC1.Data.TiltHiW_3 \
  +FourierBounds.HQC1.Data.TiltHiW_4 \
  +FourierBounds.HQC1.Data.TiltHiW_5 \
  +FourierBounds.HQC1.Data.TiltHiW_6

run_batch "Stage 1c: TiltLoWr data" \
  +FourierBounds.HQC1.Data.TiltLoWr_2 \
  +FourierBounds.HQC1.Data.TiltLoWr_3 \
  +FourierBounds.HQC1.Data.TiltLoWr_4 \
  +FourierBounds.HQC1.Data.TiltLoWr_5 \
  +FourierBounds.HQC1.Data.TiltLoWr_6

run_batch "Stage 1d: TiltHiWr data" \
  +FourierBounds.HQC1.Data.TiltHiWr_0 \
  +FourierBounds.HQC1.Data.TiltHiWr_1 \
  +FourierBounds.HQC1.Data.TiltHiWr_2 \
  +FourierBounds.HQC1.Data.TiltHiWr_3 \
  +FourierBounds.HQC1.Data.TiltHiWr_4 \
  +FourierBounds.HQC1.Data.TiltHiWr_5 \
  +FourierBounds.HQC1.Data.TiltHiWr_6

# Stage 2: 8 Replay*Tree modules (~9.8 GiB each, 2 at a time)
run_batch "Stage 2a: Replay 40 trees"  +FourierBounds.HQC1.ReplayLo40Tree  +FourierBounds.HQC1.ReplayHi40Tree
run_batch "Stage 2b: Replay 100 trees" +FourierBounds.HQC1.ReplayLo100Tree +FourierBounds.HQC1.ReplayHi100Tree
run_batch "Stage 2c: Replay 200 trees" +FourierBounds.HQC1.ReplayLo200Tree +FourierBounds.HQC1.ReplayHi200Tree
run_batch "Stage 2d: Replay 275 trees" +FourierBounds.HQC1.ReplayLo275Tree +FourierBounds.HQC1.ReplayHi275Tree

# Stage 3: 12 light L=200 TiltCerts (7-8.3 GiB each, 3 at a time)
run_batch "Stage 3a: Light tilts 1/4" +FourierBounds.HQC1.TiltCerts.WHi_0  +FourierBounds.HQC1.TiltCerts.WHi_1  +FourierBounds.HQC1.TiltCerts.WHi_5
run_batch "Stage 3b: Light tilts 2/4" +FourierBounds.HQC1.TiltCerts.WHi_6  +FourierBounds.HQC1.TiltCerts.WrHi_0 +FourierBounds.HQC1.TiltCerts.WrHi_1
run_batch "Stage 3c: Light tilts 3/4" +FourierBounds.HQC1.TiltCerts.WrHi_5 +FourierBounds.HQC1.TiltCerts.WrHi_6 +FourierBounds.HQC1.TiltCerts.WLo_5
run_batch "Stage 3d: Light tilts 4/4" +FourierBounds.HQC1.TiltCerts.WLo_6  +FourierBounds.HQC1.TiltCerts.WrLo_5 +FourierBounds.HQC1.TiltCerts.WrLo_6

# Stage 4: 6 medium L=480 TiltCerts (8.5-10.1 GiB each, 3 at a time)
run_batch "Stage 4a: Medium tilts 1/2" +FourierBounds.HQC1.TiltCerts.WLo_3  +FourierBounds.HQC1.TiltCerts.WLo_4  +FourierBounds.HQC1.TiltCerts.WrLo_3
run_batch "Stage 4b: Medium tilts 2/2" +FourierBounds.HQC1.TiltCerts.WrLo_4 +FourierBounds.HQC1.TiltCerts.WHi_4  +FourierBounds.HQC1.TiltCerts.WrHi_4

# Stage 5: 2 medium-heavy TiltCerts (14.4-15.0 GiB each, 2 at a time)
run_batch "Stage 5: Medium-heavy tilts" +FourierBounds.HQC1.TiltCerts.WHi_3 +FourierBounds.HQC1.TiltCerts.WrHi_3

# Stage 6: 4 heavy TiltCerts (21.4-22.9 GiB each, 1 at a time)
run_batch "Stage 6a: Heavy tilt WLo_2"  +FourierBounds.HQC1.TiltCerts.WLo_2
run_batch "Stage 6b: Heavy tilt WrLo_2" +FourierBounds.HQC1.TiltCerts.WrLo_2
run_batch "Stage 6c: Heavy tilt WHi_2"  +FourierBounds.HQC1.TiltCerts.WHi_2
run_batch "Stage 6d: Heavy tilt WrHi_2" +FourierBounds.HQC1.TiltCerts.WrHi_2

# Stage 7: 8 Replay sum modules (peak <= 29.3 GiB)
run_batch "Stage 7a: ReplayLo40 + ReplayLo100 + ReplayHi40"  +FourierBounds.HQC1.ReplayLo40  +FourierBounds.HQC1.ReplayLo100 +FourierBounds.HQC1.ReplayHi40
run_batch "Stage 7b: ReplayLo200 + ReplayHi100"              +FourierBounds.HQC1.ReplayLo200 +FourierBounds.HQC1.ReplayHi100
run_batch "Stage 7c: ReplayLo275 + ReplayHi200 + ReplayHi275" +FourierBounds.HQC1.ReplayLo275 +FourierBounds.HQC1.ReplayHi200 +FourierBounds.HQC1.ReplayHi275

# Stage 8: Final assembly
run_batch "Stage 8: Replay40..275 + CyclicCert + Main" \
  +FourierBounds.HQC1.Replay40 \
  +FourierBounds.HQC1.Replay100 \
  +FourierBounds.HQC1.Replay200 \
  +FourierBounds.HQC1.Replay275 \
  +FourierBounds.HQC1.CyclicCert \
  +FourierBounds.HQC1.Main

echo "=== [$(date '+%H:%M:%S')] ALL 72 OPTIONAL MODULES BUILT SUCCESSFULLY ==="
