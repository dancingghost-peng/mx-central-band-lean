# Reproduction and verification record

**Snapshot checked on 2026-12-28.** Tested on Windows x86-64, with Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The [toolchain](../lean-toolchain), [Lake configuration](../lakefile.toml) and [dependency lock](../lake-manifest.json) are part of the snapshot. All 1,708 project modules use their original Lean module names under `src/`. No external research files or local binary caches are in the distribution.

## Checks run for this snapshot

| Check | Result and scope |
|---|---|
| Source inventory | 1,707 existing Lean sources copied byte for byte plus [`DirectGap`](../src/DirectGap.lean). The two audit roots reach the whole collection. |
| Project imports | 123 distinct direct external imports from Mathlib and Batteries. Source digests, module order, Lake roots and toolchain pins checked. |
| Targeted source elaboration | 32 existing modules recompiled in an isolated output tree, including all older build products flagged by source timestamps. The new `DirectGap` was compiled as well. Other project modules were taken from the existing build. |
| Lake smoke tests | `lake build Setup` and `lake build PntLib45Wiener Central` succeeded with the pinned packages. |
| Release verifier | `python scripts/reproduce.py --verify-only` finished successfully with the isolated output tree on the Lean search path. Both audit files were elaborated from source. |
| Project kernel replay | 1,708 modules, 28,203 constant records read. Lean's replay completed, and both targets were present. Constant records include generated declarations and definitions. |
| Clean Lake build | The full `lake build MX` from an empty project build directory was not run for this snapshot. The default reproduction command performs that build. |

The 32 existing modules recompiled in the isolated tree were

```text
Audit96 Basis96 Close68 Column96 Common96 Decay96 Direct95 Final96
Frame96 Imag96 Laws89 Lift95 Lines96 Paper83 PntLib45Asymptotics
PntLib45Fourier PntLib45SmoothExistence PntLib45Sobolev PntLib45Support
PntLib45Wiener Pole96 Power96 Price96 Ranges90 Scalar96 Shell96 Shift96
Table68 Tape68 Trace96 Transfer95 Uniform96
```

## Exact endpoint output

The following lines are extracted from the verifier. The first nine analytic arguments describe spectral or auxiliary analytic inputs. The last six are distribution estimates. The theorem types also contain the elementary conditions on the scales, plateau, sequence and mask.

```text
'MX96.mx_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
MX96.mx_zero (D : MX90.DeligneStatement) (K : MX90.Satake) (t : MX95.Fourth) (f : MX96.BK14) (g : MX96.BK19)
  (j : MX96.KI) (u : MX96.DrReal) (weil : MX19.Estimate.Spec.Weil42) (zeta : MX96.Tail) (ls : MX90.Large)
  (w : MX90.Walfisz) (abl : MX83.Positive83) (bt : MX90.IntervalBT) (pv : MX89.PV) (hb : MX89.HB) {base b radius : ℝ}
  (hs : 0 < base) (hd : 0 < radius) (φ : ℝ → ℝ) (flat : ∀ (y : ℝ), |y - 1 / 2| ≤ radius → φ y = 1 / 2) (X : ℕ → ℕ)
  (shell : ∀ᶠ (H : ℕ) in Filter.atTop, H ≤ X H ∧ X H < 2 * H) (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop)
  [(H : ℕ) → DecidablePred (bad H)] (bounded : ∀ (H q : ℕ), |mask H q| ≤ 1) :
  Filter.Tendsto
    (fun H => MX.original H (X H) (MX48.moduli H (X H) b) (MX.coeff (mask H) (bad H)) (MX.singular base (X H)) φ)
    Filter.atTop (nhds 0)

'MXRelease.mx_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
MXRelease.mx_zero (D : MX90.DeligneStatement) (K : MX90.Satake) (t : MXRelease.CuspGap) (f : MX96.BK14) (g : MX96.BK19)
  (j : MX96.KI) (u : MX96.DrReal) (weil : MX19.Estimate.Spec.Weil42) (zeta : MX96.Tail) (ls : MX90.Large)
  (w : MX90.Walfisz) (abl : MX83.Positive83) (bt : MX90.IntervalBT) (pv : MX89.PV) (hb : MX89.HB) {base b radius : ℝ}
  (hs : 0 < base) (hd : 0 < radius) (φ : ℝ → ℝ) (flat : ∀ (y : ℝ), |y - 1 / 2| ≤ radius → φ y = 1 / 2) (X : ℕ → ℕ)
  (shell : ∀ᶠ (H : ℕ) in atTop, H ≤ X H ∧ X H < 2 * H) (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop)
  [(H : ℕ) → DecidablePred (bad H)] (bounded : ∀ (H q : ℕ), |mask H q| ≤ 1) :
  Tendsto (fun H => MX.original H (X H) (MX48.moduli H (X H) b) (MX.coeff (mask H) (bad H)) (MX.singular base (X H)) φ)
    atTop (𝓝 0)
```

An assumption passed as a function argument is visible in `#check` even when it does not occur in `#print axioms`. In particular, the three foundation axioms above do not certify that a literature statement has been formalized. Consult the [input audit](EXTERNAL_THEOREMS.md) together with these signatures.

## Rebuild and inspect

From a new checkout use a clean environment without project-specific `LEAN_PATH` overrides. The [Python driver](../scripts/reproduce.py) uses only the standard library. On systems where the interpreter is named `python3`, substitute that command.

```sh
python scripts/reproduce.py
```

The individual commands can also be run from the repository root.

```sh
python scripts/check.py
lake env lean --version
lake exe cache get
lake build MX
lake env lean -R src src/Audit96.lean
lake env lean -R src src/DirectGap.lean
lake env lean --run scripts/Replay.lean
```

The driver defaults to three Lean threads unless `LEAN_NUM_THREADS` is set. Lower it on memory-constrained machines. Lake may still run multiple processes. The mathlib cache is optional. If it is inaccessible, use `python scripts/reproduce.py --no-cache`. Avoid updating dependencies while trying to reproduce this release.

[`check.py`](../scripts/check.py) is a snapshot integrity test. It checks the frozen source inventory, hashes, topological order, reachability, selected pins and a lexical list of proof escape markers. A lexical scan by itself cannot establish proof validity.

[`Replay.lean`](../scripts/Replay.lean) imports the external dependencies once, reads the project's compiled module data in topological order and invokes Lean's [`Lean.Replay`](https://github.com/leanprover/lean4/blob/v4.33.1/src/Lean/Replay.lean). It checks the presence of safe, nonpartial constants and both endpoints in the resulting kernel environment. The executable uses unsafe IO to load compiler artifacts. This is an additional check of compiled declarations with the same Lean implementation. It neither certifies that an old binary was built from a particular text nor rechecks all dependencies from their sources. Rebuilding with Lake is the way to test source elaboration independently of the pre-existing project binaries.
