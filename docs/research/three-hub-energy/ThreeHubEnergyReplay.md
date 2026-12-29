# Replay the three-hub positive square energy certificate

The supplemental sources are `ThreeHubEnergy.lean`,
`ThreeHubMoments.lean`, `ThreeHubScalarObstruction.lean` and the written
derivation `ThreeHubEnergyAudit.md`. The Lean sources import the frozen
target, downloaded as `EnergyTarget.lean` in the commands below.

Use a Lake project with Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. From the project directory, set
`E829_SRC` to the absolute path of the directory containing the three
supplemental Lean sources. Run the following with `sh`.

```sh
set -eu
: "${E829_SRC:?Set E829_SRC to the absolute path of the Lean source directory}"
E829_OUT=$(mktemp -d)

curl -qfsS -o "$E829_OUT/EnergyTarget.lean" -- \
  https://raw.githubusercontent.com/lean4human/L4H-20261228-053955-E829-PositiveSquareEnergyOfMaximalPlanarGraphs/7f5768313a0d8a009b00a2366af326ea7224cf5c/lean/targets/proposition/Target.lean
printf '%s  %s\n' \
  f6c86ffbd2d56abfa9d2fbe92de79709fd0dc6a0db67dbb0bedc48168f534529 \
  "$E829_OUT/EnergyTarget.lean" | LC_ALL=C shasum -a 256 -c

lake env lean --trust=0 -j1 -DwarningAsError=true --root="$E829_OUT" \
  -o "$E829_OUT/EnergyTarget.olean" "$E829_OUT/EnergyTarget.lean"
for E829_MODULE in ThreeHubEnergy ThreeHubMoments ThreeHubScalarObstruction; do
  LEAN_PATH="$E829_OUT" lake env lean --trust=0 -j1 -DwarningAsError=true \
    --root="$E829_SRC" -o "$E829_OUT/$E829_MODULE.olean" "$E829_SRC/$E829_MODULE.lean"
done
LEAN_PATH="$E829_OUT" lake env leanchecker -v \
  ThreeHubEnergy ThreeHubMoments ThreeHubScalarObstruction

cat > "$E829_OUT/AxiomAudit.lean" <<'LEAN'
import ThreeHubScalarObstruction
#print axioms ThreeHubEnergy.weighted_trial_le_energy
#print axioms ThreeHubEnergy.three_hub_strict
#print axioms ThreeHubEnergy.three_hub_scalar_trial_fails
#print axioms ThreeHubEnergy.three_chain_arithmetic
LEAN
LEAN_PATH="$E829_OUT" lake env lean --trust=0 -j1 -DwarningAsError=true \
  --root="$E829_OUT" "$E829_OUT/AxiomAudit.lean"
```

The two integer traces are certified by kernel reduction. Their evaluation
makes the strict compilation and kernel replay longer than a syntax check.

This original research attachment is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The admitted target retains its original terms.
