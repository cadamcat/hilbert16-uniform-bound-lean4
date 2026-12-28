import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallPreChartBase
/-!
# The terms of the separated recipe carried by a small-damping presentation

After the bin transition the small-damping presentation value of a charge `ν` is the free term (at `ν = 0`) plus the
charge argument times, for every clock power `l` below the cluster bound, the clock-power prefactor times the optimal
polynomial in `h` of degree `Q` of the slow-exponential series. Its terms are the terms of the separated recipe at slope
`0` with charge `ν`, clock power `l < mixedSmallClusterBound S ν`, slow-exponential index on the shifted lattice and
`h`-degree `e + s ≤ Q` (`s` the inverse shift).

Source: `08-mixed.tex:525–553,691–705,737–768,1166–1183,1366–1408`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- The selection of the terms of the word jet of the separated recipe at slope `0` that a small-damping presentation of
charge `ν` truncated at inverse-ratio degree `Q` carries: term `q` of the jet along a word of length `len` comes from the
recipe term numbered `q / 11 ^ len`; the free term is selected at charge zero, a residue term `(ν', B, l, e)` when
`ν' = ν`, `l` is below the cluster bound, `B` lies on the shifted slow-exponential lattice and `0 ≤ e + s ≤ Q`.
Source: `08-mixed.tex:525–553,691–705,737–768,1166–1183,1366–1408`. -/
def SmallRecipeJetSelected (S : MixedSpec) (ν : ℝ) (Q len q : ℕ) : Prop :=
  ∃ i : MixedSeparatedIndex S 0, mixedSeparatedNumbering S 0 i = q / 11 ^ len ∧
    match i with
    | none => ν = 0
    | some ⟨ν', B, l, e⟩ => ((ν' : ℝ) = ν) ∧ l < mixedSmallClusterBound S ν ∧
        0 ≤ e + (mixedSmallInverseShift S ν : ℤ) ∧ (e + (mixedSmallInverseShift S ν : ℤ)).toNat ≤ Q ∧
        ∃ m' : ℕ, B = mixedSmallSlopeIndex S ν m'

end Hilbert16.MixedLayers
