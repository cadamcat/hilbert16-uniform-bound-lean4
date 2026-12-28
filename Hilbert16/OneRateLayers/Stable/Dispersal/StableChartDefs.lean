import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagChartExtensionExists
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.ChartRestriction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ChartDataRoomGerm
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ChartDataRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableChartDataExists
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableValueWide
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WideRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The chart data of the stable atlas and the weighted prefix functions on bidisks

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.

The holomorphic chart backgrounds and ordinary data used by the stable atlas (restricted to a ball whose
quadrupled ball lies in the holomorphic domains), the stable presentation on the wide room, and the
polarized weighted prefix function. These definitions sit below the dispersal plan, so the bidisk
estimates of the weighted prefix functions and the smoothness of the prefix functions can be used by
the plan. Source: `07-regular.tex:449–526`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Holomorphic chart backgrounds of the flag chart, before restriction. -/
def stableBaseExtension (D : RealFlagCoordinates F n b) : FlagChartExtension D :=
  (nonempty_flagChartExtension D).some

/-- Holomorphic ordinary data of a stable flag map, before restriction. -/
def stableBaseChartData {C : StableCertificate K S} (A : PrimitiveFlagMap (.stable S C) D) :
    StableChartData A (stableBaseExtension D) :=
  (nonempty_stableChartData A _).some

/-- A radius `ρ` about the germ point whose quadrupled complex ordinary ball
lies in the domain of the unrestricted chart data. -/
def stableChartRadius {C : StableCertificate K S} (A : PrimitiveFlagMap (.stable S C) D) : ℝ :=
  (Metric.isOpen_iff.mp (isOpen_stableChartData_ordinaryDomain (stableBaseChartData A)) _
    (germ_mem_stableChartData_ordinaryDomain (stableBaseChartData A))).choose / 4

theorem stableChartRadius_pos {C : StableCertificate K S} (A : PrimitiveFlagMap (.stable S C) D) :
    0 < stableChartRadius A :=
  div_pos (Metric.isOpen_iff.mp (isOpen_stableChartData_ordinaryDomain (stableBaseChartData A)) _
    (germ_mem_stableChartData_ordinaryDomain (stableBaseChartData A))).choose_spec.1 four_pos

theorem ball_stableChartRadius {C : StableCertificate K S} (A : PrimitiveFlagMap (.stable S C) D) :
    Metric.ball (complexify b) (4 * stableChartRadius A) ⊆ (stableBaseChartData A).ordinaryDomain := by
  have h := (Metric.isOpen_iff.mp (isOpen_stableChartData_ordinaryDomain (stableBaseChartData A)) _
    (germ_mem_stableChartData_ordinaryDomain (stableBaseChartData A))).choose_spec.2
  unfold stableChartRadius
  rwa [mul_div_cancel₀ _ (four_ne_zero)]

/-- The holomorphic chart backgrounds used by the stable atlas: restricted to
the complex ordinary ball of radius `ρ`, whose quadrupled ball lies in the
holomorphic domains, so that every holomorphic ordinary datum and each of its
derivatives is bounded on the restricted domain. -/
def stableChartExtension {C : StableCertificate K S} (A : PrimitiveFlagMap (.stable S C) D) :
    FlagChartExtension D :=
  (stableBaseExtension D).restrict (stableChartRadius A) (stableChartRadius_pos A)

/-- The holomorphic ordinary data used by the stable atlas. -/
def stableChartData {C : StableCertificate K S} (A : PrimitiveFlagMap (.stable S C) D) :
    StableChartData A (stableChartExtension A) :=
  (stableBaseChartData A).restrict (stableChartRadius A) (stableChartRadius_pos A)

section

variable {C : StableCertificate K S} {E : FlagChartExtension D}

/-- The stable presentation on the wide room `|Θ| < 1/2`: the same small
arguments, factors and value, so the same extractions, on a larger room. -/
def stableWidePresentation (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (κ d : ℕ) : FlagPresentation E :=
  { stablePresentation X C word Y κ d with
    room := stableWideRoom (B := B) Y
    room_open := isOpen_stableWideRoom Y
    analytic := analyticOnNhd_stableValue_wide X C word Y κ d }

theorem stableBoundedBox_mono {i p i' p' : ℝ} (hi : i ≤ i') (hp : p ≤ p')
    {w : StableBoundedPoint S} (hw : w ∈ stableBoundedBox S i p) : w ∈ stableBoundedBox S i' p' :=
  ⟨hw.1.trans_le hi, hw.2.trans_le hp⟩

theorem StableChartData.mem_restrict_ordinaryDomain {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (ρ : ℝ) (hρ : 0 < ρ) {w : ComplexSpace n} (hw : w ∈ Y.ordinaryDomain)
    (hb : w ∈ Metric.ball (complexify b) ρ) : w ∈ (Y.restrict ρ hρ).ordinaryDomain :=
  ⟨⟨⟨hw.1.1, hb⟩, hw.1.2⟩, hw.2⟩

/-- The polarized weighted prefix function: the inverse-clock series of the
extractions weighted by the holomorphic step at `p_κ A₀ (Z_i(x) conj (Z_i (conj y)))^{1/2}`,
a holomorphic function of `(x, y)` near the diagonal whose restriction to
`y = conj x` is the weighted prefix function. -/
def stablePolarizedPrefix (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (pr : ComplexSpace (n + k) × ComplexSpace (n + k)) : ℂ :=
  ∑' d : ℕ, analyticStepC ((stableProportion X C word (stableCharge A α) : ℂ) *
      ((stableLeadCoeff A : ℂ) * (flagScales (stableChartExtension A) pr.1 (stableLeadNode A) *
        star (flagScales (stableChartExtension A) (star pr.2) (stableLeadNode A))) ^ (1 / 2 : ℂ)) - d) *
    (stablePresentation X C word (stableChartData A) (stableCharge A α) d).extract j hj α pr.1

end

end Hilbert16.OneRateLayers
