import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChartDataRoomGerm
import Hilbert16.OneRateLayers.Pending.ChartDataRoomOpen
import Hilbert16.OneRateLayers.Pending.FlagChartExtensionExists
import Hilbert16.OneRateLayers.Pending.LayerChartDataExists
import Hilbert16.OneRateLayers.Pending.LayerValueWide
import Hilbert16.OneRateLayers.Pending.WideRoomOpen
/-!
# The chart data of the layer atlas and the weighted prefix functions on bidisks

The holomorphic chart backgrounds and ordinary data used by the layer atlas (restricted to a ball whose
quadrupled ball lies in the holomorphic domains), the layer presentation on the wide room, and the
polarized weighted prefix function. These definitions sit below the dispersal plan, so the bidisk
estimates of the weighted prefix functions and the smoothness of the prefix functions can be used by
the plan. Source: `07-regular.tex:449–526`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Holomorphic chart backgrounds of the flag chart, before restriction. -/
def layerBaseExtension (D : RealFlagCoordinates F n b) : FlagChartExtension D :=
  (nonempty_flagChartExtension D).some

/-- Holomorphic ordinary data of a layer flag map, before restriction. -/
def layerBaseChartData {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D) :
    LayerChartData A (layerBaseExtension D) :=
  (nonempty_layerChartData A _).some

/-- A radius `ρ` about the germ point whose quadrupled complex ordinary ball
lies in the domain of the unrestricted chart data. -/
def layerChartRadius {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D) : ℝ :=
  (Metric.isOpen_iff.mp (isOpen_layerChartData_ordinaryDomain (layerBaseChartData A)) _
    (germ_mem_layerChartData_ordinaryDomain (layerBaseChartData A))).choose / 4

theorem layerChartRadius_pos {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D) :
    0 < layerChartRadius A :=
  div_pos (Metric.isOpen_iff.mp (isOpen_layerChartData_ordinaryDomain (layerBaseChartData A)) _
    (germ_mem_layerChartData_ordinaryDomain (layerBaseChartData A))).choose_spec.1 four_pos

theorem ball_layerChartRadius {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D) :
    Metric.ball (complexify b) (4 * layerChartRadius A) ⊆ (layerBaseChartData A).ordinaryDomain := by
  have h := (Metric.isOpen_iff.mp (isOpen_layerChartData_ordinaryDomain (layerBaseChartData A)) _
    (germ_mem_layerChartData_ordinaryDomain (layerBaseChartData A))).choose_spec.2
  unfold layerChartRadius
  rwa [mul_div_cancel₀ _ (four_ne_zero)]

/-- The holomorphic chart backgrounds used by the layer atlas: restricted to
the complex ordinary ball of radius `ρ`, whose quadrupled ball lies in the
holomorphic domains, so that every holomorphic ordinary datum and each of its
derivatives is bounded on the restricted domain. -/
def layerChartExtension {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D) :
    FlagChartExtension D :=
  (layerBaseExtension D).restrict (layerChartRadius A) (layerChartRadius_pos A)

/-- The holomorphic ordinary data used by the layer atlas. -/
def layerChartData {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D) :
    LayerChartData A (layerChartExtension A) :=
  (layerBaseChartData A).restrict (layerChartRadius A) (layerChartRadius_pos A)

section

variable {C : LayerCertificate K S} {E : FlagChartExtension D}

/-- The layer presentation on the wide room `|Θ| < 1/2`: the same small
arguments, factors and value, so the same extractions, on a larger room. -/
def layerWidePresentation (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (κ d : ℕ) : FlagPresentation E :=
  { layerPresentation X C word Y κ d with
    room := layerWideRoom (B := B) Y
    room_open := isOpen_layerWideRoom Y
    analytic := analyticOnNhd_layerValue_wide X C word Y κ d }

theorem layerBoundedBox_mono {a i p a' i' p' : ℝ} (ha : a ≤ a') (hi : i ≤ i') (hp : p ≤ p')
    {w : LayerBoundedPoint S} (hw : w ∈ layerBoundedBox S a i p) : w ∈ layerBoundedBox S a' i' p' :=
  ⟨hw.1.trans_le ha, hw.2.1.trans_le ha, hw.2.2.1.trans_le hi, hw.2.2.2.trans_le hp⟩

theorem LayerChartData.mem_restrict_ordinaryDomain {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) (ρ : ℝ) (hρ : 0 < ρ) {w : ComplexSpace n} (hw : w ∈ Y.ordinaryDomain)
    (hb : w ∈ Metric.ball (complexify b) ρ) : w ∈ (Y.restrict ρ hρ).ordinaryDomain :=
  ⟨⟨⟨hw.1.1, hb⟩, hw.1.2⟩, hw.2⟩

/-- The polarized weighted prefix function: the inverse-clock series of the
extractions weighted by the holomorphic step at `p_κ A₀ (Z_i(x) conj (Z_i (conj y)))^{1/2}`,
a holomorphic function of `(x, y)` near the diagonal whose restriction to
`y = conj x` is the weighted prefix function. -/
def layerPolarizedPrefix (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (pr : ComplexSpace (n + k) × ComplexSpace (n + k)) : ℂ :=
  ∑' d : ℕ, analyticStepC ((layerProportion X C word (layerCharge A α) : ℂ) *
      ((layerLeadCoeff A : ℂ) * (flagScales (layerChartExtension A) pr.1 (layerLeadNode A) *
        star (flagScales (layerChartExtension A) (star pr.2) (layerLeadNode A))) ^ (1 / 2 : ℂ)) - d) *
    (layerPresentation X C word (layerChartData A) (layerCharge A α) d).extract j hj α pr.1

end

end Hilbert16.OneRateLayers
