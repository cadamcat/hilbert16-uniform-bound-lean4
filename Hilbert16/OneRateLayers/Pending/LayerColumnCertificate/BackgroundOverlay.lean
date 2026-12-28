import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthDefect
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
/-! # Background jet bounds on the frame overlay -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private lemma overlayBackground_complexOrdinaryPart_input {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext j
  simp [complexOrdinaryPart, PacketTest.input]

private lemma overlayBackground_complexIndependentJet_zero {d : ℕ}
    (w : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) :
    complexIndependentJet w (fun _ : ComplexSpace d => (0 : ℂ)) x = 0 := by
  have h : complexIndependentJet w (0 : ComplexSpace d → ℂ) = 0 := by
    induction w with
    | nil => rfl
    | cons slot rest ih =>
      funext y
      rw [complexIndependentJet, ih]
      simp
  exact congrFun h x

private lemma overlayBackground_logPlusNorm_le {z : ℂ} {M : ℝ} (h : ‖z‖ ≤ M) :
    logPlusNorm z ≤ Real.log (max 1 M) := by
  show Real.log (max 1 ‖z‖) ≤ Real.log (max 1 M)
  have hp : 0 < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 : max 1 ‖z‖ ≤ max 1 M := max_le (le_max_left _ _) (h.trans (le_max_right _ _))
  exact Real.log_le_log hp h1

/-- Take M from layerRequestPlan_background_bounded and use max 0 M for norms,
then log(max 1 (max 0 M)) for Kb. For a room point, full_ordinary_range and hO
put its ordinary input in the working larger room and hence the chart domain.
Apply hE.background_jet. For background raws apply hE.backgroundRaw_jet:
flagBackgroundRaw has the background value if alpha=0, otherwise the zero
function. The latter has every complexIndependentJet zero by induction.
Source: `04-calculus.tex:95–100,154,198–202`. -/
theorem layer_overlayBackground_logJetBound (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (Rq O : PacketRequest m n k b)
    (hO : (layerRequestPlan X C hC A word Rq).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (seed Ev : ∀ i, PacketEvaluation (layerCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (Ev i)) :
    ∃ Kb : ℝ, 0 ≤ Kb ∧ ∀ i roomSign (j : Fin m) z,
      z ∈ ((T.test i).geometry.room roomSign j).domain →
      (∀ l wd, wd ∈ (layerRequestPlan X C hC A word Rq).working.derivatives →
        logPlusNorm (((Ev i).background roomSign j l).jet wd z) ≤ Kb) ∧
      (∀ sign (labelBand : Fin m) (α : Space labelBand.val) l wd,
        wd ∈ (layerRequestPlan X C hC A word Rq).working.derivatives →
        logPlusNorm (((Ev i).backgroundRaw l sign ⟨labelBand.castSucc, α⟩).jet wd z) ≤ Kb) := by
  obtain ⟨M, hM⟩ := layerRequestPlan_background_bounded X C hC A word Rq
  have hsub : O.ordinary.larger ⊆ (layerRequestPlan X C hC A word Rq).working.ordinary.larger := by
    rcases hO with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hL, _⟩
    exact hL
  refine ⟨Real.log (max 1 (max 0 M)), Real.log_nonneg (le_max_left _ _), ?_⟩
  intro i roomSign j z hz
  have hfull := (T.test i).room_ordinary_range hz
  have hwork : (T.test i).ordinary.value z ∈
      (layerRequestPlan X C hC A word Rq).working.ordinary.larger := hsub hfull.2
  have hp : z ∈ chartPreimage ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i)
      (layerChartExtension A).domain := by
    unfold chartPreimage
    exact ⟨hfull.1, layerRequestPlan_chart X C hC A word Rq hwork⟩
  constructor
  · intro l wd hwd
    rw [(hE i).background_jet roomSign j l wd z hp]
    apply overlayBackground_logPlusNorm_le
    refine (hM l wd hwd _ ?_).trans (le_max_right 0 M)
    rw [overlayBackground_complexOrdinaryPart_input]
    exact hwork
  · intro sign labelBand α l wd hwd
    rw [(hE i).backgroundRaw_jet l sign ⟨labelBand.castSucc, α⟩ wd z hp]
    by_cases hα : α = 0
    · subst hα
      have hval : (flagBackgroundRaw (layerChartExtension A) l
          ⟨labelBand.castSucc, (0 : Space labelBand.val)⟩).value none =
          fun x => (layerChartExtension A).background (complexOrdinaryPart x) l := by
        funext x
        exact FlagRawJet.flagBackgroundRaw_zero (E := layerChartExtension A) l
          labelBand.castSucc none x
      rw [hval]
      apply overlayBackground_logPlusNorm_le
      refine (hM l wd hwd _ ?_).trans (le_max_right 0 M)
      rw [overlayBackground_complexOrdinaryPart_input]
      exact hwork
    · have hval : (flagBackgroundRaw (layerChartExtension A) l ⟨labelBand.castSucc, α⟩).value none =
          fun _ => (0 : ℂ) := by
        funext x
        change (if α = 0 then (layerChartExtension A).background (complexOrdinaryPart x) l
          else 0) = 0
        simp [hα]
      rw [hval]
      apply overlayBackground_logPlusNorm_le
      rw [overlayBackground_complexIndependentJet_zero, norm_zero]
      exact le_max_left _ _

end Hilbert16.OneRateLayers
