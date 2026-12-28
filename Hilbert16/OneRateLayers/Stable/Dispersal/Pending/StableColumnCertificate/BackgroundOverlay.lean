import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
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
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-! # Background jet bounds on the frame overlay -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A value of norm at most `M₀` has logarithmic norm at most `log (max 1 M₀)`. -/
private lemma overlay_logPlusNorm_le {w : ℂ} {M₀ : ℝ} (h : ‖w‖ ≤ M₀) :
    logPlusNorm w ≤ Real.log (max 1 M₀) := by
  change Real.log (max 1 ‖w‖) ≤ Real.log (max 1 M₀)
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le (le_max_left _ _) (h.trans (le_max_right _ _)))

/-- The ordinary part of the independent point of a test is the ordinary value. -/
private lemma overlay_complexOrdinaryPart_input {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext j
  simp [complexOrdinaryPart, PacketTest.input]

/-- Independent jets of the zero function vanish. -/
private lemma overlay_complexIndependentJet_zero {d : ℕ} (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w (fun _ : ComplexSpace d => (0 : ℂ)) = 0 := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨j, b⟩ := s
    rw [complexIndependentJet, ih]
    funext x
    change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
    rw [fderiv_const_apply]
    rfl

/-- Take M from stableRequestPlan_background_bounded and use max 0 M for norms,
then log(max 1 (max 0 M)) for Kb. For a room point, full_ordinary_range and hO
put its ordinary input in the working larger room and hence the chart domain.
Apply hE.background_jet. For background raws apply hE.backgroundRaw_jet:
flagBackgroundRaw has the background value if alpha=0, otherwise the zero
function. The latter has every complexIndependentJet zero by induction.
Source: `04-calculus.tex:95–100,154,198–202`. -/
theorem stable_overlayBackground_logJetBound (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (Rq O : PacketRequest m n k b)
    (hO : (stableRequestPlan X C hC A word Rq).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (seed Ev : ∀ i, PacketEvaluation (stableCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (Ev i)) :
    ∃ Kb : ℝ, 0 ≤ Kb ∧ ∀ i roomSign (j : Fin m) z,
      z ∈ ((T.test i).geometry.room roomSign j).domain →
      (∀ l wd, wd ∈ (stableRequestPlan X C hC A word Rq).working.derivatives →
        logPlusNorm (((Ev i).background roomSign j l).jet wd z) ≤ Kb) ∧
      (∀ sign (labelBand : Fin m) (α : Space labelBand.val) l wd,
        wd ∈ (stableRequestPlan X C hC A word Rq).working.derivatives →
        logPlusNorm (((Ev i).backgroundRaw l sign ⟨labelBand.castSucc, α⟩).jet wd z) ≤ Kb) := by
  classical
  obtain ⟨M, hM⟩ := stableRequestPlan_background_bounded X C hC A word Rq
  have hOl : O.ordinary.larger ⊆ (stableRequestPlan X C hC A word Rq).working.ordinary.larger := by
    rcases hO with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hg, _⟩
    exact hg
  refine ⟨Real.log (max 1 (max 0 M)), Real.log_nonneg (le_max_left _ _), ?_⟩
  intro i roomSign j z hz
  have hfull := (T.test i).room_ordinary_range hz
  have hpre : z ∈ chartPreimage ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i)
      (stableChartExtension A).domain :=
    ⟨hfull.1, stableRequestPlan_chart X C hC A word Rq (hOl hfull.2)⟩
  have hx : complexOrdinaryPart ((T.test i).input z) ∈
      (stableRequestPlan X C hC A word Rq).working.ordinary.larger := by
    rw [overlay_complexOrdinaryPart_input]
    exact hOl hfull.2
  have hMz : ∀ (wd : List (ComplexDerivativeSlot (n + k))) (l : Fin m),
      wd ∈ (stableRequestPlan X C hC A word Rq).working.derivatives →
      ‖complexIndependentJet wd
        (fun y => (stableChartExtension A).background (complexOrdinaryPart y) l)
        ((T.test i).input z)‖ ≤ max 0 M := fun wd l hwd =>
    (hM l wd hwd _ hx).trans (le_max_right 0 M)
  refine ⟨?_, ?_⟩
  · intro l wd hwd
    rw [(hE i).background_jet roomSign j l wd z hpre]
    exact overlay_logPlusNorm_le (hMz wd l hwd)
  · intro sign labelBand α l wd hwd
    rw [(hE i).backgroundRaw_jet l sign ⟨labelBand.castSucc, α⟩ wd z hpre]
    by_cases hα : α = 0
    · subst hα
      have hval : (flagBackgroundRaw (stableChartExtension A) l
          ⟨labelBand.castSucc, (0 : Space labelBand.val)⟩).value none =
          fun y => (stableChartExtension A).background (complexOrdinaryPart y) l :=
        funext fun y => FlagRawJet.flagBackgroundRaw_zero (E := stableChartExtension A)
          l labelBand.castSucc none y
      rw [hval]
      exact overlay_logPlusNorm_le (hMz wd l hwd)
    · have hval : (flagBackgroundRaw (stableChartExtension A) l ⟨labelBand.castSucc, α⟩).value none =
          fun _ => (0 : ℂ) := by
        funext y
        change (if α = 0 then (stableChartExtension A).background (complexOrdinaryPart y) l
          else 0) = 0
        simp [hα]
      rw [hval, overlay_complexIndependentJet_zero, Pi.zero_apply]
      exact overlay_logPlusNorm_le (by rw [norm_zero]; exact le_max_left _ _)

end Hilbert16.OneRateLayers
