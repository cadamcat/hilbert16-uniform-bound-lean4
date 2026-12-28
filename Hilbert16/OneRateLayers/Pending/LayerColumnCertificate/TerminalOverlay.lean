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
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerTerminalRawJet
/-! # Terminal raw jets on a frame overlay -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The ordinary part of a packet input is the ordinary value of the packet test. -/
private lemma overlay_complexOrdinaryPart_input {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext j
  simp [complexOrdinaryPart, PacketTest.input]

/-- Take the norm bound from layer_terminal_requestedRawJet_bound for Rq and replace it by
log(max 1 Kt). For each raw-domain point choose a retained room from hdom. Its full
ordinary range, hO's larger-room inclusion, and complexOrdinaryPart_input put the
input in the plan's larger room. locally_represented gives a representative and
the independent-jet identity at the point. Overlay labels and words are the plan's.
Source: `07-regular.tex:478–509`; `04-calculus.tex:90–158,245–313`. -/
theorem layer_terminal_logBound_on_overlay (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (Rq O : PacketRequest m n k b)
    (hO : (layerRequestPlan X C hC A word Rq).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (Ev : ∀ i, PacketEvaluation (layerCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hdom : ∀ i sign α z, z ∈ (Ev i).domain sign α →
      ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
        z ∈ ((T.test i).geometry.room sign' j).domain) :
    ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ i sign α, α.1 = Fin.last m →
      (layerRequestPlan X C hC A word Rq).working.RequestedMainLabel sign α →
      ∀ wd ∈ (layerRequestPlan X C hC A word Rq).working.derivatives,
      ∀ z, z ∈ (Ev i).domain sign α →
        logPlusNorm (((Ev i).raw sign α).jet wd z) ≤ Kt := by
  obtain ⟨Kt₀, -, hbound⟩ := layer_terminal_requestedRawJet_bound X C hC A word Rq
  refine ⟨Real.log (max 1 Kt₀), Real.log_nonneg (le_max_left 1 Kt₀), ?_⟩
  -- The overlay's larger ordinary room lies in the plan's larger room.
  have hlarge : O.ordinary.larger ⊆ (layerRequestPlan X C hC A word Rq).working.ordinary.larger := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := id hO
    exact h
  intro i sign α hα hlab wd hwd z hz
  obtain ⟨sign', j, _, hroom⟩ := hdom i sign α z hz
  obtain ⟨W, r, _, hzW, _, hloc⟩ := ((Ev i).raw sign α).locally_represented z hz
  obtain ⟨hin, hjetz⟩ := hloc z ⟨hzW, hz⟩
  have hord : complexOrdinaryPart
      (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).input z) ∈
      (layerRequestPlan X C hC A word Rq).working.ordinary.larger := by
    have hval : complexOrdinaryPart
        (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).input z) =
        (T.test i).ordinary.value z :=
      overlay_complexOrdinaryPart_input (T.test i) z
    rw [hval]
    exact hlarge ((T.test i).room_ordinary_range hroom).2
  have hnorm := hbound sign α hα hlab wd hwd r _ hin hord
  unfold logPlusNorm
  rw [hjetz wd]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le (le_max_left _ _) (hnorm.trans (le_max_right _ _)))

end Hilbert16.OneRateLayers
