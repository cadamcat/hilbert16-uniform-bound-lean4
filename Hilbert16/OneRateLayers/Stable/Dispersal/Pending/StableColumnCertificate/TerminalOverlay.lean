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
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableTerminalRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-! # Terminal raw jets on a frame overlay -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Take the norm bound from stable_terminal_requestedRawJet_bound for Rq and replace it by
log(max 1 Kt). For each raw-domain point choose a retained room from hdom. Its full
ordinary range, hO's larger-room inclusion, and complexOrdinaryPart_input put the
input in the plan's larger room. locally_represented gives a representative and
the independent-jet identity at the point. Overlay labels and words are the plan's.
Source: `07-regular.tex:478–509`; `04-calculus.tex:90–158,245–313`. -/
theorem stable_terminal_logBound_on_overlay (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (Rq O : PacketRequest m n k b)
    (hO : (stableRequestPlan X C hC A word Rq).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (Ev : ∀ i, PacketEvaluation (stableCore X C hC A word)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hdom : ∀ i sign α z, z ∈ (Ev i).domain sign α →
      ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
        z ∈ ((T.test i).geometry.room sign' j).domain) :
    ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ i sign α, α.1 = Fin.last m →
      (stableRequestPlan X C hC A word Rq).working.RequestedMainLabel sign α →
      ∀ wd ∈ (stableRequestPlan X C hC A word Rq).working.derivatives,
      ∀ z, z ∈ (Ev i).domain sign α →
        logPlusNorm (((Ev i).raw sign α).jet wd z) ≤ Kt := by
  obtain ⟨Kt₀, -, hKt⟩ := stable_terminal_requestedRawJet_bound X C hC A word Rq
  refine ⟨Real.log (max 1 Kt₀), Real.log_nonneg (le_max_left _ _), ?_⟩
  intro i sign α hα hlab wd hwd z hz
  obtain ⟨_W, r, _hW, hzW, _htag, hrep⟩ := ((Ev i).raw sign α).locally_represented z hz
  obtain ⟨hdomz, hjet⟩ := hrep z ⟨hzW, hz⟩
  obtain ⟨sign', j, _, hroom⟩ := hdom i sign α z hz
  have hlarge : (T.test i).ordinary.value z ∈
      (stableRequestPlan X C hC A word Rq).working.ordinary.larger := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsub, -⟩ := hO
    exact hsub ((T.test i).room_ordinary_range hroom).2
  have hpart : complexOrdinaryPart
      (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).input z) =
      (T.test i).ordinary.value z := by
    funext l
    simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
    rfl
  have hbound := hKt sign α hα hlab wd hwd r _ hdomz (by rw [hpart]; exact hlarge)
  rw [hjet wd]
  unfold logPlusNorm
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl hbound)

end Hilbert16.OneRateLayers
