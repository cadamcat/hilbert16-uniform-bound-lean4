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
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.WholeRoomRawBounds
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
/-! # Whole-room raw bounds for the fixed source request -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart.SourceFactory

/-- The identity frame overlay gives the whole-room nonterminal estimate on the working plan.
Its entering allowance is needed only below the side outside the fringe. -/
theorem nonterminal_raw_bound (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R).working ι)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (seed E : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E i)) :
    ∃ (Kr : ℝ) (Hr : RateThreshold m), 0 ≤ Kr ∧
      (∀ e ∈ Hr.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ sign (j : Fin m) (α : Space j.val),
        (X.plan array R).working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        ∀ i z (V : ℝ), 0 ≤ V → z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E i).domain sign ⟨j.castSucc, α⟩ → Hr.Ready (T.test i).path z.re →
          (∀ l, j ≤ l → |(((T.test i).geometry.determination sign j).scale l z).re| +
            logPlusNorm (((T.test i).geometry.determination sign j).scale l z) ≤ V) →
          (z ∈ ((T.test i).geometry.room sign j).belowSide →
            z ∉ ((T.test i).geometry.room sign j).fringe →
            (T.test i).path.enteringExceptional j ≤ V) →
          ∀ wd ∈ (X.plan array R).working.derivatives,
            logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet wd z) ≤ Kr * V + Kr := by
  have h' := PacketRequest.frameOverlay_refines_right
    (PacketRequest.refines_refl (X.plan array R).working)
  obtain ⟨Kr, Hr, hKr, hHr, hb⟩ := X.overlay_nonterminal_rawBounds array
    (PacketRequest.refines_refl _) T hrooms (fun i => (seed i).weaken h') (fun i => (E i).weaken h')
    (fun i => ⟨(hE i).lift, (hE i).domain, (hE i).raw_jet, (hE i).background_jet,
      (hE i).backgroundRaw_domain, (hE i).backgroundRaw_jet, (hE i).cutoff_domain,
      (hE i).cutoff_jet, (hE i).cutoff_overlap⟩)
  refine ⟨Kr, Hr, hKr, hHr, ?_⟩
  intro sign j α hlabel i z V hV hz hadmit hready hscale henter wd hwd
  have hroom : ((T.test i).weaken h').geometry.room sign j = (T.test i).geometry.room sign j :=
    (T.test i).weaken_room_of_backstep h' rfl sign j
  exact hb sign j α hlabel i z V hV (by rw [← hroom] at hz; exact hz) hadmit hready hscale
    (fun h₁ h₂ => henter (by rw [← hroom]; exact h₁) (by rw [← hroom]; exact h₂)) wd hwd

end MixedWeightedChart.SourceFactory

end Hilbert16.MixedLayers
