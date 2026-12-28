import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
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
import Hilbert16.MixedLayers.Weighted.Pending.TerminalRawJet
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
/-! # Terminal logarithmic losses at room points -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart.SourceFactory

/-- The spatial terminal bound is uniform over the family at every room point in a requested
terminal loss domain. Source: `08-mixed.tex:1240–1246`. -/
theorem terminal_loss_bound (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (harray : array = X.array) (R : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R).working ι)
    (E : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i)) :
    ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ i sign (j : Fin m) z,
      z ∈ ((T.test i).geometry.room sign j).domain →
      ∀ sign' (α : PacketLabel m), α.1 = Fin.last m →
      (X.plan array R).working.RequestedMainLabel sign' α →
      ∀ wd ∈ (X.plan array R).working.derivatives, z ∈ (E i).lossDomain sign' α →
        logPlusNorm (((E i).raw sign' α).jet wd z) ≤ Kt := by
  obtain ⟨Kt₀, hKt₀, hterm⟩ := X.terminal_rawJet_bound array harray R
  refine ⟨Real.log (max 1 Kt₀), Real.log_nonneg (le_max_left 1 Kt₀), ?_⟩
  intro i sign j z hz sign' α hlast hα wd hwd hz_loss
  have hd : z ∈ (E i).domain sign' α :=
    PacketEvaluation.mem_domain_of_mem_lossDomain (by simp [hlast]) hz_loss
  obtain ⟨U, r, _, hzU, _, hloc⟩ := ((E i).raw sign' α).locally_represented z hd
  have hjet : ((E i).raw sign' α).jet wd z =
      complexIndependentJet wd (((X.jet array).raw sign' α).value r)
        ((T.test i).input z) := (hloc z ⟨hzU, hd⟩).2 wd
  have hord : complexOrdinaryPart ((T.test i).input z) ∈
      (X.plan array R).working.ordinary.larger := by
    have heq : complexOrdinaryPart ((T.test i).input z) = (T.test i).ordinary.value z := by
      funext l
      simp [complexOrdinaryPart, PacketTest.input]
    rw [heq]
    exact ((T.test i).room_ordinary_range hz).2
  have hnorm : ‖((E i).raw sign' α).jet wd z‖ ≤ Kt₀ := by
    rw [hjet]
    exact hterm sign' α hlast hα wd hwd r ((T.test i).input z)
      (hloc z ⟨hzU, hd⟩).1 hord
  unfold logPlusNorm
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left 1 _))
    (max_le (le_max_left 1 Kt₀) (hnorm.trans (le_max_right 1 Kt₀)))

#print axioms terminal_loss_bound

end MixedWeightedChart.SourceFactory

end Hilbert16.MixedLayers
