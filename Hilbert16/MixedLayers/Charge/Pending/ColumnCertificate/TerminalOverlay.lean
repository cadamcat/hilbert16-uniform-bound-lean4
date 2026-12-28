import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.TerminalRawJet
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.OneRateLayers.FlagChart
/-! # Terminal jet bounds on retained frame overlays -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private lemma terminalOverlay_ordinaryPart_input {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext j
  simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]

private lemma terminalOverlay_logPlusNorm_of_norm_le {z : ℂ} {K : ℝ} (h : ‖z‖ ≤ K) :
    logPlusNorm z ≤ Real.log (max (1 : ℝ) K) := by
  have hmax : max (1 : ℝ) ‖z‖ ≤ max (1 : ℝ) K :=
    max_le (le_max_left _ _) (h.trans (le_max_right _ _))
  have hpos : 0 < max (1 : ℝ) ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc
    logPlusNorm z = Real.log (max (1 : ℝ) ‖z‖) := rfl
    _ ≤ Real.log (max (1 : ℝ) K) := Real.log_le_log hpos hmax

/-- Transfer the terminal representative bound to an evaluation on a retained overlay.
Use `X.terminal_requested_rawJet_bound array harray R` and take `log (max 1 Kt)`.
The overlay labels and derivatives are the working request's; `hdom` puts the point
in a room, whose ordinary range lies in `O.ordinary.larger`, hence in the working
larger room by `hO`. At the point use `(Ev i).raw.locally_represented` to obtain
the representative and its jet identity. Apply the representative bound and
monotonicity of `Real.log` to `max 1 ‖jet‖ ≤ max 1 Kt`.
Source: `08-mixed.tex:1240–1246,1381–1405`; `04-calculus.tex:90–158`. -/
theorem MixedChargeChart.terminal_requested_logBound_on_overlay (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (harray : array = X.array)
    (R O : PacketRequest m n k b) (hO : (X.plan array R).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hdom : ∀ i sign α z, z ∈ (Ev i).domain sign α →
      ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
        z ∈ ((T.test i).geometry.room sign' j).domain) :
    ∃ Kt : ℝ, ∀ i sign α, α.1 = Fin.last m →
      ((X.plan array R).working.frameOverlay O).RequestedMainLabel sign α →
      ∀ w ∈ ((X.plan array R).working.frameOverlay O).derivatives,
      ∀ z, z ∈ (Ev i).domain sign α →
        logPlusNorm (((Ev i).raw sign α).jet w z) ≤ Kt := by
  obtain ⟨Kraw, _, hraw⟩ := X.terminal_requested_rawJet_bound array harray R
  refine ⟨Real.log (max (1 : ℝ) Kraw), ?_⟩
  intro i sign α hlast hlabel w hw z hz
  have hlarge : O.ordinary.larger ⊆ (X.plan array R).working.ordinary.larger :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨sign', j, _, hzroom⟩ := hdom i sign α z hz
  let href : ((X.plan array R).working.frameOverlay O).Refines O :=
    PacketRequest.frameOverlay_refines_right hO
  let Te := (T.weaken href rfl).test i
  obtain ⟨_, r, _, hzW, _, hloc⟩ := ((Ev i).raw sign α).locally_represented z hz
  have hpoint := hloc z ⟨hzW, hz⟩
  have hord : complexOrdinaryPart (Te.input z) ∈ (X.plan array R).working.ordinary.larger := by
    have hval : complexOrdinaryPart (Te.input z) = (T.test i).ordinary.value z := by
      rw [show Te.input = (T.test i).input from PacketTest.weaken_input (T.test i) href]
      exact terminalOverlay_ordinaryPart_input (T.test i) z
    rw [hval]
    exact hlarge ((T.test i).room_ordinary_range hzroom).2
  have hnorm : ‖((Ev i).raw sign α).jet w z‖ ≤ Kraw := by
    rw [hpoint.2 w]
    exact hraw sign α hlast hlabel w hw r (Te.input z) hpoint.1 hord
  exact terminalOverlay_logPlusNorm_of_norm_le hnorm

/-- Transfer the terminal representative bound for listed labels. -/
theorem MixedChargeChart.terminal_logBound_on_overlay (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (harray : array = X.array)
    (R O : PacketRequest m n k b) (hO : (X.plan array R).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hdom : ∀ i sign α z, z ∈ (Ev i).domain sign α →
      ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
        z ∈ ((T.test i).geometry.room sign' j).domain) :
    ∃ Kt : ℝ, ∀ i sign α, α.1 = Fin.last m →
      (sign, α) ∈ ((X.plan array R).working.frameOverlay O).labels →
      ∀ w ∈ ((X.plan array R).working.frameOverlay O).derivatives,
      ∀ z, z ∈ (Ev i).domain sign α →
        logPlusNorm (((Ev i).raw sign α).jet w z) ≤ Kt := by
  obtain ⟨K, bound⟩ := X.terminal_requested_logBound_on_overlay array harray R O hO T Ev hdom
  exact ⟨K, fun i sign label terminal listed => bound i sign label terminal (Or.inl listed)⟩

#print axioms MixedChargeChart.terminal_requested_logBound_on_overlay

end Hilbert16.MixedLayers
