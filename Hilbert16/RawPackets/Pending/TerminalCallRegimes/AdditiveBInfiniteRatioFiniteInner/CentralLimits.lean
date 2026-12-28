import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceKernel
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Compact limits of the actual central arguments

The half numerical bounds retain strict room after selecting all bounded
arguments together, including the finite inner clock.
Source: 10-terminal.tex:973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.PowerAnnuli
open scoped Topology

/-- Compact selection preserves the same source kernel and its independent
amplitude, state and parameter room. The central inner limit exceeds one. -/
theorem ResidualSourceKernel.subsequence_room {S : AdditiveBSpec}
    (Q : ResidualSourceKernel S) (z : ℕ → Space (bDim S)) (B : ℝ)
    (hbounded : ∀ᶠ n in atTop, CentralInterior Q (z n) ∧
      (Q.certificate.layout (z n)).1 ≤ B)
    (hgap : Tendsto (fun n => (Q.certificate.layout (z n)).2.1 -
      4 * (Q.certificate.layout (z n)).1) atTop atTop)
    (hratio : Tendsto (fun n => (Q.certificate.layout (z n)).2.1 /
      (Q.certificate.layout (z n)).1) atTop atTop) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Nonempty (LargeTerminalCallRoom Q.call (fun n => z (σ n))) := by
  let L := Q.certificate.layout
  let A := Icc (Q.certificate.threshold + 2) B ×ˢ
    (Icc (-Q.certificate.amplitude / 2) (Q.certificate.amplitude / 2) ×ˢ
      (Metric.closedBall (0 : Space S.slow.count) (Q.certificate.amplitude / 2) ×ˢ
        (Metric.closedBall (0 : Space S.left.count) (Q.certificate.amplitude / 2) ×ˢ
          (Metric.closedBall (0 : Space S.right.count) (Q.certificate.amplitude / 2) ×ˢ
            (Icc (S.stateCenter - Q.certificate.inputRadius / 2)
              (S.stateCenter + Q.certificate.inputRadius / 2) ×ˢ
              Metric.closedBall S.parameterCenter (Q.certificate.parameterSlack / 2))))))
  have hA : IsCompact A := isCompact_Icc.prod (isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))))))
  let f := fun n => ((L (z n)).1, (L (z n)).2.2)
  have hf : ∀ᶠ n in atTop, f n ∈ A := by
    filter_upwards [hbounded] with n hn
    have hi := hn.1
    change Q.certificate.threshold + 2 < (L (z n)).1 ∧ 4 * (L (z n)).1 < (L (z n)).2.1 ∧
      |(L (z n)).2.2.1| < Q.certificate.amplitude / 2 ∧
      ‖(L (z n)).2.2.2.1‖ < Q.certificate.amplitude / 2 ∧
      ‖(L (z n)).2.2.2.2.1‖ < Q.certificate.amplitude / 2 ∧
      ‖(L (z n)).2.2.2.2.2.1‖ < Q.certificate.amplitude / 2 ∧
      |(L (z n)).2.2.2.2.2.2.1 - S.stateCenter| < Q.certificate.inputRadius / 2 ∧
      ‖(L (z n)).2.2.2.2.2.2.2 - S.parameterCenter‖ < Q.certificate.parameterSlack / 2 at hi
    dsimp only [f]
    refine ⟨⟨hi.1.le, hn.2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := abs_le.mp hi.2.2.1.le
      exact ⟨by linarith only [h.1], h.2⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hi.2.2.2.1.le
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hi.2.2.2.2.1.le
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hi.2.2.2.2.2.1.le
    · have h := abs_le.mp hi.2.2.2.2.2.2.1.le
      exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
    · simpa only [Metric.mem_closedBall, dist_eq_norm] using hi.2.2.2.2.2.2.2.le
  obtain ⟨p, hp, σ, hσ, hconv⟩ := hA.tendsto_subseq' hf.frequently
  let c := L.symm (0, 0, p.2)
  have hord : Tendsto (fun n => Q.primitive.model.withoutClocks (z (σ n))) atTop (𝓝 c) :=
    (L.symm.continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hconv.snd_nhds))
  have hc : let (_, _, δ, χ, e, d, v, η) := L c
      |δ| < Q.certificate.amplitude ∧ ‖χ‖ < Q.certificate.amplitude ∧
      ‖e‖ < Q.certificate.amplitude ∧ ‖d‖ < Q.certificate.amplitude ∧
      |v - S.stateCenter| < Q.certificate.inputRadius ∧
      ‖η - S.parameterCenter‖ < Q.certificate.parameterSlack := by
    dsimp only [c]
    rw [L.apply_symm_apply]
    have hδ : |p.2.1| ≤ Q.certificate.amplitude / 2 :=
      abs_le.mpr ⟨by linarith only [hp.2.1.1], hp.2.1.2⟩
    have hχ : ‖p.2.2.1‖ ≤ Q.certificate.amplitude / 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hp.2.2.1
    have he : ‖p.2.2.2.1‖ ≤ Q.certificate.amplitude / 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hp.2.2.2.1
    have hd : ‖p.2.2.2.2.1‖ ≤ Q.certificate.amplitude / 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hp.2.2.2.2.1
    have hv : |p.2.2.2.2.2.1 - S.stateCenter| ≤ Q.certificate.inputRadius / 2 :=
      abs_le.mpr ⟨by linarith only [hp.2.2.2.2.2.1.1],
        by linarith only [hp.2.2.2.2.2.1.2]⟩
    have hη : ‖p.2.2.2.2.2.2 - S.parameterCenter‖ ≤ Q.certificate.parameterSlack / 2 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hp.2.2.2.2.2.2
    exact ⟨hδ.trans_lt (half_lt_self Q.certificate.amplitude_positive),
      hχ.trans_lt (half_lt_self Q.certificate.amplitude_positive),
      he.trans_lt (half_lt_self Q.certificate.amplitude_positive),
      hd.trans_lt (half_lt_self Q.certificate.amplitude_positive),
      hv.trans_lt (half_lt_self Q.certificate.inputRadius_positive),
      hη.trans_lt (half_lt_self Q.certificate.parameterSlack_positive)⟩
  refine ⟨σ, hσ, Q.independent_room _ c p.1 hord hconv.fst_nhds ?_
    (hgap.comp hσ.tendsto_atTop) (hratio.comp hσ.tendsto_atTop) hc⟩
  linarith only [hp.1.1]

end Hilbert16.RawPackets.AdditiveBActionNormalization
