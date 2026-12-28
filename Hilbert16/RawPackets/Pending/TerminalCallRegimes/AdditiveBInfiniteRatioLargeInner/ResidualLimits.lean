import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ResidualRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceKernel
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Compact ordinary selection in a fixed residual source room

The original half-amplitude budget gives strict limits of the action and
full signed slow coordinates. Every other nonclock limit and both large
clock alternatives survive the same compact subsequence.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.PowerAnnuli
open scoped Topology

/-- Bounded independent action and signed slow coordinates select strict
ordinary room at the same numerical source kernel and library. -/
theorem LargeInnerResidualSourceKernel.subsequence_room {S : AdditiveBSpec}
    (Q : LargeInnerResidualSourceKernel S) (z : ℕ → Space (bDim S))
    (hclock : Tendsto (fun n => (Q.certificate.layout (z n)).1) atTop atTop)
    (hratio : Tendsto (fun n => (Q.certificate.layout (z n)).2.1 /
      (Q.certificate.layout (z n)).1) atTop atTop)
    (he : Tendsto (fun n => (Q.certificate.layout (z n)).2.2.2.2.1) atTop (𝓝 0))
    (hd : Tendsto (fun n => (Q.certificate.layout (z n)).2.2.2.2.2.1) atTop (𝓝 0))
    (hv : Tendsto (fun n => (Q.certificate.layout (z n)).2.2.2.2.2.2.1)
      atTop (𝓝 S.stateCenter))
    (hη : Tendsto (fun n => (Q.certificate.layout (z n)).2.2.2.2.2.2.2)
      atTop (𝓝 S.parameterCenter))
    (hbounded : ∀ᶠ n in atTop,
      |(Q.certificate.layout (z n)).2.2.1| ≤ Q.room.amp / 2 ∧
      ‖(Q.certificate.layout (z n)).2.2.2.1‖ ≤ Q.room.amp / 2) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Nonempty (LargeTerminalCallRoom Q.call (fun n => z (σ n))) := by
  let L := Q.certificate.layout
  let f := fun n => ((L (z n)).2.2.1, (L (z n)).2.2.2.1)
  let A := Icc (-Q.room.amp / 2) (Q.room.amp / 2) ×ˢ
    Metric.closedBall (0 : Space S.slow.count) (Q.room.amp / 2)
  have hA : IsCompact A := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hf : ∀ᶠ n in atTop, f n ∈ A := by
    filter_upwards [hbounded] with n hn
    have hh := abs_le.mp hn.1
    refine ⟨⟨by linarith only [hh.1], hh.2⟩, ?_⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hn.2
  obtain ⟨p, hp, σ, hσ, hconv⟩ := hA.tendsto_subseq' hf.frequently
  have hpδ : |p.1| ≤ Q.room.amp / 2 :=
    abs_le.mpr ⟨by linarith only [hp.1.1], hp.1.2⟩
  have hpχ : ‖p.2‖ ≤ Q.room.amp / 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hp.2
  refine ⟨σ, hσ, Q.independent_room (fun n => z (σ n)) p.1 p.2
    (hclock.comp hσ.tendsto_atTop) (hratio.comp hσ.tendsto_atTop)
    hconv.fst_nhds hconv.snd_nhds (he.comp hσ.tendsto_atTop)
    (hd.comp hσ.tendsto_atTop) (hv.comp hσ.tendsto_atTop)
    (hη.comp hσ.tendsto_atTop) ?_ ?_⟩
  · linarith only [hpδ, Q.room.amp_pos]
  · linarith only [hpχ, Q.room.amp_pos]

end Hilbert16.RawPackets.AdditiveBActionNormalization
