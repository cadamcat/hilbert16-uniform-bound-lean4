import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.ControlledBackgroundFirstVertical
import Hilbert16.OneRateLayers.Pending.PrimaryVerticalThreshold.Threshold
/-! # A common noncriticality event for a primary logarithm -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- The first nonzero row term has a nonzero vertical differential far on all
the rooms ending before its first child, from each member's backstep cut, with one supported threshold for the family.
Source: `02-flags.tex:581–727`; `03-separation.tex:91–105`; `04-calculus.tex:46–70`.
Choose a common small geometry error, a large logarithm gap after `σ`, a large
speed at `σ`, and a large logarithm at `σ`. The vertical derivative of the
leading term has size comparable to `‖Z_σ‖ Λ_σ`; angular speed and real-rate
order bound the later terms, while the first Taylor comparison bounds the
background derivative. Retain the corresponding log, speed and gap expressions. -/
theorem exists_primary_vertical_threshold
    (T : ControlledPacketTests F b R ι) (hTaylor : 1 ≤ R.taylorOrder)
    (r σ : Fin m) (hdep : r ∉ Set.range F.freeNode) (hrσ : r < σ)
    (hpositive : 0 < F.coefficient r σ)
    (hbefore : ∀ l : Fin m, l < σ → F.coefficient r l = 0) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign (j : Fin m), j ≤ σ → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room sign j).domain →
        (T.test i).workingAnchor - R.backstep ≤ z.re →
        H.Ready (T.test i).path z.re →
        fderiv ℝ (((T.test i).geometry.determination sign j).logarithm r) z Complex.I ≠ 0 :=
  exists_primary_vertical_threshold_proof T hTaylor r σ hdep hrσ hpositive hbefore

end Hilbert16.OneRateLayers
