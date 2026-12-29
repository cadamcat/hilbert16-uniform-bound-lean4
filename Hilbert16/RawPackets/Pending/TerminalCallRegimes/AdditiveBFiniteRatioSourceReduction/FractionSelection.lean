import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteFractions
/-! # A fixed subdivision at a finite additive action ratio

The ratio bound is chosen from the limiting corner before the subdivision.
The same fraction count applies to every point in a tail of the original
sequence and every local time. Source: 10-terminal.tex:530–555;
11-counting.tex:724–767.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

/-- The certificate's strict clock and logarithmic margins give a positive
action length and a ratio greater than three. -/
theorem additiveB_admitted_action_ratio {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) {x : Space a}
    (hx : x ∈ K.domain) :
    0 < (C.layout x).1 ∧
      |(C.layout x).2.2.1| < 1 / 4 ∧
      3 < ((C.layout x).2.1 - (C.layout x).1) / (C.layout x).1 := by
  have had := (C.admitted x).mp hx
  have hq : 0 < (C.layout x).1 := lt_trans zero_lt_one (C.threshold_large.trans had.1)
  refine ⟨hq, had.2.2.1.trans (C.amplitude_small.trans_le (min_le_right _ _)), ?_⟩
  apply (lt_div_iff₀ hq).mpr
  have hQ : 4 * (C.layout x).1 < (C.layout x).2.1 := had.2.1
  linarith only [hQ]

/-- Every fixed positive action fraction tends to infinity with the original
inner clock. Source: 10-terminal.tex:530–555. -/
theorem additiveB_action_fraction_tendsto {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (inner_large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n => additiveBActionLength C (sequence n) / k) atTop atTop := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hlarge : Tendsto (fun n => (C.layout (sequence n)).1 / k) atTop atTop :=
    inner_large.atTop_div_const hkR
  apply tendsto_atTop_mono (fun n => ?_) hlarge
  apply div_le_div_of_nonneg_right _ hkR.le
  have had := (C.admitted (sequence n)).mp (admitted n)
  have hq := (additiveB_admitted_action_ratio C (admitted n)).1
  change (C.layout (sequence n)).1 ≤
    (C.layout (sequence n)).2.1 - (C.layout (sequence n)).1
  have hQ : 4 * (C.layout (sequence n)).1 < (C.layout (sequence n)).2.1 := had.2.1
  linarith only [hQ, hq]

end Hilbert16.RawPackets
