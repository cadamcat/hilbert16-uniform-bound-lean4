import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.InterpolatedLogJets
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.RealBlockEnd
import Hilbert16.FlagPaths.RealCalc
/-! # Gap jets when the earlier logarithm controls the gap -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- If the gap retains half the earlier logarithm, the individual jet bounds
give bounds in terms of the gap itself. The control is on the original
chart path. Source: `02-flags.tex:366–385,409–424,449–492`. -/
theorem interpolatedPath_gap_jets_of_comparable
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (I : InterpolatedMember E t) (rules : FollowsFreeRules t.path) (N : ℕ)
    {i j : Fin m} (order : i < j)
    (comparable : ∀ᶠ u in atTop, t.path.referenceLog i u / 2 ≤
      t.path.referenceLog i u - t.path.referenceLog j u) :
    ∃ K : ℝ, ∃ p : ℕ, 0 ≤ K ∧ ∀ᶠ u in atTop,
      JetsAt N K p (fun v => t.path.referenceLog i v - t.path.referenceLog j v) u := by
  let f := t.path.referenceLog i
  let g := t.path.referenceLog j
  have smooth (l : Fin m) : Smooth (t.path.referenceLog l) := fun r =>
    (t.path.referenceLog_smooth l).of_le (by exact_mod_cast le_top)
  obtain ⟨K, p, nonneg, jets⟩ := interpolatedPath_log_jets E I rules N
  let M := (K + K) * 2 ^ p
  have Mnonneg : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M / (1 / 2 : ℝ) * 2 ^ p, p, by positivity, ?_⟩
  filter_upwards [jets, comparable,
    (t.geometry.reference_diverges i).eventually_ge_atTop 1,
    (t.geometry.reference_diverges j).eventually_ge_atTop 1,
    (t.geometry.gap_diverges i j order).eventually_ge_atTop 2] with u hu hcomp hf hg hlarge
  change f u / 2 ≤ f u - g u at hcomp
  have upper : g u ≤ f u := by change 2 ≤ f u - g u at hlarge; linarith
  have subJets := jets_sub_le (Z := f u) (K := 1) (hu i) (hu j) hf hg
    (by rw [one_mul]) (by simpa only [one_mul] using upper) le_rfl hf (smooth i) (smooth j)
  have raw : ∀ r, 1 ≤ r → r ≤ N →
      |iteratedDeriv r (fun v => f v - g v) u| ≤ M * f u * plog p (f u) := by
    simpa only [M, mul_one, max_self] using subJets
  exact jetsAt_of_le_mul (g := fun v => f v - g v) (lam := 1 / 2)
    (by norm_num) (by norm_num) (by linarith) hf (by simpa using hlarge) Mnonneg raw

#print axioms interpolatedPath_gap_jets_of_comparable

end Hilbert16.FramePolynomial.ChartRoomAssembly
