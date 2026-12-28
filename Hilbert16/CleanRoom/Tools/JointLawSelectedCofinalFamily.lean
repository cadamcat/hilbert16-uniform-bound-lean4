import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.PackageProofs.TerminalIsolation.RaisedBounds
/-! # Cofinal selections of actual history families -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Filter Hilbert16.FramePolynomial
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {plan : ∀ Q, PlannedPacketRequest C Q} {V : PacketAvailability C plan} {rate : ℝ}

/-- Select a cofinal family of members. Each history, test and evaluation
is retained verbatim at its selected index, as are the uniform controls.
Source: 03-separation.tex:91–112,1211–1287,1335–1392;
04-calculus.tex:46–77,223–241. -/
def SelectedHistoryFamily.reindexCofinal (S : SelectedHistoryFamily V rate R)
    (index : ℕ → ℕ) (cofinal : Tendsto index atTop atTop) : SelectedHistoryFamily V rate R where
  family := S.family.reindex index
  evaluation := fun q => S.evaluation (index q)
  bounds := S.bounds.reindex index
  history := fun q => S.history (index q)
  request := fun q => S.request (index q)
  tests := fun q => S.tests (index q)
  lifts := fun q => S.lifts (index q)
  forward := by
    intro H free names backstep fit
    obtain ⟨N, window⟩ := S.forward H free names backstep fit
    obtain ⟨N', later⟩ := eventually_atTop.mp (cofinal.eventually_ge_atTop N)
    exact ⟨N', fun q late u past => window (index q) (later q late) u past⟩
  clock_split := S.clock_split
  controls := {
    start := S.controls.start
    start_bound := fun q => S.controls.start_bound (index q)
    path_bound := fun q => S.controls.path_bound (index q)
    polylogPower := S.controls.polylogPower
    polylog_bound := fun q => S.controls.polylog_bound (index q)
    bufferPower := S.controls.bufferPower
    buffer_bound := fun q => S.controls.buffer_bound (index q)
    sideWeight := S.controls.sideWeight
    side_weight_bound := fun q => S.controls.side_weight_bound (index q)
    epsilon := S.controls.epsilon
    epsilon_positive := S.controls.epsilon_positive
    epsilon_fixed := fun q => S.controls.epsilon_fixed (index q) }
  anchors_far := S.anchors_far.comp cofinal
  rate := fun q => S.rate (index q)

theorem SelectedHistoryFamily.reindexCofinal_labelGrowth (S : SelectedHistoryFamily V rate R)
    (index : ℕ → ℕ) (cofinal : Tendsto index atTop atTop)
    {growth : PacketRequest m n k b → ℝ} (labels : S.LabelGrowth growth) :
    (S.reindexCofinal index cofinal).LabelGrowth growth :=
  fun L extension => framePolyLabelGrowth_reindex S.family S.evaluation index L _ (labels L extension)

theorem SelectedHistoryFamily.reindexCofinal_exact (S : SelectedHistoryFamily V rate R)
    (index : ℕ → ℕ) (cofinal : Tendsto index atTop atTop) (exactStates : S.Exact) :
    (S.reindexCofinal index cofinal).Exact := fun i => exactStates (index i)

#print axioms SelectedHistoryFamily.reindexCofinal
#print axioms SelectedHistoryFamily.reindexCofinal_labelGrowth
#print axioms SelectedHistoryFamily.reindexCofinal_exact

end Hilbert16.Blueprint
