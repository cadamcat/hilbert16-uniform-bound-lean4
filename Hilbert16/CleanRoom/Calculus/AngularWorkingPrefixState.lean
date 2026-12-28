import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PreparedWindowAdmission
import Hilbert16.CleanRoom.Calculus.PreparedWindowGeometry
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The common numbers of the selected bounded prefix

The controlled prefix retains the exact selected histories and the side and
seam bounds of their finite request. A cofinal tail keeps the working cuts.
Source: 03-separation.tex:91–112,142–172,1211–1287,1335–1392.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation JointGrowth
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

/-- The selected prefix at its actual working request, with one box for its strips. -/
structure WindowWorkingPrefixWithCharges (V : ServedChart C) (near : Set (ComplexSpace n))
    (growth : PacketRequest m n k b → ℝ) (O : OrdinaryRoom n b) (R : PacketRequest m n k b)
    (clock side power precision : ℝ) (angles : Fin m → ℝ) (P : TerminalWorkingPrefix D p ell) : Prop where
  request : P.request = R
  exact : P.source.Exact
  listed : ∃ t ∈ P.source.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor
  control_clock : ClockValuesAtMost P.coupling.control.far.threshold clock
  packet_clock : ClockValuesAtMost P.coupling.coupled.bounds.threshold clock
  family_clock : ClockValuesAtMost P.source.family.threshold 0
  marked : WindowTrackedFamily V near growth P.source.family P.source.evaluation
  strips : ∃ (strip : StripTests n b ℕ) (box : Set (ComplexSpace n)),
    WindowTrackedPath V near P.source.family strip box ∧ box ⊆ O.larger
  fixed_angles : ∀ i j, (P.source.family.test i).geometry.epsilon j = angles j
  side_bound : ∀ i, (P.source.family.test i).geometry.sideWeight ≤ side
  power_bound : ∀ i, power ≤ (P.source.family.test i).geometry.sidePower
  join_bound : ∀ i sign, precision ≤ (P.coupling.coupled.packet i sign).joinPrecision

/-- Restricting the tracked prefix to a tail preserves every prescribed number. -/
theorem WindowWorkingPrefixWithCharges.on_tail {O : OrdinaryRoom n b} {R : PacketRequest m n k b}
    {clock side power precision : ℝ} {angles : Fin m → ℝ} {P Q : TerminalWorkingPrefix D p ell}
    (state : WindowWorkingPrefixWithCharges V near growth O R clock side power precision angles P)
    {N : ℕ} (tail : WorkingPrefixTail P Q N)
    (same : ∀ i sign, (Q.coupling.coupled.packet i sign).joinPrecision =
      (P.coupling.coupled.packet (i + N) sign).joinPrecision) :
    WindowWorkingPrefixWithCharges V near growth O R clock side power precision angles Q := by
  have anglesQ i j :=
    (tail.testField (fun t => t.geometry.epsilon j) i).trans (state.fixed_angles (i + N) j)
  have sideQ i := (tail.testField (fun t => t.geometry.sideWeight) i).le.trans (state.side_bound (i + N))
  have powerQ i := (state.power_bound (i + N)).trans (tail.testField (fun t => t.geometry.sidePower) i).ge
  rcases P with ⟨W, S, coupling, window, cert⟩
  rcases Q with ⟨W', S', coupling', window', cert'⟩
  have req := tail.request
  dsimp only at req
  subst W'
  have source := eq_of_heq tail.source
  dsimp only at source
  subst S'
  obtain ⟨strip, box, tracked, contain⟩ := state.strips
  exact ⟨state.request, S.reindexCofinal_exact _ (tendsto_add_atTop_nat N) state.exact, state.listed,
    tail.control_threshold.symm ▸ state.control_clock, tail.bounds_threshold.symm ▸ state.packet_clock,
    state.family_clock, state.marked.reindex _, ⟨strip.reindex _, box, tracked.reindex _, contain⟩,
    anglesQ, sideQ, powerQ, fun i sign => (state.join_bound (i + N) sign).trans_eq (same i sign).symm⟩

#print axioms WindowWorkingPrefixWithCharges.on_tail

end Hilbert16.CleanRoom
