import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Separation.Pending.UniformTerminalFacts
import Hilbert16.CleanRoom.Calculus.TerminalInnerInputsClock
import Hilbert16.CleanRoom.Calculus.TerminalPieceSourcesClock
import Hilbert16.CleanRoom.Calculus.TerminalSeamsClock
import Hilbert16.Separation.Pending.UniformTerminalCoupling
import Hilbert16.CleanRoom.Calculus.TerminalSeamSourcesClock
import Hilbert16.Separation.Pending.UniformCouplingOfExact
/-! # The terminal recoupling with bounded clock values

The terminal coupling uses the numerical source losses on the selected
reply, the absolute thresholds of the seams, and the same-path
comparisons at the old joins. Its initial threshold combines those
thresholds with the bounds of the reply, before constructing the proxies.
Source: `03-separation.tex:106–112,270–294,435–500,1118–1147,1335–1392`;
`04-calculus.tex:59–72,407–429`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

open private exists_member from Hilbert16.Separation.Pending.UniformCouplingOfExact

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Restriction to exact history states keeps the chosen control itself,
including its inner proxies and their clock thresholds. -/
theorem exists_uniform_coupling_on_control {D : PacketData C} {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} (S : ControlledHistoryFamily D R) (exact : S.Exact)
    (G : CoupledFamily S.family S.evaluation p ell) (Q : CoupledQuantitativeControl G)
    (joins : ∀ j ∈ R.retainedJoins, j < p) :
    ∃ P : UniformCoupling S p ell, P.coupled = G ∧ HEq P.control Q := by
  choose member history request tests lifts far threshold values count precision prefactor cost joinPrecision
    joinConstant bound precisionEq countEq boundsConstant familyBound polylog buffer growth envelope using
    fun q => exists_member exact G Q joins q
  exact ⟨{
    coupled := G
    control := Q
    selection := ⟨member, request, tests, values, lifts⟩
    history := history
    far := far
    threshold := threshold
    source_count := count
    source_precision := precision
    source_prefactor := prefactor
    source_cost := cost
    join_precision := joinPrecision
    join_constant := joinConstant
    common_bound := bound
    source_precision_eq := precisionEq
    source_count_eq := countEq
    bounds_constant := boundsConstant
    family_common_bound := familyBound
    control_polylog := polylog
    control_buffer := buffer
    growth_restrict := fun gr q => growth q gr
    envelope_restrict := fun env q => envelope q env }, rfl, HEq.rfl⟩

end Hilbert16.CleanRoom
