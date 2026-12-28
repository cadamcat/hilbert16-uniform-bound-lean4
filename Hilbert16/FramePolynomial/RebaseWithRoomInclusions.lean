import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Certified rebases with nested angular rooms

Source: 03-separation.tex:91–112,132–147,1211–1287,1335–1354;
04-calculus.tex:46–77,141–158,288–304.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Keep the usual common-shift rebase witnesses, with corresponding angular
rooms nested when the source supplies domain inclusions. The later request keeps
the held demands of the reached one, and its room fits the ordinary and the
background domains, as in `CertifiedRebaseClause`.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:46–77,141–158. -/
def RebaseWithRoomInclusions {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (V : PacketAvailability C plan) (rateConstant : ℝ)
    (growth : PacketRequest m n k b → ℝ)
    (certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop)
    (trackRooms : Prop) : Prop :=
  ∀ (R : PacketRequest m n k b) (S : SelectedHistoryFamily V rateConstant R),
    certified R S →
    ∀ (R' : PacketRequest m n k b), LaterRequestExtension R R' → HeldDemandsKept R R' →
    (∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger) →
    OrdinaryRoomFits C (R.withRoom R'.ordinary) R' →
    BackgroundRoomFits C (R.withRoom R'.ordinary) R' →
    ∃ R'' : PacketRequest m n k b,
      R'.Refines R'' ∧ LaterRequestExtension R R'' ∧
      OrdinaryRoomFits C (R.withRoom R'.ordinary) R'' ∧
      R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V rateConstant R'',
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ certified R'' S' ∧ S'.GrowthAt R' growth ∧
        (trackRooms → ∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((S.family.test i).geometry.room sign j).domain)

/-- Without nested rooms the rebase is the certified rebase clause. -/
theorem rebaseWithRoomInclusions_false_iff {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {growth : PacketRequest m n k b → ℝ}
    {certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop} :
    RebaseWithRoomInclusions V rateConstant growth certified False ↔
      CertifiedRebaseClause V rateConstant growth certified := by
  unfold RebaseWithRoomInclusions CertifiedRebaseClause
  simp only [false_implies, and_true]

/-- Nested rooms may be forgotten. -/
theorem RebaseWithRoomInclusions.clause {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {growth : PacketRequest m n k b → ℝ}
    {certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop}
    {trackRooms : Prop}
    (rebase : RebaseWithRoomInclusions V rateConstant growth certified trackRooms) :
    CertifiedRebaseClause V rateConstant growth certified := by
  intro R S cert R' later held range fits background
  obtain ⟨R'', h1, h2, h3, h4, h5, shift₀, h6, h7, reach⟩ :=
    rebase R S cert R' later held range fits background
  refine ⟨R'', h1, h2, h3, h4, h5, shift₀, h6, h7, fun shift large => ?_⟩
  obtain ⟨S', g1, g2, g3, g4, g5, g6, g7, g8, _⟩ := reach shift large
  exact ⟨S', g1, g2, g3, g4, g5, g6, g7, g8⟩

end Hilbert16.FramePolynomial
