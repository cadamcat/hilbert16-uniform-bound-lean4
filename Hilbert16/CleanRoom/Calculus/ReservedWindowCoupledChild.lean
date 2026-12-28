import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FiniteCalculation
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.ReservedWindowCalculationEdge
import Hilbert16.CleanRoom.Calculus.ReservedWindowChild
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # Coupling the actual bounded-window answer of a child -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {P : OwnAnswers V growth}
  {S : RoomService V near} {regime : PacketRegimeWitness C} {within : P.FirstRoomsIn S}
  {p : Fin m} {ell : Space m}

local notation "H" => (P.windowTrackedHistories S regime within)

set_option maxHeartbeats 4500000 in
/-- A fitted child answer on the reserved window couples the actual
reply with the previously measured earlier children. Its new working
cut pays their common lead, and the next step can use the same
selected states and nested domains.
Source: `03-separation.tex:91–112,1065–1136,1211–1287,1335–1427`; `04-calculus.tex:40–77,95–158`. -/
theorem coupledChild_atReservedAnswer
    (laterFamilies : (H).LaterFamilies) (targets : (H).TargetFamilies) (probes : (H).ProbesAndAims)
    (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (focus : TerminalWorkingPrefix ((H).datum regime laterFamilies targets probes order coherence) p ell)
    (a : ℝ) (hp : p.val + 1 < m) (U : WorkingEarlierUpgrades focus a)
    (ε κ δ : ℝ) (eps0 : 0 < ε) (k0 : 0 < κ) (d0 : 0 < δ)
    (small : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision)
    (smallκ : ∀ c (hc : c ∈ earlierChildSet C p ell a), κ ≤ (5 / 8) * (U c hc).precision)
    (gap : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → a < t →
      t < max 0 (childBudget a) + 1 → a + δ ≤ t)
    {bound : ℕ} {cap : Fin m → ℝ}
    (service : ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
      (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (held : WindowTrackedFamily V near growth focus.source.family focus.source.evaluation)
    (a' : P.answers.Answer) (later : LaterRequestExtension focus.request (P.answers.working a'))
    (shorter : focus.request.backstep < (P.answers.working a').backstep)
    (word : [] ∈ (P.answers.working a').derivatives)
    (jet : (P.answers.working a').jetOrder ≤ bound) (taylor : (P.answers.working a').taylorOrder ≤ bound)
    (capped : ∀ j, (P.answers.working a').maximumJoinEpsilon j ≤ cap j)
    (range : ∀ i sign j z, z ∈ ((focus.source.family.test i).geometry.room sign j).domain →
      (focus.source.family.test i).ordinary.value z ∈ (P.answers.working a').ordinary.larger)
    (payment : PaysFiniteRequest (childRequestAt C focus.request p ell a ε eps0) (P.answers.working a'))
    (joins : (P.answers.working a').retainedJoins = insert p focus.request.retainedJoins)
    {old earlier : ℝ}
    (oldClock : ClockValuesAtMost focus.coupling.control.far.threshold old)
    (parentClock : ClockValuesAtMost focus.coupling.coupled.bounds.threshold old)
    (familyClock : ClockValuesAtMost focus.source.family.threshold 0)
    (earlierLead : ∀ c (hc : c ∈ earlierChildSet C p ell a), max (clockValue (U c hc).far) (U c hc).lead ≤ earlier) :
    let D := (H).datum regime laterFamilies targets probes order coherence
    ∃ donor : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p a),
      donor.request = P.answers.working a' ∧ CalculationStep focus.source donor.source ∧
      (∀ i sign j, ((donor.source.family.test i).geometry.room sign j).domain ⊆
        ((focus.source.family.test i).geometry.room sign j).domain) ∧
      WindowTrackedFamily V near growth donor.source.family donor.source.evaluation ∧
      ClockValuesAtMost donor.source.family.threshold 0 ∧
      let clock := workingChildClockBound old 0 0 earlier
      ClockValuesAtMost donor.coupling.control.far.threshold clock ∧
      ClockValuesAtMost donor.coupling.coupled.bounds.threshold clock ∧
      (∀ h, ClockValuesAtMost (donor.coupling.control.inner_proxies h).far.threshold clock ∧
        (donor.coupling.control.inner_proxies h).offset = 0) := by
  dsimp only
  let W := P.answers.working a'
  obtain ⟨Z, step, certified, past, _, rates, estimates, clocks, room, _⟩ :=
    calculationStep_atReservedAnswer_after_withRooms (within := within) service backgrounds focus.source held a'
      later shorter word jet taylor capped range payment (W.backstep + earlier)
  have capPaid : W.maximumJoinEpsilon p ≤ ε := by
    have le := payment.refines.2.2.2.2.2.1 p
    have asked : (childRequestAt C focus.request p ell a ε eps0).maximumJoinEpsilon p =
        min (focus.request.maximumJoinEpsilon p) ε := by simp [childRequestAt]
    exact (le.trans_eq asked).trans (min_le_right _ _)
  have angle : Z.controls.epsilon p ≤ ε := by
    rw [← Z.controls.epsilon_fixed 0 p]
    exact ((Z.family.test 0).join_epsilon_guard p).trans capPaid
  have advance c hc : W.backstep + (U c hc).lead ≤
      (Z.family.test 0).workingAnchor - (focus.source.family.test 0).workingAnchor :=
    (add_le_add_right ((le_max_right _ _).trans (earlierLead c hc)) W.backstep).trans past
  have oldClocks c hc : ClockValuesAtMost (U c hc).far earlier :=
    fun e he clock => (le_clockValue he clock).trans ((le_max_left _ _).trans (earlierLead c hc))
  have ownClock := clocks familyClock
  obtain ⟨donor, request, exactZ, control, packet, inner, _⟩ :=
    focus.of_answeredChild a hp U ε κ δ eps0 k0 d0 small smallκ gap Z eps0 payment.refines
      joins angle step certified advance rates estimates oldClock parentClock ownClock oldClocks
  obtain ⟨_, _, available⟩ := certified
  rcases donor with ⟨W', source, coupling, window, certified'⟩
  dsimp only at request exactZ
  subst W'
  have selectedSource := eq_of_heq exactZ
  subst source
  exact ⟨⟨W, Z, coupling, window, certified'⟩, rfl, step, room, available, ownClock, control, packet, inner⟩

#print axioms coupledChild_atReservedAnswer

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
