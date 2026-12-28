import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FiniteCalculation
import Hilbert16.CleanRoom.Calculus.ReservedWindowCoupledChild
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.CleanRoom.Calculus.TerminalRequestSchedule
import Hilbert16.CleanRoom.Calculus.TerminalTrackedAdvance
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WorkingMeasuredSiblings
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.UniformFamilies
/-! # Select the bounded-window answer after measuring the earlier children -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {P : OwnAnswers V growth}
  {S : RoomService V near} {regime : PacketRegimeWitness C} {within : P.FirstRoomsIn S}
  {p : Fin m} {ell : Space m}

local notation "H" => (P.windowTrackedHistories S regime within)

set_option maxHeartbeats 4500000 in
/-- The measured siblings determine the fresh angle before the
child answer is selected. Its fitted room retains the old values, and
its own order bound supplies the required window service.
Source: `03-separation.tex:91–112,1065–1136,1211–1287,1335–1427`; `04-calculus.tex:40–77,95–158`. -/
theorem exists_selectedCoupledChild
    (laterFamilies : (H).LaterFamilies) (targets : (H).TargetFamilies) (probes : (H).ProbesAndAims)
    (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (focus : TerminalWorkingPrefix ((H).datum regime laterFamilies targets probes order coherence) p ell)
    (a : ℝ) (hp : p.val + 1 < m) (U : WorkingEarlierUpgrades focus a)
    (window : ∀ bound : ℕ,
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ S.ceiling bound j) →
        ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (held : WindowTrackedFamily V near growth focus.source.family focus.source.evaluation)
    (fits : ∀ ε (eps0 : 0 < ε), OrdinaryRoomFits C focus.request (childRequestAt C focus.request p ell a ε eps0))
    {old : ℝ}
    (oldClock : ClockValuesAtMost focus.coupling.control.far.threshold old)
    (parentClock : ClockValuesAtMost focus.coupling.coupled.bounds.threshold old)
    (familyClock : ClockValuesAtMost focus.source.family.threshold 0) :
    let D := (H).datum regime laterFamilies targets probes order coherence
    ∃ (reply : P.answers.Answer) (donor : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p a)),
      donor.request = P.answers.working reply ∧ CalculationStep focus.source donor.source ∧
      (∀ i sign j, ((donor.source.family.test i).geometry.room sign j).domain ⊆
        ((focus.source.family.test i).geometry.room sign j).domain) ∧
      WindowTrackedFamily V near growth donor.source.family donor.source.evaluation ∧
      ClockValuesAtMost donor.source.family.threshold 0 ∧
      ∃ clock : ℝ, ClockValuesAtMost donor.coupling.control.far.threshold clock ∧
        ClockValuesAtMost donor.coupling.coupled.bounds.threshold clock ∧
        (∀ h, ClockValuesAtMost (donor.coupling.control.inner_proxies h).far.threshold clock ∧
          (donor.coupling.control.inner_proxies h).offset = 0) := by
  dsimp only
  obtain ⟨ε, κ, earlier, eps0, k0, _, small, smallκ, leads⟩ := WorkingEarlierUpgrades.exists_measured_child_controls U
  obtain ⟨δ, d0, gap⟩ := childGapAt (C := C) p ell a
  let ask := childRequestAt C focus.request p ell a ε eps0
  let phased := withPhase ask (focus.request.backstep + 1)
  have before (j : Fin m) (hj : j ∈ focus.request.retainedJoins) : j < p := by
    apply (focus.member 0).no_later_joins
    rw [focus.coupling.history 0, focus.source.request 0]
    exact hj
  have extension : LaterRequestExtension focus.request phased :=
    withPhase_later _ (childRequestAt_extension focus.request p ell before a ε eps0)
  obtain ⟨parent, stored, _⟩ := focus.certified
  have parentExtension : LaterRequestExtension (P.answers.working parent) phased := by
    rwa [stored]
  obtain ⟨reply, paid, next, joins, admits⟩ := P.answers.later parent phased parentExtension
  have sameRoom : focus.request.withRoom phased.ordinary = focus.request := by
    change focus.request.withRoom focus.request.ordinary = focus.request
    cases focus.request
    rfl
  have roomFit : OrdinaryRoomFits C ((P.answers.working parent).withRoom phased.ordinary) phased := by
    rw [stored, sameRoom]
    exact withPhase_fits _ (fits ε eps0)
  have contains : focus.request.ordinary.larger ⊆ (P.answers.working reply).ordinary.larger :=
    (admits roomFit).1
  have range i sign j z (inside : z ∈ ((focus.source.family.test i).geometry.room sign j).domain) :
      (focus.source.family.test i).ordinary.value z ∈ (P.answers.working reply).ordinary.larger := by
    apply contains
    refine ((focus.source.family.test i).full_ordinary_range sign j z inside ?_).2
    rw [← (focus.source.family.test i).geometry_backstep,
      ← (focus.source.family.test i).geometry.common_start sign j]
    exact inside.1.le
  have pay : PaysFiniteRequest ask (P.answers.working reply) :=
    ⟨(withPhase_refines ask _).trans paid.refines, paid.buffers, paid.safe, paid.collar⟩
  have longer : focus.request.backstep < (P.answers.working reply).backstep :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans paid.refines.2.2.2.2.2.2.2.2.2.2.1)
  have word : [] ∈ (P.answers.working reply).derivatives := paid.refines.2.2.1 (Finset.mem_insert_self _ _)
  obtain ⟨bound, jet, taylor, capped⟩ := within.2 reply
  obtain ⟨donor, request, step, room, tracked, clock, control, packet, inner⟩ :=
    coupledChild_atReservedAnswer laterFamilies targets probes order coherence focus a hp U ε κ δ eps0 k0 d0
      small smallκ gap (window bound) backgrounds held reply (stored ▸ next) longer word jet taylor capped range pay
      joins oldClock parentClock familyClock leads
  exact ⟨reply, donor, request, step, room, tracked, clock, _, control, packet, inner⟩

#print axioms exists_selectedCoupledChild

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
