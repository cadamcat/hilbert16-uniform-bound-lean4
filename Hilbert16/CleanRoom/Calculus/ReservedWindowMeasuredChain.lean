import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.FiniteCalculation
import Hilbert16.CleanRoom.Calculus.ReservedWindowCoupledDonor
import Hilbert16.CleanRoom.Calculus.ReservedWindowEarlierSiblings
import Hilbert16.CleanRoom.Calculus.ReservedWindowMeasuredDonor
import Hilbert16.CleanRoom.Calculus.ReservedWindowMeasuredLabel
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WorkingMeasuredSiblings
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The finite measured chain from a selected window -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Filter Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}

/-- An answered window step uses the fitted child and its own coupled
bounds. A restriction to a cofinal tail still uses the selected history.
Source: `03-separation.tex:91–112,1236–1287,1335–1427`; `04-calculus.tex:40–77,504–532`. -/
structure WindowChildResponses (D : PacketData C) (V : ServedChart C)
    (near : Set (ComplexSpace n)) (growth : PacketRequest m n k b → ℝ) : Prop where
  couple : ∀ {p : Fin m} {ell : Space m} (parent : TerminalWorkingPrefix D p ell)
    (c : ℝ) (hp : p.val + 1 < m), WorkingEarlierUpgrades parent c →
    WindowTrackedFamily V near growth parent.source.family parent.source.evaluation →
    (∀ ε (eps0 : 0 < ε), OrdinaryRoomFits C parent.request (childRequestAt C parent.request p ell c ε eps0)) →
    ∀ {old : ℝ}, ClockValuesAtMost parent.coupling.control.far.threshold old →
    ClockValuesAtMost parent.coupling.coupled.bounds.threshold old →
    ClockValuesAtMost parent.source.family.threshold 0 →
    ∃ donor : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c),
      CalculationStep parent.source donor.source ∧
      (∀ i sign j, ((donor.source.family.test i).geometry.room sign j).domain ⊆
        ((parent.source.family.test i).geometry.room sign j).domain) ∧
      WindowTrackedFamily V near growth donor.source.family donor.source.evaluation ∧
      ClockValuesAtMost donor.source.family.threshold 0 ∧
      ∃ clock : ℝ, ClockValuesAtMost donor.coupling.control.far.threshold clock ∧
        ClockValuesAtMost donor.coupling.coupled.bounds.threshold clock ∧
        (∀ h, ClockValuesAtMost (donor.coupling.control.inner_proxies h).far.threshold clock ∧
          (donor.coupling.control.inner_proxies h).offset = 0)
  tail : ∀ {p : Fin m} {ell : Space m} (parent : TerminalWorkingPrefix D p ell),
    WindowTrackedFamily V near growth parent.source.family parent.source.evaluation →
    ∀ n : ℕ, D.uniform_forward_anchors.certified parent.request
      (parent.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n))

namespace WindowChildResponses

variable (reply : WindowChildResponses D V near growth)
include reply

set_option maxHeartbeats 4500000 in
/-- Measure the earlier children on one parent and keep the exact history
on the common tail. Source: `03-separation.tex:1236–1264,1335–1427`; `04-calculus.tex:504–532`. -/
theorem measureEarlier {p : Fin m} {ell : Space m} (focus : TerminalWorkingPrefix D p ell)
    (a : ℝ) (hp : p.val + 1 < m)
    (held : WindowTrackedFamily V near growth focus.source.family focus.source.evaluation)
    (exactFocus : focus.source.Exact)
    (clock : ClockValuesAtMost focus.source.family.threshold 0)
    (fits : ∀ c ∈ earlierChildSet C p ell a, ∀ ε (eps0 : 0 < ε),
      OrdinaryRoomFits C focus.request (childRequestAt C focus.request p ell c ε eps0))
    (zero : ∀ c ∈ earlierChildSet C p ell a, ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (_ : WorkingEarlierUpgrades Q a),
      WorkingPrefixTail focus Q N ∧ Q.source.Exact ∧
      WindowTrackedFamily V near growth Q.source.family Q.source.evaluation ∧
      ClockValuesAtMost Q.source.family.threshold 0 := by
  let ready (Q : TerminalWorkingPrefix D p ell) : Prop :=
    Q.request = focus.request ∧ Q.source.Exact ∧ WindowTrackedFamily V near growth Q.source.family Q.source.evaluation ∧
      ClockValuesAtMost Q.source.family.threshold 0
  have initial : ready focus := ⟨rfl, exactFocus, held, clock⟩
  obtain ⟨N, Q, upgrades, tail, _, exactQ, tracked, clockQ⟩ :=
    Cleanup.TerminalWorkingPrefix.exists_measured_earlierUpgrades focus a ready initial (by
      intro c hc parent hparent U
      obtain ⟨request, exactParent, trackedParent, clockParent⟩ := hparent
      let old := max (clockValue parent.coupling.control.far.threshold) (clockValue parent.coupling.coupled.bounds.threshold)
      have control : ClockValuesAtMost parent.coupling.control.far.threshold old :=
        fun e he hc => (le_clockValue he hc).trans (le_max_left _ _)
      have packet : ClockValuesAtMost parent.coupling.coupled.bounds.threshold old :=
        fun e he hc => (le_clockValue he hc).trans (le_max_right _ _)
      have room ε eps0 : OrdinaryRoomFits C parent.request (childRequestAt C parent.request p ell c ε eps0) := by
        rw [request]
        exact fits c hc ε eps0
      obtain ⟨donor, step, _, heldDonor, _, _, controlDonor, packetDonor, inner⟩ :=
        reply.couple parent c hp U trackedParent room control packet clockParent
      obtain ⟨M, T, upgrade, _, _, tail, _, _, _, _, _⟩ :=
        parent.measure_answeredZeroChild_on_rates c hp donor step exactParent (reply.tail parent trackedParent)
          (reply.tail donor heldDonor) D.regime (fun q => (heldDonor.explicit q).tuned.follows)
          (zero c hc) control controlDonor packetDonor (fun h => (inner h).1) (fun h => (inner h).2)
      obtain ⟨exactT, clockT⟩ := tail.exactAndClock exactParent clockParent
      exact ⟨M, T, upgrade, tail, tail.request.trans request, exactT, tail.windowTracked trackedParent, clockT⟩)
  exact ⟨N, Q, upgrades, tail, exactQ, tracked, clockQ⟩

set_option maxHeartbeats 4500000 in
/-- Reach the given band on the actual working seed. Each leading
child is chosen after measuring its earlier siblings, and the requests
stay inside the ordinary room reserved for this exponent.
Source: `03-separation.tex:91–112,1065–1136,1211–1287,1335–1427`; `04-calculus.tex:40–77,504–532`. -/
theorem reachBand
    (ν : Retest.FlagExponent m) {R₀ : PacketRequest m n k b} (fits : ChainRootFitsAt C R₀ ν)
    (zero : ∀ (j : Fin m) (t : ℝ), t < exponentCoordinates m ν j →
      ZeroSubtree C.tree (PacketLabel.child j (prefixCoefficients (exponentCoordinates m ν) j) t))
    {start stop : Fin m} (before : start ≤ stop)
    (root : TerminalWorkingPrefix D start (exponentCoordinates m ν))
    (inside : root.request.ordinary.larger ⊆ R₀.ordinary.larger)
    (held : WindowTrackedFamily V near growth root.source.family root.source.evaluation)
    (exactRoot : root.source.Exact) (clockRoot : ClockValuesAtMost root.source.family.threshold 0) :
    ∃ (N : ℕ) (advance : ℝ) (Q : TerminalWorkingPrefix D stop (exponentCoordinates m ν)),
      CofinalRoomAdvance root.source Q.source N advance ∧ Q.request.ordinary.larger ⊆ R₀.ordinary.larger ∧
      WindowTrackedFamily V near growth Q.source.family Q.source.evaluation ∧
      Q.source.Exact ∧ ClockValuesAtMost Q.source.family.threshold 0 := by
  let ell := exponentCoordinates m ν
  let ready {j : Fin m} (focus : TerminalWorkingPrefix D j ell) : Prop :=
    focus.request.ordinary.larger ⊆ R₀.ordinary.larger ∧
      WindowTrackedFamily V near growth focus.source.family focus.source.evaluation ∧
      focus.source.Exact ∧ ClockValuesAtMost focus.source.family.threshold 0
  have build (d : ℕ) : ∀ j : Fin m, j ≤ stop → stop.val - j.val = d →
      ∀ P₀ : TerminalWorkingPrefix D j ell, ready P₀ →
      ∃ (N : ℕ) (advance : ℝ) (Q : TerminalWorkingPrefix D stop ell),
        CofinalRoomAdvance P₀.source Q.source N advance ∧ ready Q := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j below distance P₀ active
      rcases lt_or_eq_of_le below with earlier | same
      · have nextBelow : j.val + 1 ≤ stop.val := Fin.lt_def.mp earlier
        have nonterminal : j.val + 1 < m := nextBelow.trans_lt stop.isLt
        let j' : Fin m := ⟨j.val + 1, nonterminal⟩
        obtain ⟨room, tracked, exactP, clock⟩ := active
        obtain ⟨M, parent, upgrades, tail, exactParent, trackedParent, clockParent⟩ :=
          reply.measureEarlier P₀ (ell j) nonterminal tracked exactP clock
            (fun c hc ε hε => (fits.2 j nonterminal P₀.request room c (Or.inr hc) ε hε).1)
            (fun c hc => zero j c (Set.mem_Iio.mp hc.2))
        have roomParent : parent.request.ordinary.larger ⊆ R₀.ordinary.larger := by
          rw [tail.request]
          exact room
        let old := max (clockValue parent.coupling.control.far.threshold) (clockValue parent.coupling.coupled.bounds.threshold)
        have control : ClockValuesAtMost parent.coupling.control.far.threshold old :=
          fun e he hc => (le_clockValue he hc).trans (le_max_left _ _)
        have packet : ClockValuesAtMost parent.coupling.coupled.bounds.threshold old :=
          fun e he hc => (le_clockValue he hc).trans (le_max_right _ _)
        obtain ⟨next, step, domains, trackedNext, clockNext, _, _, _, _⟩ :=
          reply.couple parent (ell j) nonterminal upgrades trackedParent (fun ε hε => (fits.2 j nonterminal parent.request roomParent _ (Or.inl rfl) ε hε).1)
            control packet clockParent
        let sameEll : Function.update ell j (ell j) = ell := Function.update_eq_self _ _
        let coupling : UniformCoupling (D := D) next.source j' ell :=
          Eq.mp (congrArg (UniformCoupling (D := D) next.source j') sameEll) next.coupling
        let focus : TerminalWorkingPrefix D j' ell :=
          ⟨next.request, next.source, coupling, next.window, next.certified⟩
        have roomNext : focus.request.ordinary.larger ⊆ R₀.ordinary.larger :=
          step.later.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans roomParent
        obtain ⟨shift, _, moved⟩ := CofinalRoomAdvance.of_calculationStep step domains
        have earlierTail : CofinalRoomAdvance P₀.source parent.source M 0 := by
          simpa only [Nat.add_zero] using (CofinalRoomAdvance.refl P₀.source).on_working_prefix_tail tail
        have stepRead : CofinalRoomAdvance P₀.source focus.source M shift := by
          simpa only [Nat.zero_add, zero_add] using earlierTail.trans moved
        have decrease : stop.val - j'.val < d := by dsimp [j']; omega
        obtain ⟨N, advance, Q, reached, hQ⟩ := ih _ decrease j' (Fin.le_def.mpr nextBelow) rfl
          focus ⟨roomNext, trackedNext, step.exactStates, clockNext⟩
        exact ⟨N + M, shift + advance, Q, stepRead.trans reached, hQ⟩
      · subst j
        exact ⟨0, 0, P₀, CofinalRoomAdvance.refl P₀.source, active⟩
  obtain ⟨N, advance, Q, reached, hQ⟩ := build _ start before rfl root ⟨inside, held, exactRoot, clockRoot⟩
  exact ⟨N, advance, Q, reached, hQ⟩

set_option maxHeartbeats 4500000 in
/-- Read the earlier raw child on the original seed after selecting the
leading prefix and measuring its actual earlier donors. The angle,
side and decay come from this one bounded family.
Source: `03-separation.tex:91–112,1236–1287,1335–1427`; `04-calculus.tex:40–77,504–532`. -/
theorem readNegativeChild
    (ν : Retest.FlagExponent m) {R₀ : PacketRequest m n k b} (fits : ChainRootFitsAt C R₀ ν)
    (zero : ∀ (j : Fin m) (t : ℝ), t < exponentCoordinates m ν j →
      ZeroSubtree C.tree (PacketLabel.child j (prefixCoefficients (exponentCoordinates m ν) j) t))
    {p : Fin m} (hp : p.val + 1 < m) (c : ℝ)
    (hc : c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    {start : Fin m} (before : start ≤ p)
    (root : TerminalWorkingPrefix D start (exponentCoordinates m ν))
    (inside : root.request.ordinary.larger ⊆ R₀.ordinary.larger)
    (held : WindowTrackedFamily V near growth root.source.family root.source.evaluation)
    (exactRoot : root.source.Exact) (clockRoot : ClockValuesAtMost root.source.family.threshold 0)
    {R : PacketRequest m n k b}
    {S : ControlledHistoryFamily D R}
    {N : ℕ} {advance : ℝ} (started : CofinalRoomAdvance S root.source N advance) :
    ∃ lead angle weight decay : ℝ, 0 < angle ∧ 0 < decay ∧
      Nonempty (WorkingLabelRead S p (exponentCoordinates m ν) c hp lead angle weight 2 decay) := by
  let ell := exponentCoordinates m ν
  obtain ⟨_, _, focus, reached, room, tracked, exactFocus, clock⟩ :=
    reply.reachBand ν fits zero before root inside held exactRoot clockRoot
  have earlier (t : ℝ) (ht : t ∈ earlierChildSet C p ell c) : t ∈ earlierChildSet C p ell (ell p) :=
    ⟨ht.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp ht.2).trans (Set.mem_Iio.mp hc.2))⟩
  obtain ⟨_, parent, upgrades, tail, exactParent, trackedParent, clockParent⟩ :=
    reply.measureEarlier focus c hp tracked exactFocus clock (fun t ht ε hε => (fits.2 p hp focus.request room t (Or.inr (earlier t ht)) ε hε).1)
      (fun t ht => zero p t (Set.mem_Iio.mp (earlier t ht).2))
  have roomParent : parent.request.ordinary.larger ⊆ R₀.ordinary.larger := by
    rw [tail.request]
    exact room
  let old := max (clockValue parent.coupling.control.far.threshold) (clockValue parent.coupling.coupled.bounds.threshold)
  have control : ClockValuesAtMost parent.coupling.control.far.threshold old :=
    fun e he hc => (le_clockValue he hc).trans (le_max_left _ _)
  have packet : ClockValuesAtMost parent.coupling.coupled.bounds.threshold old :=
    fun e he hc => (le_clockValue he hc).trans (le_max_right _ _)
  obtain ⟨donor, step, domains, donorHeld, _, _, controlDonor, boundsDonor, inner⟩ :=
    reply.couple parent c hp upgrades trackedParent (fun ε hε => (fits.2 p hp parent.request roomParent c (Or.inr hc) ε hε).1) control packet clockParent
  obtain ⟨angles, _, sides⟩ := donorHeld.angular
  have side (q : ℕ) : (donor.source.family.test q).geometry.sideWeight + 3 ≤ angles.side + 3 := by
    rw [(sides q).2.1]
  obtain ⟨nums, read⟩ := WorkingLabelRead.of_answeredZeroChild_on_rates parent donor
    ((started.trans reached).on_working_prefix_tail tail) step domains exactParent (reply.tail parent trackedParent)
    (reply.tail donor donorHeld) D.regime (fun q => (donorHeld.explicit q).tuned.follows) (zero p c (Set.mem_Iio.mp hc.2))
    control controlDonor boundsDonor (fun h => (inner h).1) (fun h => (inner h).2) side
    (fun q => (donor.source.family.test q).geometry.sidePower_lower)
  exact ⟨_, _, _, _, half_pos nums.positive_angle, nums.positive_precision, read⟩

#print axioms WindowChildResponses.measureEarlier
#print axioms WindowChildResponses.reachBand
#print axioms WindowChildResponses.readNegativeChild

end WindowChildResponses

end Hilbert16.CleanRoom.JointGrowth
