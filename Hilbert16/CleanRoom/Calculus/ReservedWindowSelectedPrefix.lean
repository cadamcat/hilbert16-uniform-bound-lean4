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
import Hilbert16.CleanRoom.Calculus.FiniteCalculation
import Hilbert16.CleanRoom.Calculus.ReservedWindowEarlierSiblings
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.ReservedWindowSelectedChild
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.UniformFamilies
/-! # The leading prefix selected on a reserved working family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Set Filter Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {P : OwnAnswers V growth}
  {service : RoomService V near} {regime : PacketRegimeWitness C} {within : P.FirstRoomsIn service}

local notation "H" => (P.windowTrackedHistories service regime within)

set_option maxHeartbeats 4500000 in
/-- Reach the given band on the actual working seed. Each leading
child is chosen after measuring its earlier siblings, and the requests
stay inside the ordinary room reserved for this exponent.
Source: `03-separation.tex:91–112,1065–1136,1211–1287,1335–1427`; `04-calculus.tex:40–77,504–532`. -/
theorem exists_selectedWindowPrefix_atBand
    (laterFamilies : (H).LaterFamilies) (targets : (H).TargetFamilies) (probes : (H).ProbesAndAims)
    (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (ν : Retest.FlagExponent m) {R₀ : PacketRequest m n k b} (fits : ChainRootFitsAt C R₀ ν)
    (zero : ∀ (j : Fin m) (t : ℝ), t < exponentCoordinates m ν j →
      ZeroSubtree C.tree (PacketLabel.child j (prefixCoefficients (exponentCoordinates m ν) j) t))
    (window : ∀ bound : ℕ,
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling bound j) →
        ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    {start stop : Fin m} (before : start ≤ stop)
    (root : TerminalWorkingPrefix ((H).datum regime laterFamilies targets probes order coherence) start (exponentCoordinates m ν))
    (inside : root.request.ordinary.larger ⊆ R₀.ordinary.larger)
    (held : WindowTrackedFamily V near growth root.source.family root.source.evaluation)
    (exactRoot : root.source.Exact) (clockRoot : ClockValuesAtMost root.source.family.threshold 0) :
    let D := (H).datum regime laterFamilies targets probes order coherence
    ∃ (N : ℕ) (advance : ℝ) (Q : TerminalWorkingPrefix D stop (exponentCoordinates m ν)),
      CofinalRoomAdvance root.source Q.source N advance ∧ Q.request.ordinary.larger ⊆ R₀.ordinary.larger ∧
      WindowTrackedFamily V near growth Q.source.family Q.source.evaluation ∧
      Q.source.Exact ∧ ClockValuesAtMost Q.source.family.threshold 0 := by
  dsimp only
  let D := (H).datum regime laterFamilies targets probes order coherence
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
          exists_selectedWindowEarlierUpgrades laterFamilies targets probes order coherence P₀
            (ell j) nonterminal window backgrounds tracked exactP clock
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
        obtain ⟨_, next, _, step, domains, trackedNext, clockNext, _, _, _, _⟩ :=
          exists_selectedCoupledChild laterFamilies targets probes order coherence parent (ell j) nonterminal
            upgrades window backgrounds trackedParent (fun ε hε => (fits.2 j nonterminal parent.request roomParent _ (Or.inl rfl) ε hε).1)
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

#print axioms exists_selectedWindowPrefix_atBand

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
