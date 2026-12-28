import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SelectedScalarLaterPrecision
import Hilbert16.CleanRoom.Calculus.TerminalRequestSchedule
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelReads
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedWindowLifts
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
/-! # The common fixed window for a selected negative label

Source: 03-separation.tex:91–112,1211–1299,1335–1392;
04-calculus.tex:46–77,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "H" => (P.windowTrackedHistories service regime within)

set_option maxHeartbeats 6500000 in
/-- Read the actual raw at an earlier label of a first-negative prefix.
The width of the point lift pays the whole finite advance from the
original working cut to the donor estimate. -/
theorem exists_first_window_working_label_values (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (precise : ∀ (answer : P.answers.Answer) (R : PacketRequest m n k b) (eps extra : Fin m → ℝ),
      (∀ j, 0 < eps j) → (∀ j, 0 < extra j) →
      LaterRequestExtension (P.answers.working answer) R →
      OrdinaryRoomFits C ((P.answers.working answer).withRoom R.ordinary) R → P.answers.PreciseLaterAt answer R eps extra)
    (L₀ : PacketRequest m n k b) (joinless : L₀.retainedJoins = ∅)
    (positive : C.tree.array.IsPositive) (ν : Retest.FlagExponent m)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (coefficients : prefixCoefficients (exponentCoordinates m ν) p = Fin.init α)
    (hc : α (Fin.last p.val) ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (fit : ChainRootFitsAt C (P.answers.working (P.first L₀)) ν)
    (cap : Fin m → ℝ) (cap0 : ∀ j, 0 < cap j)
    (windowService : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (orders : ∀ R, 10 ≤ (P.plan R).working.taylorOrder) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
      (lead angle weight decay : ℝ), IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧
      WindowNegativeLabelValues V.mark U jets side ceil lead angle weight V.power decay sign p α V.carrier := by
  let a := P.first L₀
  let R := P.answers.working a
  let ell := exponentCoordinates m ν
  let root := firstLeafRootRequest F R ell
  have rootFits : OrdinaryRoomFits C (R.withRoom root.ordinary) root := firstLeafRootRequest_roomFits R ell fit.1
  refine exists_window_working_label_values (within := within) later targets probes order coherence a
    ((P.joins L₀).trans joinless) positive ν negative sign p hp α coefficients hc R.ordinary (within.1 L₀)
    (windowLifts_first_withGeometry P service regime within windowService backgrounds orders L₀) cap cap0
    (precise a root _ cap R.maximumJoinEpsilon_positive cap0 (firstLeafRootRequest_extension F R ell) rootFits)
    ?_ windowService backgrounds
  intro answer j hj held room t ht eps eps0 _ ε ε0
  have nonterminal : j.val + 1 < m := (Nat.add_le_add_right (Fin.le_def.mp hj) 1).trans_lt hp
  exact precise answer _ eps (fun l => min (cap l) ε) eps0 (fun l => lt_min (cap0 l) ε0)
    (childRequestAt_extension _ j _ held t 1 one_pos) (fit.2 j nonterminal _ room t ht 1 one_pos).1

set_option maxHeartbeats 6500000 in
/-- Read the actual raw at an earlier label of a first-negative prefix.
The width of the point lift pays the whole finite advance from the
original working cut to the donor estimate. -/
theorem exists_first_window_working_label_values_from (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (precise : ∀ (answer : P.answers.Answer) (R : PacketRequest m n k b) (eps extra : Fin m → ℝ),
      (∀ j, 0 < eps j) → (∀ j, 0 < extra j) →
      LaterRequestExtension (P.answers.working answer) R →
      OrdinaryRoomFits C ((P.answers.working answer).withRoom R.ordinary) R → P.answers.PreciseLaterAt answer R eps extra)
    (L₀ : PacketRequest m n k b) (joinless : L₀.retainedJoins = ∅)
    (positive : C.tree.array.IsPositive) (ν : Retest.FlagExponent m)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (coefficients : prefixCoefficients (exponentCoordinates m ν) p = Fin.init α)
    (hc : α (Fin.last p.val) ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (fit : ChainRootFitsAt C (P.answers.working (P.first L₀)) ν)
    (cap : Fin m → ℝ) (cap0 : ∀ j, 0 < cap j)
    (windowService : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (orders : ∀ R, 10 ≤ (P.plan R).working.taylorOrder) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (ceil : Fin m → ℝ)
      (lead angle weight decay : ℝ), IsOpen U ∧ complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧
      WindowNegativeLabelValuesFrom V.mark U jets side ceil lead angle weight V.power decay sign p α V.carrier := by
  let a := P.first L₀
  let R := P.answers.working a
  let ell := exponentCoordinates m ν
  let root := firstLeafRootRequest F R ell
  have rootFits : OrdinaryRoomFits C (R.withRoom root.ordinary) root := firstLeafRootRequest_roomFits R ell fit.1
  refine exists_window_working_label_values_from (within := within) later targets probes order coherence a
    ((P.joins L₀).trans joinless) positive ν negative sign p hp α coefficients hc R.ordinary (within.1 L₀)
    (windowLifts_first_withGeometry P service regime within windowService backgrounds orders L₀) cap cap0
    (precise a root _ cap R.maximumJoinEpsilon_positive cap0 (firstLeafRootRequest_extension F R ell) rootFits)
    ?_ windowService backgrounds
  intro answer j hj held room t ht eps eps0 _ ε ε0
  have nonterminal : j.val + 1 < m := (Nat.add_le_add_right (Fin.le_def.mp hj) 1).trans_lt hp
  exact precise answer _ eps (fun l => min (cap l) ε) eps0 (fun l => lt_min (cap0 l) ε0)
    (childRequestAt_extension _ j _ held t 1 one_pos) (fit.2 j nonterminal _ room t ht 1 one_pos).1

#print axioms exists_first_window_working_label_values
#print axioms exists_first_window_working_label_values_from

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
