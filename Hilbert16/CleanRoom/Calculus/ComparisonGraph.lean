import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTrialResidualBound
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Square
import Hilbert16.RequestRooms.AngularRooms
/-!
# The inverse graph on comparison tubes

A regular square `K(S,t,x) = 0` of positive expressions has an actual real branch.
Fix an order above the old coherence orders, a broad comparison-tube order with
margin, and an identifying order, before any later finite request. Each finite request
chooses its working Taylor order, compact ordinary box inside the graph's ordinary rooms,
and angular controls before the family. Every controlled family of this working request
(its fixed angular rooms, the common flag control of a
controlled family, its Taylor controls, the actual real backgrounds as reference
backgrounds, and actual old free paths from the prescribed backstep) is admitted. After
admission the supplier chooses a common far threshold and an evaluation family with the
same free paths, ordinary tests, clocks and real backgrounds and with its own angular
rooms, reserved inside the old chart. The evaluation family is served at every point of
each member's full forward domain from the prescribed backstep at which its and the far
threshold's rate and gap inequalities hold and the real base point lies in the ordinary
box. The marks of the admitted members are part of the serving:

* the real input lies in the graph room, the first-band mark is the real one, and the
  composite real branch has common jet bounds and a common vanishing modulus;
* the old band equations, read by old sheets with the primitive determination of the
  member's mark (with the mark itself in the first band), cover the whole broad tube about
  the composite real Taylor center, contract there, have a residual of the working order at
  the working Taylor center and a unique root in the tube;
* the fixed graph represents that root with the member's mark, with bounded ordinary
  derivatives, decay after a free derivative, Taylor accuracy of its vertical path
  derivatives, a terminal sheet of the member at every usable target, and differentiated
  root seams on each owning fringe: against the next band's sheet, which is present there,
  and on the last band against the limiting analytic root.

On overlaps of two served evaluation families, tests on the same free path with the same
complex ordinary target and common real input jets through the identifying order have the
same old determination and the same local sheet, for any two requests and working orders.
Source: `04-calculus.tex:36–77,662–694,795–1004,1068–1087`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom system}

/-- The working orders of one finite request: the working Taylor order exceeds the
identifying order and is within the request's Taylor order, and the request's real jets
reach the identifying order and the working order with `r` further derivatives.
Source: `04-calculus.tex:825–858`. -/
def WorkingOrders (identify : ℕ) (W : PacketRequest m n k b) (N r : ℕ) : Prop :=
  identify < N ∧ identify ≤ W.jetOrder ∧ N + r + 2 ≤ W.jetOrder ∧ N ≤ W.taylorOrder

/-- The compact ordinary box of a request of the new chart lies in the graph's ordinary
rooms: its real points in the real room of the branch, and the whole box in the complex
domain of the limiting analytic root. Source: `04-calculus.tex:46–50,675–687,923–925`. -/
def BoxInside {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph system room branch) (W : PacketRequest m n k b) : Prop :=
  (∀ x : Space n, (fun l => (x l : ℂ)) ∈ closure W.ordinary.larger → x ∈ graph.ordinaryDomain) ∧
    closure W.ordinary.larger ⊆ graph.ordinary.complexDomain

/-- Choose the working controls for one demand before its controlled family. In particular,
the working box can shrink and the minimum side weight and jet orders can increase.
Source: `03-separation.tex:91–112,132–147`; `04-calculus.tex:223–231,795–855`. -/
def ComparisonRequestPrepared {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph system room branch) (identify : ℕ)
    (demand W : PacketRequest m n k b) (accuracy N r : ℕ) : Prop :=
  WorkingRequest demand W ∧ accuracy ≤ N ∧ WorkingOrders identify W N r ∧ BoxInside graph W

/-- The tests take their reference backgrounds from the actual real branch on the old room.
That room is available before the complex graph is chosen.
Source: `04-calculus.tex:675–687,795–811`. -/
def ChartReferences (branch : RealOrdinaryBranch room.problem) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) : Prop :=
  ∀ i (t : ℝ), (A.test i).workingAnchor - W.backstep ≤ t →
    packetRealSourcePath (A.test i) t ∈ room.problem.sourceDomain →
    (A.test i).path.referenceBackground t =
      system.context.realBackgroundFunction
        (realOrdinaryGraphInput (packetRealSourcePath (A.test i) t)
          (branch.value (packetRealSourcePath (A.test i) t)))

/-- A forward target with its real free inputs in the old chart and its ordinary input in
the stipulated box. Source: `04-calculus.tex:46–77,675–687,795–811,833–849`. -/
def ChartTarget (oldFree : Set (Space k)) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι)
    (far : RateThreshold m) (i : ι) (z : ℂ) : Prop :=
  ForwardTarget A far i z ∧
    (fun l => ((A.test i).ordinary.real_reference z.re l : ℂ)) ∈ W.ordinary.larger ∧
    packetFreeInput (packetRealSourcePath (A.test i) z.re) ∈ oldFree

section EvaluationFamily

variable {branch : RealOrdinaryBranch room.problem} {W : PacketRequest m n k b} {ι : Type}

/-- After admitting the caller's reference family, the supplier chooses the family it serves:
the actual tests keep the given independent inputs and choose their own angular rooms, which
the supplier reserves inside the old chart before solving. Each actual test may start
farther out on the same path; its prescribed backstep column lies at or before every ready
reference target, so every target is a forward column of the actual test.
The two real backgrounds agree where the old real branch supplies them. The old lifted
background at the solved point determines the actual angular background.
Source: `02-flags.tex:348–364,659–697,729–772,793–805`; `03-separation.tex:94–95,107–112`;
`04-calculus.tex:36–39,46–77,227–229,675–687,795–812,839–855,1068–1087`. -/
structure GraphEvaluationFamily (oldSource : Set (Space (n + k))) (oldFree : Set (Space k))
    (reference : ControlledPacketTests F b W ι) (far : RateThreshold m) where
  actual : ControlledPacketTests F b W ι
  free_log_eq : ∀ i, Set.EqOn (actual.test i).path.freeLog (reference.test i).path.freeLog
    ((actual.test i).path.domain ∩ (reference.test i).path.domain)
  ordinary_eq : ∀ i, (actual.test i).ordinary = (reference.test i).ordinary
  free_anchor_eq : ∀ i, (actual.test i).path.anchor = (reference.test i).path.anchor
  uncapped_anchor_eq : ∀ i, (actual.test i).path.uncappedAnchor = (reference.test i).path.uncappedAnchor
  anchor_le : ∀ i, (reference.test i).workingAnchor ≤ (actual.test i).workingAnchor
  real_background_eq : ∀ i (t : ℝ), (reference.test i).workingAnchor - W.backstep ≤ t →
    packetRealSourcePath (reference.test i) t ∈ oldSource →
    (actual.test i).path.referenceBackground t = (reference.test i).path.referenceBackground t
  ready : ∀ i z, ChartTarget oldFree reference far i z →
    (actual.test i).workingAnchor - W.backstep ≤ z.re ∧
      RateReady actual.threshold (actual.test i).path z.re ∧ far.Ready (actual.test i).path z.re

namespace GraphEvaluationFamily

variable {oldSource : Set (Space (n + k))} {oldFree : Set (Space k)}
  {reference : ControlledPacketTests F b W ι} {far : RateThreshold m}
  (B : GraphEvaluationFamily oldSource oldFree reference far)

/-- The tests have the same independent input on their common free continuation. -/
theorem input_eq (i : ι) {z : ℂ}
    (hz : z ∈ (B.actual.test i).path.domain ∩ (reference.test i).path.domain) :
    (B.actual.test i).input z = (reference.test i).input z := by
  simp only [PacketTest.input, B.free_log_eq i hz, B.ordinary_eq i]

/-- The free logarithms are continuous even on a boundary of the chosen
path domain. Each formula uses only later free nodes. In the capped
formula the denominator is a positive tuning times a complex exponential.
Source: `02-flags.tex:288–336,429–487`. -/
private theorem freeLog_continuous (P : FreePath F) (rules : FollowsFreeRules P) :
    Continuous P.freeLog := by
  obtain ⟨seq, q, B, tuning, rule⟩ := rules
  have coord : ∀ d : ℕ, ∀ l : Fin k, m - (F.freeNode l).val = d →
      Continuous (fun z => P.freeLog z l) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro l hd
      have later (r : Fin k) (lt : F.freeNode l < F.freeNode r) :
          Continuous (fun z => P.freeLog z r) := by
        apply ih (m - (F.freeNode r).val) _ r rfl
        change (F.freeNode l).val < (F.freeNode r).val at lt
        omega
      rcases rule l with last | step | tower
      · rw [show (fun z => P.freeLog z l) = Complex.exp from funext fun z => (last.2 z).1]
        exact Complex.continuous_exp
      · obtain ⟨next, succ, cases⟩ := step
        have hn := later next (by change (F.freeNode l).val < (F.freeNode next).val; omega)
        dsimp only at cases
        rcases cases with direct | capped
        · obtain ⟨_, _, _, formula⟩ := direct
          rw [funext formula]
          exact hn.add (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_id.sub continuous_const)))
        · obtain ⟨d, r, owner, pos, _, _, _, _, _, formula⟩ := capped
          let gap := Real.log (seq.scale q (F.freeNode l)) - Real.log (seq.scale q (F.freeNode next))
          let y₀ := tuning l * seq.scale q (F.freeNode r)
          let x₀ := y₀ * Real.log (y₀ / (y₀ - gap))
          let x := fun z : ℂ => (x₀ : ℂ) * Complex.exp (z - P.anchor)
          let y := fun z : ℂ => (tuning l : ℂ) * Complex.exp (P.freeLog z r)
          have hx : Continuous x := continuous_const.mul (Complex.continuous_exp.comp
            (continuous_id.sub continuous_const))
          have hy : Continuous y := continuous_const.mul
            (Complex.continuous_exp.comp (later r owner.2.2.1))
          have ne (z : ℂ) : y z ≠ 0 :=
            mul_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne') (Complex.exp_ne_zero _)
          have eq : (fun z => P.freeLog z l) =
              fun z => P.freeLog z next + y z * (1 - Complex.exp (-(x z / y z))) :=
            funext fun z => formula z
          rw [eq]
          exact hn.add (hy.mul (continuous_const.sub (Complex.continuous_exp.comp (hx.div hy ne).neg)))
      · obtain ⟨len, chain, r, _, first, last, edges, _, _, formula⟩ := tower
        have mono (i : Fin (len + 1)) : chain 0 ≤ chain i := by
          induction i using Fin.induction with
          | zero => exact le_rfl
          | succ i h => exact h.trans (edges i).2.1.le
        have lt : F.freeNode l < F.freeNode r := by
          have hr := mono (Fin.last len)
          rw [last] at hr
          change (chain 0).val ≤ (F.freeNode r).val at hr
          change (F.freeNode l).val < (F.freeNode r).val
          omega
        have iter (n : ℕ) : Continuous (fun z =>
            (Complex.exp^[n]) (Complex.exp (P.freeLog z r) ^ 2)) := by
          induction n with
          | zero => exact (Complex.continuous_exp.comp (later r lt)).pow 2
          | succ n h =>
            simp only [Function.iterate_succ_apply']
            exact Complex.continuous_exp.comp h
        rw [funext formula]
        exact ((iter (len - 1)).pow 2).add (continuous_const.mul
          (Complex.continuous_exp.comp (continuous_id.sub continuous_const)))
  exact continuous_pi fun l => coord _ l rfl

/-- The reference's worked ray contains the actual one. -/
theorem reference_late (i : ι) {t : ℝ} (late : (B.actual.test i).workingAnchor - W.backstep ≤ t) :
    (reference.test i).workingAnchor - W.backstep ≤ t :=
  (sub_le_sub_right (B.anchor_le i) _).trans late

/-- The real independent inputs agree throughout the actual worked ray. -/
theorem real_input_eq (i : ι) {t : ℝ} (late : (B.actual.test i).workingAnchor - W.backstep ≤ t) :
    packetRealSourcePath (B.actual.test i) t = packetRealSourcePath (reference.test i) t := by
  have equal : EqOn (fun s : ℝ => (B.actual.test i).path.freeLog s)
      (fun s : ℝ => (reference.test i).path.freeLog s) (Ioi t) := by
    intro s hs
    exact B.free_log_eq i ⟨(B.actual.test i).path.ray s
      (((B.actual.test i).path_backstep.trans late).trans_lt hs),
      (reference.test i).path.ray s
        (((reference.test i).path_backstep.trans (B.reference_late i late)).trans_lt hs)⟩
  have free : (B.actual.test i).path.freeLog t = (reference.test i).path.freeLog t :=
    equal.closure ((freeLog_continuous _ (B.actual.free_rules i)).comp Complex.continuous_ofReal)
      ((freeLog_continuous _ (reference.free_rules i)).comp Complex.continuous_ofReal)
      (show t ∈ closure (Ioi t) by simp only [closure_Ioi, mem_Ici, le_refl])
  simp only [packetRealSourcePath, B.ordinary_eq i, free]

/-- The evaluation family reads the same real background on the old real source. -/
theorem actualReferences (family : GraphEvaluationFamily room.problem.sourceDomain oldFree reference far)
    (h : ChartReferences branch reference) : ChartReferences branch family.actual := by
  intro i t late inside
  have refLate := family.reference_late i late
  rw [family.real_input_eq i late] at inside ⊢
  exact (family.real_background_eq i t refLate inside).trans (h i t refLate inside)

/-- Each ready reference column is a target of the actual tests as well. -/
theorem target {i : ι} {z : ℂ} (h : ChartTarget oldFree reference far i z) :
    ChartTarget oldFree B.actual far i z := by
  obtain ⟨late, actualReady, farReady⟩ := B.ready i z h
  refine ⟨⟨late, actualReady, farReady⟩, ?_, ?_⟩
  · rw [B.ordinary_eq i]
    exact h.2.1
  · rw [B.real_input_eq i late]
    exact h.2.2

/-- An actual test may not start after a ready reference target: its prescribed backstep
column lies at or before every such target. Source: `04-calculus.tex:36–39,46–53,66–75`. -/
theorem late_start_must_cover_targets {i : ι} {z : ℂ} (h : ChartTarget oldFree reference far i z)
    (late : z.re + W.backstep < (B.actual.test i).workingAnchor) : False := by
  have cover := (B.ready i z h).1
  linarith

end GraphEvaluationFamily

end EvaluationFamily

/-- The old band equations on a comparison tube, read by sheets: at every tube point one
old tag, with the primitive determination of the old mark (the mark itself in the first
band), reads all the old band raws there, and each coordinate of the tube equation is the germ
of the corresponding raw. Discarded inputs and the first-band room are as for a tube chart.
Source: `04-calculus.tex:662–673,816–817,839–855,889–925,998–1004`. -/
def TubeSheetChart (sign : Bool) (band : Fin m) (equation : ComplexTubeEquation (n + k) q)
    (oldMark : Tag) : Prop :=
  (∀ y x, (y, x) ∈ equation.tube → ∃ t : Tag,
    system.context.primitiveLift t = system.context.primitiveLift oldMark ∧
      (band = system.context.firstBand → t = oldMark) ∧
      ∀ i, ∃ r : RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) t
          (ordinaryGraphInput y x),
        (fun w => equation.equation w i) =ᶠ[𝓝 (y, x)]
          fun w => ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value r.representative
            (ordinaryGraphInput w.1 w.2)) ∧
  (band.val = 0 → equation.sourceDomain ⊆ equation.firstDomain) ∧
  ∀ y z, y ∈ equation.sourceDomain → z ∈ equation.sourceDomain →
    (∀ i : Fin n, y (Fin.castAdd k i) = z (Fin.castAdd k i)) →
    (∀ i : Fin k, band ≤ F.freeNode i → y (Fin.natAdd n i) = z (Fin.natAdd n i)) →
    ∀ x, (y, x) ∈ equation.tube →
      (z, x) ∈ equation.tube ∧ equation.equation (z, x) = equation.equation (y, x)

/-- At one target: the old band equations read by sheets of the old mark's primitive
determination on an open convex tube containing the broad comparison tube about the
composite real Taylor center; the complexified limiting Jacobian; the working Taylor trial at
the target, with its residual bound; and the unique contracted root on the tube.
Source: `04-calculus.tex:816–817,825–913,943–947`. -/
def TubeRootAt (branch : RealOrdinaryBranch room.problem)
    {R : PacketRequest m n k b} (test : PacketTest F n b R) (sign : Bool) (band : Fin m)
    (z : ℂ) (oldMark : Tag) (N broadOrder : ℕ) (broadRadius C : ℝ)
    (value : ComplexSpace (n + k) → ComplexSpace q) : Prop :=
  ∃ (equation : ComplexTubeEquation (n + k) q)
    (jacobian : ComplexSpace q ≃L[ℂ] ComplexSpace q) (trial : ComplexTubeTrial equation N)
    (residual : ComplexTrialResidualBound trial) (root : ComplexTubeRoot trial),
    TubeSheetChart (system := system) sign band equation oldMark ∧
    test.input z ∈ equation.sourceDomain ∧
    (∀ x, ‖x - branchTaylor branch.value test (broadOrder - 1) z‖ ≤
      broadRadius * |z.im| ^ broadOrder → (test.input z, x) ∈ equation.tube) ∧
    equation.linearization = jacobian.restrictScalars ℝ ∧
    (∀ v : Space q, jacobian (fun j => (v j : ℂ)) = fun j => (room.problem.linearization v j : ℂ)) ∧
    trial.reference (test.input z) = (fun t => branch.value (packetRealSourcePath test t)) ∧
    trial.anchor (test.input z) = z.re ∧ trial.height (test.input z) = z.im ∧
    trial.constant ≤ C ∧ residual.constant ≤ C ∧
    root.value =ᶠ[𝓝 (test.input z)] value

/-- One coordinate of a graph representative near its input. -/
def sheetCoordinate {Lift : Type} {levels : LiftedVectorFunction Lift (n + k) q} {lift : Lift}
    {y : ComplexSpace (n + k)} (rep : VectorRepresentativeAt levels lift y) (c : Fin q) :
    ComplexSpace (n + k) → ℂ :=
  fun y' => levels.value rep.representative y' c

/-- The limiting analytic root at the ordinary part of an independent input.
Source: `04-calculus.tex:923–925,1074–1075`. -/
def terminalCoordinate {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph system room branch) (c : Fin q) : ComplexSpace (n + k) → ℂ :=
  fun y => graph.ordinary.complexInput (fun a => y (Fin.castAdd k a)) (Fin.natAdd n c)

/-- One admitted family of a finite request is served by the fixed graph at all its
forward targets, with one common far threshold, constants, band marks and terminal marks.
The old determination of a band mark is that of the old equations whose contracted root on
the broad tube it represents; the first-band mark is the real one. A band has one mark along
each member. Source: `04-calculus.tex:46–77,675–694,825–1004`. -/
def ComparisonFamilyServed {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph system room branch) (broadOrder N r : ℕ)
    {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
    (far : RateThreshold m) (marks : ι → Bool → Fin m → graph.Lift)
    (terminal : ι → Bool → graph.Lift) (broadRadius C c : ℝ) (small : ℝ → VanishingModulus) : Prop :=
  -- the actual real branch on the forward real ray (`04-calculus.tex:675–687,847–849`)
  (∀ i sign (t : ℝ), ChartTarget system.context.freeDomain A far i t →
    packetRealSourcePath (A.test i) t ∈ graph.realDomain ∧
    marks i sign system.context.firstBand = graph.realLift (packetRealSourcePath (A.test i) t) ∧
    ∀ a, a ≤ N → ∀ l : Fin q,
      ‖realJet a (fun v => ((branch.value (packetRealSourcePath (A.test i) v) l : ℝ) : ℂ)) t‖ ≤ C ∧
      (0 < a → ∀ L : ℝ, |t - (A.test i).path.anchor| ≤ L →
        ‖realJet a (fun v => ((branch.value (packetRealSourcePath (A.test i) v) l : ℝ) : ℂ)) t‖ ≤
          (small L).value t)) ∧
  -- the contracted root on the broad tube and its graph representative
  -- (`04-calculus.tex:825–925`)
  (∀ i sign (j : Fin m) z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
    ChartTarget system.context.freeDomain A far i z →
    ∃ rep : VectorRepresentativeAt (graph.atDepth sign j.castSucc) (marks i sign j)
        ((A.test i).input z),
      TubeRootAt branch (A.test i) sign j z (graph.erase (marks i sign j)) N broadOrder
        broadRadius C ((graph.atDepth sign j.castSucc).value rep.representative)) ∧
  -- bounded ordinary derivatives of the new sheets (`04-calculus.tex:948–957`)
  (∀ word ∈ W.derivatives, OrdinaryDerivativeWord word →
    ∀ i sign (j : Fin m) z, z ∈ usablePacketBand (A.test i) sign j → ChartTarget system.context.freeDomain A far i z →
    ∀ (rep : VectorRepresentativeAt (graph.atDepth sign j.castSucc) (marks i sign j)
        ((A.test i).input z)) (l : Fin q),
      ‖complexIndependentJet word (sheetCoordinate rep l) ((A.test i).input z)‖ ≤ C) ∧
  -- decay after a free derivative with earliest index `l` (`04-calculus.tex:957–961`)
  (∀ word ∈ W.derivatives, ∀ l : Fin k, EarliestFreeDerivative (F := F) word l →
    ∀ weight η : ℝ, 0 < η → ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign (j : Fin m), j ≤ F.freeNode l → ∀ z, z ∈ usablePacketBand (A.test i) sign j →
        ChartTarget system.context.freeDomain A far i z → H.Ready (A.test i).path z.re →
        ∀ (rep : VectorRepresentativeAt (graph.atDepth sign j.castSucc) (marks i sign j)
            ((A.test i).input z)) (c' : Fin q),
          Real.exp (weight * (A.test i).path.referenceLog (F.freeNode l) z.re) *
            ‖complexIndependentJet word (sheetCoordinate rep c') ((A.test i).input z)‖ ≤ η) ∧
  -- Taylor accuracy of the vertical path derivatives (`04-calculus.tex:664–669,994–996`)
  (∀ i sign (j : Fin m) z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
    ChartTarget system.context.freeDomain A far i z →
    ∀ (rep : VectorRepresentativeAt (graph.atDepth sign j.castSucc) (marks i sign j)
        ((A.test i).input z)) (a : ℕ), a ≤ r → ∀ l : Fin q,
      ‖iteratedDeriv a (fun s : ℝ =>
          sheetCoordinate rep l ((A.test i).input ((z.re : ℂ) + (s : ℂ) * Complex.I))) z.im -
        iteratedDeriv a (fun s : ℝ =>
          branchTaylor branch.value (A.test i) (N - 1) ((z.re : ℂ) + (s : ℂ) * Complex.I) l) z.im‖ ≤
        C * |z.im| ^ (N - a)) ∧
  -- The limiting analytic sheet at the terminal edge (`04-calculus.tex:923–925`).
  (∀ i sign (j : Fin m) z, j.val + 1 = m →
    z ∈ ((A.test i).geometry.room sign j).fringe → ChartTarget system.context.freeDomain A far i z →
    Nonempty (VectorRepresentativeAt (graph.atDepth sign (Fin.last m)) (terminal i sign)
      ((A.test i).input z))) ∧
  -- on the owning fringe the next band's sheet is present; differentiated root seams against
  -- it, and on the last band against the limiting analytic root
  -- (`04-calculus.tex:923–925,971–996`)
  ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).fringe → ChartTarget system.context.freeDomain A far i z →
    (∀ h : j.val + 1 < m,
      Nonempty (VectorRepresentativeAt (graph.atDepth sign (⟨j.val + 1, h⟩ : Fin m).castSucc)
        (marks i sign ⟨j.val + 1, h⟩) ((A.test i).input z))) ∧
    ∀ word ∈ W.derivatives,
      ∀ (rep : VectorRepresentativeAt (graph.atDepth sign j.castSucc) (marks i sign j)
        ((A.test i).input z)) (l : Fin q),
      ∃ (t : Tag) (logarithm : RepresentativeAt (system.context.logarithm sign j j) t
          (ordinaryGraphInput ((A.test i).input z) rep.value)),
        system.context.primitiveLift t = graph.primitiveLift (marks i sign j) ∧
        (j = system.context.firstBand → t = graph.erase (marks i sign j)) ∧
        let error := C * Real.exp (-c * (Complex.exp logarithm.value).re)
        (∀ (h : j.val + 1 < m)
            (rep' : VectorRepresentativeAt (graph.atDepth sign (⟨j.val + 1, h⟩ : Fin m).castSucc)
              (marks i sign ⟨j.val + 1, h⟩) ((A.test i).input z)),
          ‖complexIndependentJet word (fun y => sheetCoordinate rep l y - sheetCoordinate rep' l y)
              ((A.test i).input z)‖ ≤ error) ∧
        (j.val + 1 = m →
          ‖complexIndependentJet word (fun y => sheetCoordinate rep l y - terminalCoordinate graph l y)
              ((A.test i).input z)‖ ≤ error)

/-- Two served members on the same free path with a common complex ordinary target and
the identifying real jets have a common old primitive determination and new local sheet.
Source: `04-calculus.tex:223–231,927–939`. -/
def ComparisonOverlap {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph system room branch) (identify : ℕ)
    {W W' : PacketRequest m n k b} {ι ι' : Type}
    (A : ControlledPacketTests F b W ι) (A' : ControlledPacketTests F b W' ι')
    (far far' : RateThreshold m) (marks : ι → Bool → Fin m → graph.Lift)
    (marks' : ι' → Bool → Fin m → graph.Lift) : Prop :=
  ∀ i i' sign (j : Fin m) z, z ∈ usablePacketBand (A.test i) sign j →
    z ∈ usablePacketBand (A'.test i') sign j →
    ChartTarget system.context.freeDomain A far i z → ChartTarget system.context.freeDomain A' far' i' z →
    TestsJetEquivalent identify (A.test i) (A'.test i') z →
    graph.primitiveLift (marks i sign j) = graph.primitiveLift (marks' i' sign j) ∧
    ∀ (rep : VectorRepresentativeAt (graph.atDepth sign j.castSucc) (marks i sign j)
        ((A.test i).input z))
      (rep' : VectorRepresentativeAt (graph.atDepth sign j.castSucc) (marks' i' sign j)
        ((A'.test i').input z)),
      (graph.atDepth sign j.castSucc).value rep.representative =ᶠ[𝓝 ((A.test i).input z)]
        (graph.atDepth sign j.castSucc).value rep'.representative

/-- Each member runs on an actual old free path: on its whole forward ray from the
prescribed backstep, its real free input lies in the old real free room. A request is
available sufficiently far on such a path, from a member-dependent start.
Source: `04-calculus.tex:36–42,46–57,73–74,795–811`. -/
def OldFreePaths {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι) : Prop :=
  ∀ i (t : ℝ), (A.test i).workingAnchor - W.backstep ≤ t →
    packetFreeInput (packetRealSourcePath (A.test i) t) ∈ system.context.freeDomain

/-- A family is slow on its whole forward range: the real jets of positive order, through the Taylor order of the
request, of the ordinary references of all members have one vanishing modulus from each member's backstep on.
Source: `04-calculus.tex:660–664,690–696,735–760`. -/
def SlowForward {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι) : Prop :=
  ∃ μ : VanishingModulus, ∀ i j a, 0 < a → a ≤ W.taylorOrder → ∀ u : ℝ,
    (A.test i).workingAnchor - W.backstep ≤ u →
      ‖realJet a (fun v => ((A.test i).ordinary.real_reference v j : ℂ)) u‖ ≤ μ.value u

/-- An admitted family of a request of the new chart: a controlled family in its fixed
angular rooms, with the common flag control of a controlled family, its Taylor controls,
and the actual real backgrounds as reference backgrounds, running on actual old free paths
with small tunings, slow on its whole forward range, explicit from its working starts: each free path follows the
explicit rules from a column before the start of its forward range, and with the consecutive floor ready after its
common starts. Each is a property
of the family that the source gives every controlled family of the new chart which the solve step serves.
Source: `02-flags.tex:288–336,389–404,429–487`; `03-separation.tex:91–112`;
`04-calculus.tex:34–57,73–74,660–664,735–760,795–811`. -/
def AdmittedFamily (branch : RealOrdinaryBranch room.problem) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) : Prop :=
  A.InAngularRooms ∧ Blueprint.FamilyCapControl A.test ∧
    Nonempty (OrdinaryTaylorControl A W.taylorOrder) ∧ ChartReferences branch A ∧
    OldFreePaths (system := system) A ∧ (∀ i, TunedFreeRules (A.test i).path) ∧ SlowForward A ∧
    (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep)) ∧ FloorAfterStarts A

/-- A family without ordinary coordinates is slow on its forward range. -/
theorem slowForward_of_empty {b₀ : Space 0} {W : PacketRequest m 0 k b₀} {ι : Type}
    (A : ControlledPacketTests F b₀ W ι) : SlowForward A :=
  ⟨⟨fun _ => 0, fun _ => le_rfl, tendsto_const_nhds⟩, fun _ j => j.elim0⟩

/-- A family with at most one logarithm has the consecutive floor ready: it has no consecutive gap. -/
theorem floorAfterStarts_of_le_one (small : m ≤ 1) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) : FloorAfterStarts A := by
  intro i v _ e he
  obtain ⟨t, -⟩ := List.mem_ofFn.mp he
  exact absurd t.isLt (by omega)

/-- The served family runs on the same old free paths as the admitted reference. -/
theorem GraphEvaluationFamily.actualOldFreePaths {oldSource : Set (Space (n + k))}
    {W : PacketRequest m n k b} {ι : Type} {reference : ControlledPacketTests F b W ι}
    {far : RateThreshold m} (family : GraphEvaluationFamily oldSource system.context.freeDomain reference far)
    (h : OldFreePaths (system := system) reference) : OldFreePaths (system := system) family.actual := by
  intro i t late
  rw [family.real_input_eq i late]
  exact h i t (family.reference_late i late)

/-- Continue each test on the given graph. The determination belongs to its lifted
continuation and is shared by all numerical uses of that test.
Source: `04-calculus.tex:95–100,223–231,927–939,998–1004`. -/
structure ComparisonMarking (F : FlagSignature m k) (b : Space n) (Lift : Type) where
  band : ∀ {W : PacketRequest m n k b}, PacketTest F n b W → Bool → Fin m → Lift
  terminal : ∀ {W : PacketRequest m n k b}, PacketTest F n b W → Bool → Lift

/-- Fix the identifying orders and the lifted continuation before the requests, and a positive
ceiling of the angles after the accuracy, the order of the comparison and a bound of the lengths
of the words. For each demand with its words below the bound and its angles below the ceiling
choose sufficiently deep working orders and a box and angular controls. After admitting a
controlled family, choose its evaluation family and serve it. The compared sheets agree on
ready overlaps of served evaluation families for any two working orders.
Source: `04-calculus.tex:36–77,662–694,795–1004,1068–1087`. -/
def ComparisonGraphMarked {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph system room branch) (previous broadOrder identify : ℕ)
    (marking : ComparisonMarking F b graph.Lift) : Prop :=
    system.contextData.coherenceOrder ≤ previous ∧ (∀ i, (P.data i).coherenceOrder ≤ previous) ∧
    previous + 2 < broadOrder ∧ broadOrder ≤ identify ∧
      (∀ accuracy r T : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
        ∀ demand : PacketRequest m n k b, OrdinaryRequirementsAtGerm demand →
          (∀ word ∈ demand.derivatives, word.length ≤ T) →
          (∀ j, demand.maximumJoinEpsilon j ≤ ceiling j) →
          ∃ (W : PacketRequest m n k b) (N : ℕ),
            ComparisonRequestPrepared graph identify demand W accuracy N r ∧
            ∀ (ι : Type) (A : ControlledPacketTests F b W ι), AdmittedFamily branch A →
              ∃ (far : RateThreshold m) (broadRadius C c : ℝ) (small : ℝ → VanishingModulus)
                (B : GraphEvaluationFamily room.problem.sourceDomain system.context.freeDomain A far),
                CommonFar A far ∧ 0 < broadRadius ∧ 0 < C ∧ 0 < c ∧
                ComparisonFamilyServed graph broadOrder N r B.actual far (fun i => marking.band (A.test i))
                  (fun i => marking.terminal (A.test i))
                  broadRadius C c small) ∧
      ∀ (W W' : PacketRequest m n k b) (N r N' r' : ℕ),
        WorkingOrders identify W N r → BoxInside graph W →
        WorkingOrders identify W' N' r' → BoxInside graph W' →
        ∀ (ι : Type) (A : ControlledPacketTests F b W ι)
          (ι' : Type) (A' : ControlledPacketTests F b W' ι'),
          AdmittedFamily branch A → AdmittedFamily branch A' →
          ∀ (far far' : RateThreshold m) (broadRadius C c broadRadius' C' c' : ℝ)
            (small small' : ℝ → VanishingModulus)
            (B : GraphEvaluationFamily room.problem.sourceDomain system.context.freeDomain A far)
            (B' : GraphEvaluationFamily room.problem.sourceDomain system.context.freeDomain A' far'),
            ComparisonFamilyServed graph broadOrder N r B.actual far (fun i => marking.band (A.test i))
              (fun i => marking.terminal (A.test i)) broadRadius C c small →
            ComparisonFamilyServed graph broadOrder N' r' B'.actual far' (fun i => marking.band (A'.test i))
              (fun i => marking.terminal (A'.test i)) broadRadius' C' c' small' →
            ComparisonOverlap graph identify B.actual B'.actual far far' (fun i => marking.band (A.test i))
              (fun i => marking.band (A'.test i))

/-- The given graph with its fixed comparison orders and lifted continuation.
Source: `04-calculus.tex:223–231,821–855,927–939,998–1004`. -/
def ComparisonGraphWith {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph system room branch) (previous broadOrder identify : ℕ) : Prop :=
  ∃ marking : ComparisonMarking F b graph.Lift, ComparisonGraphMarked graph previous broadOrder identify marking

/-- The fixed graph: some orders, fixed before every later finite request, for which the
graph is a comparison graph.
Source: `04-calculus.tex:46–77,662–694,795–1004,1068–1087`. -/
def ComparisonGraph {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph system room branch) : Prop :=
  ∃ previous broadOrder identify : ℕ, ComparisonGraphWith graph previous broadOrder identify

#print axioms WorkingOrders
#print axioms BoxInside
#print axioms ChartReferences
#print axioms ChartTarget
#print axioms TubeRootAt
#print axioms ComparisonFamilyServed
#print axioms ComparisonOverlap
#print axioms FloorAfterStarts
#print axioms AdmittedFamily
#print axioms floorAfterStarts_of_le_one
#print axioms ComparisonGraphWith
#print axioms ComparisonGraph
#print axioms GraphEvaluationFamily
#print axioms GraphEvaluationFamily.reference_late
#print axioms GraphEvaluationFamily.real_input_eq
#print axioms GraphEvaluationFamily.target
#print axioms GraphEvaluationFamily.late_start_must_cover_targets

end Hilbert16.CleanRoom
