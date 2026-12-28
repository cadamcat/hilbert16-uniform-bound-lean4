import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.FilledAtlas
import Hilbert16.CleanRoom.Calculus.FormulaGerms
import Hilbert16.CleanRoom.Calculus.FringeReads
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.MemberReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.NodePays
import Hilbert16.CleanRoom.Calculus.NodeSizes
import Hilbert16.CleanRoom.Calculus.OldDemands
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.OldTransitions
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.PlaceReads
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SegmentTrials
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SheetCoverage
import Hilbert16.CleanRoom.Calculus.SheetGrowth
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TerminalJets
import Hilbert16.CleanRoom.Calculus.TestComparison
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The node of the last band

At the last band the outer sheet is the terminal one: the ordinary limit of the graph, read at every determination. Its derivatives are
bounded on compact sets of the ordinary room, and it solves the terminal equations. On the segment from it to the inner sheet the old
raw functions of the terminal depth are ordinary coefficients, bounded and holomorphic, and the equations are close to the limiting
Jacobian when the segment stays near the ordinary point.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,90–127,210–241,675–687,889–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)
open scoped Topology

/-! ### Ordinary parts -/

theorem ordinaryPart_segment {N k : ℕ} (a a' : ComplexSpace (N + k)) (t : ℝ) :
    ordinaryPart N k (segmentAt a a' t) = segmentAt (ordinaryPart N k a) (ordinaryPart N k a') t := by
  funext i
  simp only [segmentAt, ordinaryPart, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply]

theorem ordinaryPart_graphInput {n k q : ℕ} (y : ComplexSpace (n + k)) (v : ComplexSpace q) :
    ordinaryPart (n + q) k (ordinaryGraphInput y v) = Fin.append (fun j => y (Fin.castAdd k j)) v := by
  funext i
  simp only [ordinaryPart, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, ordinaryGraphInput, Fin.append_left]

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

/-! ### The terminal sheet -/

variable (G) in
theorem complexInput_split (t : ComplexSpace n) :
    Fin.append t (fun j => G.ordinary.complexInput t (Fin.natAdd n j)) = G.ordinary.complexInput t := by
  funext l
  refine Fin.addCases (fun i => ?_) (fun i => ?_) l
  · rw [Fin.append_left, G.ordinary.complex_source]
  · rw [Fin.append_right]

/-- Near a point of the terminal sheet its value is the unknown part of the ordinary limit. Source: `04-calculus.tex:90–109,675–687`. -/
theorem terminal_near {sign : Bool} {p : Fin (m + 1)} (hp : p = Fin.last m) {L : G.Lift} {y : ComplexSpace (n + k)}
    (s : VectorRepresentativeAt (G.atDepth sign p) L y) :
    ∀ᶠ y' in 𝓝 y, (fun j => y' (Fin.castAdd k j)) ∈ G.ordinary.complexDomain ∧
      (G.atDepth sign p).value s.representative y' = fun j => G.ordinary.complexInput (fun i => y' (Fin.castAdd k i)) (Fin.natAdd n j) := by
  subst hp
  filter_upwards [((G.atDepth sign (Fin.last m)).domain_open s.representative).mem_nhds s.contains] with y' hy'
  exact ⟨G.terminal_room sign _ y' hy', G.terminal_value sign _ y' hy'⟩

/-- The input of the terminal sheet is the ordinary limit. -/
theorem terminal_input {sign : Bool} {p : Fin (m + 1)} (hp : p = Fin.last m) {L : G.Lift} {y : ComplexSpace (n + k)}
    (s : VectorRepresentativeAt (G.atDepth sign p) L y) :
    ∀ᶠ y' in 𝓝 y, (fun j => y' (Fin.castAdd k j)) ∈ G.ordinary.complexDomain ∧
      ordinaryPart (n + q) k ((G.atDepth sign p).graphInput s.representative y') =
        G.ordinary.complexInput (fun i => y' (Fin.castAdd k i)) := by
  filter_upwards [terminal_near hp s] with y' h
  refine ⟨h.1, ?_⟩
  change ordinaryPart (n + q) k (ordinaryGraphInput y' ((G.atDepth sign p).value s.representative y')) = _
  rw [ordinaryPart_graphInput, h.2, complexInput_split]

/-- The derivatives of the terminal sheet are bounded over a compact set of the ordinary room. Source: `04-calculus.tex:90–109,407–415`. -/
theorem exists_terminal_jets {Z : Set (ComplexSpace n)} (compact : IsCompact Z) (inside : Z ⊆ G.ordinary.complexDomain) (d : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ sign {p : Fin (m + 1)}, p = Fin.last m → ∀ {L : G.Lift} {y : ComplexSpace (n + k)}
      (s : VectorRepresentativeAt (G.atDepth sign p) L y), (fun j => y (Fin.castAdd k j)) ∈ Z →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → ‖complexVectorJet w ((G.atDepth sign p).value s.representative) y‖ ≤ M := by
  classical
  have analytic (j : Fin q) : AnalyticOnNhd ℂ (fun t => G.ordinary.complexInput t (Fin.natAdd n j)) G.ordinary.complexDomain :=
    fun t ht => analyticAt_pi_iff.mp (G.ordinary.complex_analytic t ht) (Fin.natAdd n j)
  choose g smooth same using fun (j : Fin q) w => ordinary_jets (k := k) G.ordinary.complex_open (analytic j) w
  choose M hM using fun (j : Fin q) w => compact.exists_bound_of_continuousOn ((smooth j w).continuousOn.mono inside)
  let words := (List.finite_length_le (ComplexDerivativeSlot (n + k)) d).toFinset
  have pos : 0 ≤ ∑ j, ∑ w ∈ words, |M j w| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨_, pos, fun sign p hp L y s hy w hw => (pi_norm_le_iff_of_nonneg pos).mpr fun j => ?_⟩
  have germ : (fun y' => (G.atDepth sign p).value s.representative y' j) =ᶠ[𝓝 y]
      fun y' => G.ordinary.complexInput (ordinaryPart n k y') (Fin.natAdd n j) :=
    (terminal_near hp s).mono fun y' h => congrFun h.2 j
  change ‖complexIndependentJet w (fun y' => (G.atDepth sign p).value s.representative y' j) y‖ ≤ _
  rw [(jet_germ w germ).eq_of_nhds]
  have here : w ∈ words := (List.finite_length_le _ d).mem_toFinset.mpr hw
  refine (le_of_eq (congrArg norm (same j w y (inside hy)))).trans ?_
  calc ‖g j w (ordinaryPart n k y)‖ ≤ |M j w| := (hM j w _ hy).trans (le_abs_self _)
    _ ≤ ∑ w ∈ words, |M j w| := Finset.single_le_sum (f := fun w => |M j w|) (fun _ _ => abs_nonneg _) here
    _ ≤ ∑ j, ∑ w ∈ words, |M j w| :=
      Finset.single_le_sum (f := fun j => ∑ w ∈ words, |M j w|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)

/-! ### The equations at the terminal depth -/

section Equations

variable (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u))

/-- At the terminal depth the equations are read as their ordinary coefficients, at every determination.
Source: `04-calculus.tex:90–109,210–220`. -/
theorem terminal_equation {sign : Bool} {p : Fin (m + 1)} (hp : p = Fin.last m) (r : Fin q) {x : ComplexSpace ((n + q) + k)}
    (hx : ordinaryPart (n + q) k x ∈ coefficientRoom (packetAtlas symbols A (.equation r)) sign 0) (t : Tag) :
    x ∈ Reading.domain (At := sourceAtlas symbols A) (sign := sign) (p := p) (.equation r) 0 (.full t) ∧
      Reading.value (At := sourceAtlas symbols A) (sign := sign) (p := p) (.equation r) 0 (.full t) =ᶠ[𝓝 x]
        fun y => ((P.equation r).coefficient sign 0).value (ordinaryPart (n + q) k y) := by
  subst hp
  obtain ⟨rep, value⟩ := filled_leaf (packetAtlas symbols A (.equation r)) (nodes_pos S) sign 0 hx t
  let rep' : RepresentativeAt ((sourceAtlas symbols A (.equation r)).raw sign ⟨Fin.last m, 0⟩) t x := rep
  refine ⟨Reading.mem_full (At := sourceAtlas symbols A) (sign := sign) (p := Fin.last m) (s := .equation r) rep', ?_⟩
  refine (Reading.value_full (At := sourceAtlas symbols A) (sign := sign) (p := Fin.last m) (s := .equation r) rep').trans ?_
  refine (Filter.EventuallyEq.of_eq value).trans (Filter.EventuallyEq.of_eq (funext fun y => ?_))
  rfl

/-- At the terminal depth the equations of all unknowns, as one function. -/
theorem terminal_equations {sign : Bool} {p : Fin (m + 1)} (hp : p = Fin.last m) {x : ComplexSpace ((n + q) + k)}
    (hx : ∀ r, ordinaryPart (n + q) k x ∈ coefficientRoom (packetAtlas symbols A (.equation r)) sign 0) (t : Tag) :
    (fun x r => Reading.value (At := sourceAtlas symbols A) (sign := sign) (p := p) (.equation r) 0 (.full t) x) =ᶠ[𝓝 x]
      fun y r => ((P.equation r).coefficient sign 0).value (ordinaryPart (n + q) k y) := by
  filter_upwards [eventually_all.mpr fun r => (terminal_equation symbols A hp r (hx r) t).2] with y hy
  exact funext hy

/-- A terminal label is defined on the limiting sheet once the ordinary input is in the rooms of its finite old
labels and the limiting Jacobian has its margin. Source: `04-calculus.tex:90–109,889–906,943–977,1086–1105`. -/
theorem terminal_label_covered {clean : Bool} (positive : clean = true → A.tree.array.IsPositive)
    {c η : ℝ} (c0 : 0 < c) (η0 : 0 ≤ η) (regular : RegularBelow S (limitJacobian P) c η)
    {Z : Set (ComplexSpace (n + q))} {t : Finset (OldItem m q)} (over : LeavesOver symbols A clean (rawLabels t) Z)
    (margin : ∀ sign (x : ComplexSpace ((n + q) + k)), ordinaryPart (n + q) k x ∈ Z →
      ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
        ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value (ordinaryPart (n + q) k y)) x).comp
          (unknownInclusion n k q))‖ ≤ 1 / 2)
    {sign : Bool} {ν : Space m} {L : G.Lift} {y : ComplexSpace (n + k)}
    (covered : coverItems symbols A clean positive sign (PacketLabel.leaf m ν) ⊆ t)
    (s : VectorRepresentativeAt (G.atDepth sign (Fin.last m)) L y)
    (inRoom : G.ordinary.complexInput (ordinaryPart n k y) ∈ Z) :
    Nonempty (RepresentativeAt ((G.atDepth sign (Fin.last m)).pullback G.erase
      (labelRaw symbols A clean positive sign (PacketLabel.leaf m ν))) L y) := by
  classical
  let x := (G.atDepth sign (Fin.last m)).graphInput s.representative y
  have inZ : ordinaryPart (n + q) k x ∈ Z := by
    rw [show ordinaryPart (n + q) k x = G.ordinary.complexInput (ordinaryPart n k y) from
      (terminal_input rfl s).self_of_nhds.2]
    exact inRoom
  have rooms (a : Source m q × Space m) (ha : a ∈ coverSet symbols A clean positive sign (PacketLabel.leaf m ν)) :
      ordinaryPart (n + q) k x ∈ coefficientRoom (packetAtlas symbols A a.1) sign a.2 := by
    obtain ⟨_, label⟩ := coverSet_old symbols A clean positive sign (PacketLabel.leaf m ν) (Finset.mem_coe.mpr ha)
    have item : OldItem.raw a.1 (ofPrefix (Fin.last m) a.2) ∈ t :=
      covered (Finset.mem_image_of_mem (fun a => OldItem.raw a.1 (ofPrefix (Fin.last m) a.2)) ha)
    have h := over _ (mem_rawLabels item) sign label inZ
    rwa [prefixOf_ofPrefix] at h
  refine solvedRaw_covered symbols A clean positive (x := PacketLabel.leaf m ν) ⟨s, fun a ha => ?_, ?_⟩
  · exact ⟨(filled_leaf (packetAtlas symbols A a.1) (nodes_pos S) sign a.2 (rooms a ha) (G.erase L)).choose⟩
  · have eqRooms (r : Fin q) := rooms (.equation r, 0) (coverSet_equation symbols A clean positive sign (PacketLabel.leaf m ν) r)
    have equations (r : Fin q) := (terminal_equation symbols A (sign := sign) rfl r (eqRooms r) (G.erase L)).2
    have differentiable (r : Fin q) : DifferentiableAt ℂ
        (fun z => ((P.equation r).coefficient sign 0).value (ordinaryPart (n + q) k z)) x :=
      (((P.equation r).coefficient sign 0).analytic _ (coefficientRoom_subset _ _ _ (eqRooms r))).differentiableAt.comp x
        (ordinaryPart (n + q) k).differentiableAt
    have bound := regular symbols A sign (Fin.last m) (.full (G.erase L)) x _ equations
      (differentiableAt_pi.mpr fun r => (differentiable r).restrictScalars ℝ) (margin sign x inZ) fun r l => by
        rw [(wirtBar_congr (equations r) _).eq_of_nhds, wirtBar_holomorphic (differentiable r), norm_zero]
        exact η0
    intro h
    change zeroJacobian symbols A sign (Fin.last m) (.full (G.erase L)) x = 0 at h
    rw [h, norm_zero] at bound
    exact (not_le_of_gt c0) bound

end Equations

/-- A radius for the terminal Jacobian margin and an ordinary neighbourhood whose graph
image lies in that radius. Source: `04-calculus.tex:90–109,889–906,943–977`. -/
theorem exists_terminalServiceRoom :
    ∃ ρ > 0, (∀ sign (w : ComplexSpace ((n + q) + k)),
      ordinaryPart (n + q) k w ∈ closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2) ∧
      ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
        ∀ x ∈ near, G.ordinary.complexInput x ∈ ball (Blueprint.complexify (Fin.append b u)) ρ := by
  obtain ⟨r, r0, margin⟩ := exists_terminal_margin P
  let ρ := r / 2
  let near := G.ordinary.complexDomain ∩ G.ordinary.complexInput ⁻¹' ball (Blueprint.complexify (Fin.append b u)) ρ
  have ρ0 : 0 < ρ := half_pos r0
  refine ⟨ρ, ρ0, fun sign w hw => margin sign w (closedBall_subset_ball (half_lt_self r0) hw),
    near, G.ordinary.complex_analytic.continuousOn.isOpen_inter_preimage G.ordinary.complex_open isOpen_ball, ?_, fun _ hx => hx.2⟩
  refine ⟨G.ordinary.complex_contains, ?_⟩
  change G.ordinary.complexInput (fun j => (b j : ℂ)) ∈ ball (Blueprint.complexify (Fin.append b u)) ρ
  rw [G.ordinary.reality b G.ordinary.real_contains, G.ordinary.real_base]
  exact mem_ball_self ρ0

variable {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}

namespace SheetService

/-- The ordinary part of the input of a trial lies in the box of the trials. -/
theorem trial_in_box (X : SheetService G V mark branch J ρ O A N) (a : X.Index) :
    ordinaryPart (n + q) k (X.trials.input a) ∈ X.trials.box := by
  have dom := ((X.serving.actual.test a).room_ordinary_range (X.serving.usable a).1).1
  rw [X.serving.ordinary a, X.trials.tests.test_domain] at dom
  have e : ordinaryPart (n + q) k (X.trials.input a) = X.trials.tests.value a (X.trials.point a) := by
    funext l
    simp only [ordinaryPart, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, FrameTrials.input, Fin.append_left]
  rw [e]
  exact X.trials.range a dom

/-- The trial point itself lies in the old ordinary room, by service at that point.
Source: `04-calculus.tex:46–57,90–109,889–906`. -/
theorem trial_ordinary_in_request (X : SheetService G V mark branch J ρ O A N) (a : X.Index) :
    ordinaryPart (n + q) k (X.trials.input a) ∈ O.ordinary.larger := by
  rw [← X.serving.input_point a]
  change (fun l => ((X.serving.actual.test a).input (X.trials.point a)) (Fin.castAdd k l)) ∈ O.ordinary.larger
  simp only [PacketTest.input, Fin.append_left]
  exact ((X.serving.actual.test a).room_ordinary_range (X.serving.usable a).1).2

/-- A convex compact ordinary room contains the inputs of the terminal segment. Its radius and the terminal
Jacobian margin can be fixed before the controls; its intersection with the old room depends on the old answer.
Source: `04-calculus.tex:46–57,90–109,889–906,943–977`. -/
theorem exists_terminalReadRoom (X : SheetService G V mark branch J ρ O A N)
    {near : Set (ComplexSpace n)} {side : ℝ} {jets : ℕ} (follows : TrialControls G near O side jets c)
    (ρ0 : 0 < ρ) (graph_near : ∀ t ∈ near, t ∈ G.ordinary.complexDomain →
      G.ordinary.complexInput t ∈ ball (Blueprint.complexify (Fin.append b u)) ρ) :
    ∃ Z : Set (ComplexSpace (n + q)), Convex ℝ Z ∧ IsCompact Z ∧ Blueprint.complexify (Fin.append b u) ∈ Z ∧
      Z ⊆ closure O.ordinary.larger ∧ Z ⊆ closedBall (Blueprint.complexify (Fin.append b u)) ρ ∧
      (∀ a, ordinaryPart (n + q) k (X.trials.input a) ∈ Z) ∧
      ∀ t ∈ closure c.ordinary.larger, t ∈ G.ordinary.complexDomain ∧ G.ordinary.complexInput t ∈ Z := by
  let center := Blueprint.complexify (Fin.append b u)
  let Z := closure O.ordinary.larger ∩ closedBall center ρ
  refine ⟨Z, O.ordinary.larger_convex.closure.inter (convex_closedBall _ _),
    O.ordinary.larger_compact_closure.inter_right isClosed_closedBall,
    ⟨subset_closure (O.ordinary.closure_inside (subset_closure O.ordinary.contains_germ)), mem_closedBall_self ρ0.le⟩,
    inter_subset_left, inter_subset_right,
    fun a => ⟨subset_closure (X.trial_ordinary_in_request a), ball_subset_closedBall (X.box (X.trial_in_box a))⟩, ?_⟩
  obtain ⟨r, r0, ro, image⟩ := follows.room
  intro t ht
  obtain ⟨dom, inside⟩ := image t ht
  exact ⟨dom, subset_closure (ro ((ball_subset_ball (by linarith : r ≤ 8 * r)).trans ball_subset_closedBall inside)),
    ball_subset_closedBall (graph_near t (follows.close ht) dom)⟩

/-- Two adjacent sheets over a far point of the fringe of the last band, the outer one terminal, with the bounds which pay the demands
of their node. The segment between them stays in a convex compact set near the ordinary point.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,90–127,210–241,675–687,889–1004`. -/
theorem exists_terminal_reads (X : SheetService G V mark branch J ρ O A (N + 1)) (rules : GraphRules G)
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j) (low' : m + 6 ≤ O.taylorOrder)
    {symbols : OwningDerivativeSymbols S.context} {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)}
    {clean : Bool} {t : Finset (OldItem m q)} {d : ℕ} (le : N ≤ d) {H : RateThreshold m} {κ K p : ℝ} (K0 : 0 < K) (p0 : 0 < p)
    (paid : SourcesPaid symbols A₀ clean X.serving.actual X.old t d H κ K p) (common : CommonFar X.serving.actual H)
    (equations : ∀ r, OldItem.raw (.equation r) 0 ∈ t) {M K₀ p₀ : ℝ}
    (flat : ∀ l, FlatPaid X.serving.actual X.old (S.context.backgroundAtlas l) d H M K₀ p₀) {c₀ η η' : ℝ} (η0 : 0 < η) (η'0 : 0 ≤ η')
    (regular : RegularBelow S J c₀ η) (regular' : RegularBelow S (limitJacobian P) c₀ η') {δ α : ℝ} (δ0 : 0 < δ)
    {Z : Set (ComplexSpace (n + q))} (convex : Convex ℝ Z) (compact : IsCompact Z) (over : LeavesOver symbols A₀ clean (rawLabels t) Z)
    (margin : ∀ sign (w : ComplexSpace ((n + q) + k)), ordinaryPart (n + q) k w ∈ Z →
      (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
      ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
        ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value (ordinaryPart (n + q) k y)) w).comp
          (unknownInclusion n k q))‖ ≤ 1 / 2)
    (box : ∀ a, ordinaryPart (n + q) k (X.trials.input a) ∈ Z) (room : ∀ t ∈ closure c.ordinary.larger, t ∈ G.ordinary.complexDomain ∧ G.ordinary.complexInput t ∈ Z)
    (sign : Bool) (j : Fin m) (last : j.val + 1 = m) {next : X.Index → Bool → Fin m → Tag} {Z₁ : Finset (Source m q × FlagExponent m)}
    {β₁ K₁ : ℝ} (owners : ∀ l im, (Source.symbol j l im, 0) ∈ Z₁)
    (roots : StepsRead symbols A₀ clean X.serving.actual X.old next sign j Z₁ β₁ d H K₁ (Set.range X.trials.input)) :
    ∃ L K', ∀ {C' : PacketCore G.Lift F n b} (seed : ∀ i, PacketFlagEvaluation C' (A.test i)),
      (∀ sign j l, C'.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l)) →
      ∀ i z, z ∈ ((A.test i).geometry.room sign j).fringe → X.far.Ready (A.test i).path z.re → H.Ready (A.test i).path z.re →
        Far (A.test i).path L z.re → (∀ l, SameGermAt (C'.logarithm sign j l) ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z)) → ∀ T : G.Lift,
        ∃ g : GraphNode G sign j, g.point = (A.test i).input z ∧ g.lift = mark (A.test i).path.freeLog sign j ∧ g.nextLift = T ∧
          (g.toNode symbols A₀).scale = (((A.test i).geometry.determination sign j).scale j z).re ∧
          (∀ Y : Finset (Source m q × FlagExponent m), (∀ x ∈ Y, OldItem.raw x.1 x.2 ∈ t) →
            NodeReads symbols A₀ clean g (limitJacobian P) Y N δ α c₀ K') ∧
          ∀ (Z' : Finset (Source m q × FlagExponent m)) (β K₂ : ℝ),
            StepsRead symbols A₀ clean X.serving.actual X.old (fun _ _ _ => G.erase T) sign j Z' β d H K₂ (Set.range X.trials.input) →
            NodeTransitions symbols A₀ clean g Z' β N K₂ := by
  have deep := X.order_large
  obtain ⟨L₁, rate⟩ := X.exists_rate erased flat common δ0
  obtain ⟨L₃, small⟩ := exists_defects_small X.serving.actual X.serving.angular (by omega) p0 (div_pos η0 K0)
  obtain ⟨M₁, M₁0, leaves⟩ := exists_leaves_bound symbols A₀ compact over d
  obtain ⟨M₂, M₂0, outerJets⟩ := exists_terminal_jets (G := G) c.ordinary.larger_compact_closure (fun t ht => (room t ht).1) (N + 1)
  have jl : j.succ = Fin.last m := Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
  refine ⟨max L₁ L₃, max 1 (max X.size (max M₁ M₂)), fun {C'} seed logs i z hz far ready level germ T => ?_⟩
  let φ := (A.test i).path.freeLog
  let y := (A.test i).input z
  let r := (((A.test i).geometry.determination sign j).scale j z).re
  have r0 : 0 ≤ r := ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
  have below := BandRoom.fringe_subset_belowSide _ hz
  have height : 0 < signedHeight sign z := by
    have start := hz.1.1
    have collar := ((A.test i).geometry.room sign j).collar_small z.re start
    have width := ((A.test i).geometry.room sign j).collar_positive z.re start
    linarith [hz.2.1]
  obtain ⟨s, jets, close, inner⟩ := X.sheet i sign j z below height far
  have ordinary : (fun l => y (Fin.castAdd k l)) ∈ closure c.ordinary.larger := by
    have e : (fun l => y (Fin.castAdd k l)) = (A.test i).ordinary.value z := funext fun l => Fin.append_left _ _ _
    rw [e]
    exact subset_closure ((A.test i).room_ordinary_range hz.1).2
  obtain ⟨domain, inZ⟩ := room _ ordinary
  obtain ⟨s'⟩ : Nonempty (VectorRepresentativeAt (G.atDepth sign j.succ) T y) := by
    rw [jl]
    exact rules.terminal sign T y domain
  let x := (G.atDepth sign j.castSucc).graphInput s.representative y
  let x' := (G.atDepth sign j.succ).graphInput s'.representative y
  have outerZ : ordinaryPart (n + q) k x' ∈ Z := by
    have e := (terminal_input jl s').self_of_nhds.2
    change ordinaryPart (n + q) k ((G.atDepth sign j.succ).graphInput s'.representative y) ∈ Z
    rw [e]
    exact inZ
  have innerZ : ordinaryPart (n + q) k x ∈ Z := by
    obtain ⟨a, -, -, -, -, input⟩ := inner
    have h := box a
    rw [input] at h
    exact h
  have segZ (t₀ : ℝ) (ht : t₀ ∈ Icc (0 : ℝ) 1) : ordinaryPart (n + q) k (segmentAt x' x t₀) ∈ Z := by
    rw [ordinaryPart_segment]
    exact convex.add_smul_sub_mem outerZ innerZ ht
  have zeroLabel (sign : Bool) (d : ℕ) (r : Fin q) : (0 : FlagExponent m) ∈ readLabels symbols A₀ clean sign (.equation r) d :=
    ⟨zero_reached _ _ _, (nonnegExponents m).zero_mem⟩
  have rooms (w : ComplexSpace ((n + q) + k)) (hw : ordinaryPart (n + q) k w ∈ Z) (r₀ : Fin q) :
      ordinaryPart (n + q) k w ∈ coefficientRoom (packetAtlas symbols A₀ (.equation r₀)) sign 0 := by
    have h := over _ (mem_rawLabels (equations r₀)) sign (zeroLabel sign m r₀) hw
    rwa [prefixOf_zero] at h
  -- the inner sheet
  obtain ⟨f, value, rates, owned, trans, innerRegular⟩ : ∃ f : RepresentativeAt (S.context.logarithm sign j j) (G.erase (mark φ sign j)) x,
      f.value = ((A.test i).geometry.determination sign j).logarithm j z ∧
      (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d →
        ‖complexIndependentJet w (fun x => Complex.exp ((S.context.logarithm sign j j).value f.representative x)) x‖ ≤ Real.exp (δ * r)) ∧
      (∀ l im, x ∈ Reading.domain (At := sourceAtlas symbols A₀) (sign := sign) (p := j.castSucc) (.symbol j l im) 0
        (.full (G.erase (mark φ sign j)))) ∧
      (∀ (next' : X.Index → Bool → Fin m → Tag) (L' : Tag), (∀ a, next' a sign j = L') →
        ∀ (Z : Finset (Source m q × FlagExponent m)) (β K₂ : ℝ), StepsRead symbols A₀ clean X.serving.actual X.old next' sign j Z β d H K₂ (Set.range X.trials.input) →
        ∀ x₀ ∈ Z, Source.At (j.val + 1) x₀.1 → x₀.2 ∈ readLabels symbols A₀ clean sign x₀.1 j.val →
          ∃ T' : PrefixTruncation (sourceAtlas symbols A₀ x₀.1).tree sign j (prefixOf j.castSucc x₀.2) β, (∀ a ∈ T'.terms, a < max 0 β + 1) ∧
            StepAt ((sourceAtlas symbols A₀ x₀.1).raw sign ⟨j.castSucc, prefixOf j.castSucc x₀.2⟩)
              (fun a => (sourceAtlas symbols A₀ x₀.1).raw sign (PacketLabel.child j (prefixOf j.castSucc x₀.2) a)) (S.context.logarithm sign j j)
              (readTerms clean x₀.1 (prefixOf j.castSucc x₀.2) T'.terms) (G.erase (mark φ sign j)) L' x d
              (K₂ * Real.exp (-β * r))) ∧
      c₀ ≤ ‖zeroJacobian symbols A₀ sign j.castSucc (.full (G.erase (mark φ sign j))) x‖ := by
    obtain ⟨a, rfl, rfl, rfl, rfl, input⟩ := inner
    have here : X.Place a (X.trials.point a) := Or.inl rfl
    have input' := (X.serving.input_point a).trans input
    obtain ⟨f, value, rates⟩ := rate here (seed _) logs germ ready (level.mono (le_max_left _ _)) s input'
    have same := X.same_logarithms erased here (seed _) logs germ s input'
    refine ⟨f, value, rates, fun l im => ?_, fun next' L' follows Z β K₂ steps x₀ hx at' hν => ?_, ?_⟩
    · obtain ⟨T', _, r₀, _⟩ := roots a _ (owners l im) (Nat.lt_succ_self _) ⟨zero_reached _ _ _, (firstExponents _).zero_mem⟩
        (X.trials.point a) (X.serving.clearPoint a) (X.serving.above a _ hz.2.1) (X.serving.target_of_ready common a ready)
        ⟨a, (X.serving.input_point a).symm⟩
      rw [input', old, ← erased] at r₀
      have mem := Reading.mem_full (At := sourceAtlas symbols A₀) (sign := X.trials.sign a) (p := (X.trials.band a).castSucc) r₀
      rwa [prefixOf_zero] at mem
    · obtain ⟨T', bounded, step⟩ := steps a x₀ hx at' hν (X.trials.point a) (X.serving.clearPoint a) (X.serving.above a _ hz.2.1)
        (X.serving.target_of_ready common a ready) ⟨a, (X.serving.input_point a).symm⟩
      refine ⟨T', bounded, ?_⟩
      have scale : ((X.serving.actual.test a).geometry.determination (X.trials.sign a) (X.trials.band a)).scale (X.trials.band a) (X.trials.point a) =
        ((A.test (X.member a)).geometry.determination (X.trials.sign a) (X.trials.band a)).scale (X.trials.band a) (X.trials.point a) :=
          congrArg Complex.exp (same _)
      rw [input', follows, old, ← erased, scale] at step
      exact step
    · have bound (r : Fin q) := paid (.equation r) a (X.trials.sign a) (X.trials.band a) _
        (mem_itemLabels (equations r) trivial (zeroLabel _ _ r)) (X.trials.point a) (Place.admitted X here common ready) (Place.off X here)
      rw [input', old, ← erased, prefixOf_zero] at bound
      rw [← erased] at close
      refine regular.at_point symbols A₀ (fun r => ((source_bound symbols A₀).mp (bound r)).choose) close fun r l => ?_
      refine (((bound r).reading (At := sourceAtlas symbols A₀) (s := .equation r)).2 [] (Nat.zero_le _)).2 (unknownCoordinate n k l) |>.trans ?_
      refine (mul_le_mul_of_nonneg_left (small a _ _ _ (Place.below X here).1
        ((X.serving.shares a).far (level.mono (le_max_right _ _)))) K0.le).trans_eq ?_
      field_simp
  let g : GraphNode G sign j := ⟨y, mark φ sign j, T, s, s', f⟩
  have innerPoint : (g.toNode symbols A₀).inner g.point = x := by rw [GraphNode.toNode_inner]
  have scale : (g.toNode symbols A₀).scale = r := congrArg (fun v => (Complex.exp v).re) value
  have between (t₀ : ℝ) : (g.toNode symbols A₀).between t₀ g.point = segmentAt x' x t₀ := g.between_segment symbols A₀ t₀
  have K₁le : M₁ ≤ max 1 (max X.size (max M₁ M₂)) := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have K₂le : M₂ ≤ max 1 (max X.size (max M₁ M₂)) := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have sizeLe : X.size ≤ max 1 (max X.size (max M₁ M₂)) := (le_max_left _ _).trans (le_max_right _ _)
  have one : (1 : ℝ) ≤ max 1 (max X.size (max M₁ M₂)) := le_max_left _ _
  -- the equations on the segment
  have equationsAt (t₀ : ℝ) (ht : t₀ ∈ Icc (0 : ℝ) 1) := terminal_equations symbols A₀ (sign := sign) jl (rooms _ (segZ t₀ ht)) (G.erase T)
  have holomorphic (t₀ : ℝ) (ht : t₀ ∈ Icc (0 : ℝ) 1) (r₀ : Fin q) :
      DifferentiableAt ℂ (fun y => ((P.equation r₀).coefficient sign 0).value (ordinaryPart (n + q) k y)) (segmentAt x' x t₀) :=
    ((((P.equation r₀).coefficient sign 0).analytic _ ((margin sign _ (segZ t₀ ht)).1 r₀)).differentiableAt).comp _
      (ordinaryPart (n + q) k).differentiableAt
  refine ⟨g, rfl, rfl, rfl, scale, fun Y listed => ?_, fun Z' β K₂ steps x₀ hx at' hν => ?_⟩
  · refine ⟨⟨fun l im => ?_, fun r₀ => rules.solves symbols A₀ s r₀, fun r₀ => ?_⟩,
      fun w hw => (jets w hw).trans sizeLe, fun w hw => (outerJets sign jl s' ordinary w hw).trans K₂le, fun w hw => ?_,
      fun x₀ hx at' hν t₀ ht => ?_, ?_, fun t₀ ht => ?_, fun t₀ ht => ?_⟩
    · exact owned l im
    · -- the terminal sheet solves the equations
      have cont : ContinuousAt ((G.atDepth sign j.succ).graphInput s'.representative) y :=
        ((G.atDepth sign j.succ).graphInput_smooth s'.representative).continuousOn.continuousAt
          (((G.atDepth sign j.succ).domain_open _).mem_nhds s'.contains)
      have germ := (terminal_equation symbols A₀ (sign := sign) jl r₀ (rooms _ outerZ r₀) (G.erase T)).2
      filter_upwards [cont.eventually germ, terminal_input jl s'] with y' h1 h2
      rw [h1, h2.2]
      exact G.ordinary.equation sign r₀ _ h2.1
    · rw [innerPoint, scale]
      exact (rates w (hw.trans le)).trans (le_mul_of_one_le_left (Real.exp_pos _).le one)
    · rw [between, scale]
      have bound := leaves x₀ (mem_rawLabels (listed x₀ hx)) sign ((congrArg (fun d => x₀.2 ∈ readLabels symbols A₀ clean sign x₀.1 d) last).mp hν) j.succ jl (G.erase T) _ (segZ t₀ ht)
      refine bound.mono le ((K₁le.trans (le_mul_of_one_le_right (zero_le_one.trans one) (Real.one_le_exp (by positivity)))))
        (by positivity)
    · rw [innerPoint]
      exact innerRegular
    · rw [between]
      refine regular' symbols A₀ sign j.succ (.full (G.erase T)) _ _ (fun r₀ => (equationsAt t₀ ht).mono fun y hy => congrFun hy r₀)
        (differentiableAt_pi.mpr fun r₀ => (holomorphic t₀ ht r₀).restrictScalars ℝ) ?_ fun r₀ l => ?_
      · exact (margin sign _ (segZ t₀ ht)).2
      · have germ := (terminal_equation symbols A₀ (sign := sign) jl r₀ (rooms _ (segZ t₀ ht) r₀) (G.erase T)).2
        rw [(wirtBar_congr germ _).eq_of_nhds, wirtBar_holomorphic (holomorphic t₀ ht r₀), norm_zero]
        exact η'0
    · rw [between, (equationsAt t₀ ht).fderiv_eq]
      exact (margin sign _ (segZ t₀ ht)).2
  · obtain ⟨T', bounded, parent, child, log, bound⟩ := trans _ (G.erase T) (fun _ => rfl) Z' β K₂ steps x₀ hx at' hν
    rw [scale]
    have move : ∀ (x₁ : ComplexSpace ((n + q) + k)), x₁ = x → ∀ (parent : RepresentativeAt ((sourceAtlas symbols A₀ x₀.1).raw sign
          ⟨j.castSucc, prefixOf j.castSucc x₀.2⟩) (G.erase (mark φ sign j)) x)
        (child : ∀ a : readTerms clean x₀.1 (prefixOf j.castSucc x₀.2) T'.terms, RepresentativeAt ((sourceAtlas symbols A₀ x₀.1).raw sign
          (PacketLabel.child j (prefixOf j.castSucc x₀.2) a.val)) (G.erase T) x)
        (log : RepresentativeAt (S.context.logarithm sign j j) (G.erase (mark φ sign j)) x),
        (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
          ‖complexIndependentJet w (fun y => ((sourceAtlas symbols A₀ x₀.1).raw sign ⟨j.castSucc, prefixOf j.castSucc x₀.2⟩).value
              parent.representative y - ∑ a : readTerms clean x₀.1 (prefixOf j.castSucc x₀.2) T'.terms,
                Complex.exp (-(a.val : ℂ) * Complex.exp ((S.context.logarithm sign j j).value log.representative y)) *
                  ((sourceAtlas symbols A₀ x₀.1).raw sign (PacketLabel.child j (prefixOf j.castSucc x₀.2) a.val)).value
                    (child a).representative y) x‖ ≤ K₂ * Real.exp (-β * r)) →
        x₁ = (g.toNode symbols A₀).inner g.point →
        ∃ T : Finset ℝ, (g.toNode symbols A₀).Between clean x₀.1 x₀.2 β (max 0 β + 1) T ∧
          SmoothAt ((g.toNode symbols A₀).cutRemainder x₀.1 x₀.2 T) ((g.toNode symbols A₀).inner g.point) ∧
          ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
            ‖complexIndependentJet w ((g.toNode symbols A₀).cutRemainder x₀.1 x₀.2 T) ((g.toNode symbols A₀).inner g.point)‖ ≤
              K₂ * Real.exp (-β * r) := by
      rintro _ rfl parent child log bound e
      revert parent child log bound
      rw [e]
      exact fun parent child log bound => transition_read g hν T' bounded parent child log bound
    exact move x rfl parent child log (fun w hw => bound w (hw.trans le)) innerPoint.symm

end SheetService

#print axioms exists_terminal_jets
#print axioms terminal_input
#print axioms terminal_equation
#print axioms terminal_label_covered
#print axioms exists_terminalServiceRoom
#print axioms SheetService.trial_ordinary_in_request
#print axioms SheetService.exists_terminalReadRoom
#print axioms SheetService.exists_terminal_reads

end Hilbert16.CleanRoom.Series
