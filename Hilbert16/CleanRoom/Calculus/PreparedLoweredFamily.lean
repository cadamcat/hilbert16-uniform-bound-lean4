import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoveredOrdinaryFamily
import Hilbert16.CleanRoom.Calculus.EvaluationFamilySum
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LoweredFamily
import Hilbert16.CleanRoom.Calculus.LoweredTests
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.PreparedBefore
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeFringe
import Hilbert16.CleanRoom.Calculus.PreparedBeforeReserve
import Hilbert16.CleanRoom.Calculus.PreparedLoweredCover
import Hilbert16.CleanRoom.Calculus.PreparedPersistentRateThreshold
import Hilbert16.CleanRoom.Calculus.PreparedReferenceEvaluation
import Hilbert16.CleanRoom.Calculus.PreparedTrialRates
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowComparisonAdmission
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Prepared families of side power two
Source: 02-flags.tex:581–619,636–697; 04-calculus.tex:46–77,795–812.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {Q : PacketRequest m n k b} {ι : Type}

/-- When all reading side powers exceed the outer power, select earlier
rooms of power two on the prepared continuation. At the reading cut use
the same geometry and the original ordinary tests. -/
theorem exists_loweredPreparedWindowFamily (G : SheetGraph X L weight)
    (A : ControlledPacketTests F b Q ι) (order : 2 ≤ Q.jetOrder) (taylor : 7 ≤ Q.taylorOrder)
    (shape : LeftSlack.BlockShape F) (admitted : WindowAdmittedFamily G.branch A)
    (large : ∀ i, G.outer < (A.test i).geometry.sidePower)
    {reserve : ℝ} (reserve0 : 0 ≤ reserve) {reserveLarge : 0 ≤ reserve + 2}
    (earlier : PreparedBeforeData A (reserve + 2) reserveLarge) :
    ∃ (H : RateThreshold m)
      (V : GraphEvaluationFamily G.actual.problem.sourceDomain S.context.freeDomain A H),
      CommonFar A H ∧ WindowAdmittedFamily G.branch V.actual ∧
      (SlowForward A → SlowForward V.actual) ∧ V.KeepsComparisons ∧
      (∀ i, (V.actual.test i).geometry.sidePower = 2) ∧
      ∃ prepared : PreparedBeforeData V.actual reserve reserve0, prepared.RetainsFringe := by
  classical
  let P := earlier.smallerReserve reserve0 (le_add_of_nonneg_right (by norm_num))
  let R := Q.withBackstep (Q.backstep + reserve) (le_add_of_nonneg_right reserve0)
  have fit : Q.Refines R :=
    ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
      subset_rfl, le_rfl, le_rfl, le_add_of_nonneg_right reserve0, subset_rfl, subset_rfl, fun _ h => h⟩
  obtain ⟨⟨pA, guardA, angularA⟩, control, refs, free, _, _⟩ := admitted
  obtain ⟨pE, guardE, angularE⟩ := P.angular
  let p : AngularParameters m :=
    ⟨max pA.side pE.side, fun j => min (Q.maximumJoinEpsilon j) (max (pA.epsilon j) (pE.epsilon j))⟩
  have guard : Q.minimumSideWeight ≤ p.side := guardA.trans (le_max_left _ _)
  have sideA (i : ι) : (A.test i).geometry.sideWeight ≤ p.side :=
    (angularA i).2.1.le.trans (le_max_left _ _)
  have sideE (i : ι) : (P.reference.test i).geometry.sideWeight ≤ p.side :=
    (angularE i).2.1.le.trans (le_max_right _ _)
  have joinA (i : ι) (j : Fin m) : (A.test i).geometry.epsilon j ≤ p.epsilon j :=
    le_min ((A.test i).join_epsilon_guard j) (((angularA i).1 j).le.trans (le_max_left _ _))
  have joinE (i : ι) (j : Fin m) : (P.reference.test i).geometry.epsilon j ≤ p.epsilon j :=
    le_min ((P.reference.test i).join_epsilon_guard j) (((angularE i).1 j).le.trans (le_max_right _ _))
  obtain ⟨gateE, K, power, err, commonE, lower⟩ :=
    controlledFamily_loweredTests_atParameters S.contextData.regime P.reference order taylor
      (fun i => (P.explicit i).tuned) (p := p) sideE joinE (fun _ => min_le_left _ _) G.outer_large
  obtain ⟨gateA, commonA, cover⟩ := P.exists_loweredCover fit taylor G.outer_large
    (Q.minimumSideWeight_positive.le.trans guard) sideA joinA (K := K) (power := power) err
  have stepShort : reserve <
      (Q.withBackstep (Q.backstep + (reserve + 2)) (le_add_of_nonneg_right reserveLarge)).backstep := by
    change reserve < Q.backstep + (reserve + 2)
    linarith [Q.backstep_positive]
  have interval (i : ι) : (earlier.reference.test i).geometry.commonStart + reserve +
      LeftSlack.margin (Q.withBackstep (Q.backstep + (reserve + 2))
        (le_add_of_nonneg_right reserveLarge)) reserve <
      (A.test i).workingAnchor - Q.backstep := by
    rw [earlier.cut]
    linarith only [LeftSlack.margin_le_one
      (R := Q.withBackstep (Q.backstep + (reserve + 2)) (le_add_of_nonneg_right reserveLarge)) (c := reserve)]
  obtain ⟨shift, commonShift, earlierReady⟩ :=
    ready_before_workingCut_of_prepared A earlier.reference shape reserve0 stepShort interval earlier.floor
      (fun i e _ => earlier.rateAgreement i e) gateE (show CommonFar earlier.reference gateE from commonE)
  obtain ⟨H, common, columns⟩ := (commonA.append commonShift).first_persistent_column
  choose s starts _ first persist using columns
  have earlierStart (i : ι) : (P.reference.test i).workingAnchor - R.backstep ≤ s i - reserve := by
    rw [← (P.reference.test i).geometry_backstep, P.cut]
    exact sub_le_sub_right (starts i) _
  have chooseTest (i : ι) : ∃ T : PacketTest F n b R,
      LoweredTest P.reference i p K power err (s i - reserve) T := by
    apply lower i _ (earlierStart i) _ ((P.sidePower i).symm ▸ large i)
    intro v past
    have later : s i ≤ v + reserve := by linarith
    have paid := (RateThreshold.ready_append gateA shift).mp (persist i (v + reserve) later).2
    change gateE.Ready (earlier.reference.test i).path v
    simpa only [add_sub_cancel_right] using earlierReady i (v + reserve) ((starts i).trans later) paid.2
  choose tests low using chooseTest
  obtain ⟨E, chosen, _, keeps, _⟩ :=
    exists_familyOfLowered P.reference tests fun i => .inr ⟨_, earlierStart i, low i⟩
  subst tests
  let D := E.weaken fit rfl
  have eCut (i : ι) : (E.test i).workingAnchor - R.backstep = s i - reserve := by
    rw [← (E.test i).geometry_backstep, (low i).start]
  have dCut (i : ι) : (D.test i).workingAnchor - Q.backstep = s i := by
    change (E.test i).workingAnchor - Q.backstep = s i
    have h := eCut i
    change (E.test i).workingAnchor - (Q.backstep + reserve) = s i - reserve at h
    linarith
  have laterD (i : ι) : (A.test i).workingAnchor - Q.backstep ≤ (D.test i).workingAnchor - Q.backstep :=
    (starts i).trans (dCut i).ge
  have rate (i : ι) (e : RateExpression m) :
      EqOn (e.eval (D.test i).path) (e.eval (A.test i).path)
        (Ici ((A.test i).workingAnchor - Q.backstep)) := by
    intro t past
    change e.eval (E.test i).path t = _
    rw [(keeps i).evaluate e]
    exact P.rateAgreement i e past
  have inside (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((D.test i).geometry.room sign j).domain) :
      |z.im| ≤ 1 ∧ ∃ sign' j', z ∈ ((A.test i).geometry.room sign' j').domain :=
    cover i _ _ (low i) (large i) (laterD i) (fun v past =>
      ((RateThreshold.ready_append gateA shift).mp (persist i v
        ((dCut i).ge.trans past.le)).2).1) sign j z hz
  obtain ⟨B, threshold, bTests⟩ :=
    exists_familyWithCoveredOrdinary A D laterD (fun i => (keeps i).anchor.trans (P.anchor i)) rate inside
  have cut (i : ι) : (B.test i).workingAnchor - Q.backstep = s i := by
    rw [bTests i]
    exact dCut i
  have later (i : ι) := (starts i).trans (cut i).ge
  have path (i : ι) : (B.test i).path = wholePath P.reference i := by
    rw [bTests i]
    exact (low i).path
  have ordinary (i : ι) : (B.test i).ordinary = (A.test i).ordinary := by rw [bTests i]; rfl
  let V := P.evaluationFamily_of_entireReference (oldSource := G.actual.problem.sourceDomain)
    (oldFree := S.context.freeDomain) (H := H) path ordinary threshold
    (fun i => by have h := later i; linarith)
    (fun i t past paid => (cut i).trans_le (first i t past paid))
  have powerB (i : ι) : (B.test i).geometry.sidePower = 2 := by rw [bTests i]; exact (low i).side_power
  have explicitE (i : ι) : ExplicitRulesTo (E.test i).path ((E.test i).workingAnchor - R.backstep) := by
    have h := (P.explicit i).mono (sub_le_sub_right (starts i) reserve)
    rw [eCut i, (low i).path]
    exact h.of_same rfl rfl rfl rfl le_rfl
  have floorE : FloorAfterStarts E := by
    intro i t past e he
    rw [(keeps i).evaluate e.1]
    apply P.floor i t _ e he
    rw [(P.reference.test i).geometry_backstep]
    rw [(E.test i).geometry_backstep, eCut i] at past
    exact (earlierStart i).trans_lt past
  let prepared : PreparedBeforeData B reserve reserve0 := {
    reference := E
    angular := ⟨p, guard, fun i => (low i).angular⟩
    sidePower := fun i => (low i).side_power.trans (powerB i).symm
    workingAnchor := fun i => by rw [bTests i]; rfl
    freeLog := fun i => by rw [bTests i]; rfl
    anchor := fun i => by rw [bTests i]; rfl
    marks := fun i => by rw [bTests i]; rfl
    backgrounds := fun i t _ => by rw [bTests i]; rfl
    usable := fun i sign j z hz => by
      rw [bTests i] at hz
      exact ⟨(E.test i).weaken_domain_subset fit hz.1, hz.2⟩
    retainedJoin := fun i j _ => by rw [bTests i]; exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
    explicit := fun i => by
      rw [cut i]
      exact eCut i ▸ explicitE i
    floor := floorE }
  have angularB : B.InAngularRooms := ⟨p, guard, fun i => by
    rw [bTests i]
    exact (low i).angular.weaken fit⟩
  have explicitB (i : ι) : ExplicitPath (B.test i).path ((B.test i).workingAnchor - Q.backstep) := by
    rw [bTests i]
    exact (explicitE i).mono (sub_le_sub_left (le_add_of_nonneg_right reserve0) _)
  have controlledB : Nonempty (OrdinaryTaylorControl B Q.taylorOrder) := control.map fun h =>
    { constant := h.constant
      constant_positive := h.constant_positive
      smallJets := h.smallJets
      real_jet_bound := fun i j a order t domain past => by
        simpa only [ordinary i] using
          h.real_jet_bound i j a order t (by simpa only [ordinary i] using domain) ((later i).trans past)
      positive_jet_small := fun L i j a positive order t domain past near => by
        simpa only [ordinary i] using
          h.positive_jet_small L i j a positive order t (by simpa only [ordinary i] using domain)
            ((later i).trans past) (by
              change |t - (V.actual.test i).path.anchor| ≤ L at near
              simpa only [V.free_anchor_eq i] using near)
      comparison := fun i sign j l t v hz past => by
        have point := hz
        rw [bTests i] at point
        obtain ⟨_, sign', j', inA⟩ := inside i sign j _ point
        simpa only [ordinary i] using h.comparison i sign' j' l t v inA ((later i).trans past) }
  have keepsV : V.KeepsComparisons := ⟨threshold, fun i e t past => by
    change e.eval (B.test i).path t = _
    rw [bTests i]
    exact rate i e past⟩
  refine ⟨H, V, common, ⟨angularB, controlledB, V.actualReferences refs, V.actualOldFreePaths free,
    explicitB, ?_⟩, ?_, keepsV, powerB, prepared, ?_⟩
  · intro i t past
    change (B.test i).geometry.commonStart < t at past
    change (LeftSlack.consecutiveFloor m).Ready (B.test i).path t
    rw [bTests i] at past ⊢
    apply floorE i t
    exact ((E.test i).commonStart_le_weakenCut fit).trans_lt past
  · rintro ⟨μ, slow⟩
    refine ⟨μ, fun i j a positive order t past => ?_⟩
    rw [V.ordinary_eq i]
    exact slow i j a positive order t ((later i).trans past)
  · intro i sign j z hz
    change z ∈ ((B.test i).geometry.room sign j).fringe at hz
    rw [bTests i] at hz
    exact (E.test i).weaken_fringe_subset fit hz

/-- The same power-two selection keeps whole-forward decay when supplied. -/
theorem exists_loweredPreparedFamily_withComparisons (G : SheetGraph X L weight)
    (A : ControlledPacketTests F b Q ι) (order : 2 ≤ Q.jetOrder) (taylor : 7 ≤ Q.taylorOrder)
    (shape : LeftSlack.BlockShape F) (admitted : AdmittedFamily G.branch A)
    (large : ∀ i, G.outer < (A.test i).geometry.sidePower)
    {reserve : ℝ} (reserve0 : 0 ≤ reserve) {reserveLarge : 0 ≤ reserve + 2}
    (earlier : PreparedBeforeData A (reserve + 2) reserveLarge) :
    ∃ (H : RateThreshold m)
      (V : GraphEvaluationFamily G.actual.problem.sourceDomain S.context.freeDomain A H),
      CommonFar A H ∧ AdmittedFamily G.branch V.actual ∧ V.KeepsComparisons ∧
      (∀ i, (V.actual.test i).geometry.sidePower = 2) ∧
      ∃ prepared : PreparedBeforeData V.actual reserve reserve0, prepared.RetainsFringe := by
  obtain ⟨H, V, common, window, carriesSlow, comparisons, powers, prepared, fringe⟩ :=
    G.exists_loweredPreparedWindowFamily A order taylor shape admitted.window large reserve0 earlier
  exact ⟨H, V, common, window.withSlow (carriesSlow admitted.2.2.2.2.2.2.1),
    comparisons, powers, prepared, fringe⟩

/-- When all reading side powers exceed the outer power, select earlier
rooms of power two on the prepared continuation. At the reading cut use
the same geometry and the original ordinary tests. -/
theorem exists_loweredPreparedFamily (G : SheetGraph X L weight)
    (A : ControlledPacketTests F b Q ι) (order : 2 ≤ Q.jetOrder) (taylor : 7 ≤ Q.taylorOrder)
    (shape : LeftSlack.BlockShape F) (admitted : AdmittedFamily G.branch A)
    (large : ∀ i, G.outer < (A.test i).geometry.sidePower)
    {reserve : ℝ} (reserve0 : 0 ≤ reserve) {reserveLarge : 0 ≤ reserve + 2}
    (earlier : PreparedBeforeData A (reserve + 2) reserveLarge) :
    ∃ (H : RateThreshold m)
      (V : GraphEvaluationFamily G.actual.problem.sourceDomain S.context.freeDomain A H),
      CommonFar A H ∧ AdmittedFamily G.branch V.actual ∧
      (∀ i, (V.actual.test i).geometry.sidePower = 2) ∧
      ∃ prepared : PreparedBeforeData V.actual reserve reserve0, prepared.RetainsFringe := by
  obtain ⟨H, V, common, admitted', _, powers, prepared, fringe⟩ :=
    G.exists_loweredPreparedFamily_withComparisons A order taylor shape admitted large reserve0 earlier
  exact ⟨H, V, common, admitted', powers, prepared, fringe⟩

#print axioms exists_loweredPreparedWindowFamily
#print axioms exists_loweredPreparedFamily_withComparisons
#print axioms exists_loweredPreparedFamily

end Hilbert16.CleanRoom.SheetGraph
