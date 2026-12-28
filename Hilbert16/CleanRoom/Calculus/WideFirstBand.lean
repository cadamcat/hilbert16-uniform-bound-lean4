import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.CastValue
import Hilbert16.Blueprint.FlagCalculus.GraphCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FirstBandRealSheet
import Hilbert16.CleanRoom.Calculus.HolomorphicRealRoot
import Hilbert16.CleanRoom.Calculus.HolomorphicRootRegular
import Hilbert16.CleanRoom.Calculus.OldTubeEquation
import Hilbert16.TerminalModels.RealFactorCharts
/-! # First-band sheets through the real branch of any core square

The first-band roots through an admitted real point, and the tested sheets they give, need of the room only a regular
real problem for the equation of a square over inputs of its context, with the real graph inputs in the rooms of the
equations. So they exist over the wide square of a chart, beyond the room of the context of the system.
Source: `04-calculus.tex:93–109,233–241,675–687,905–925`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

private theorem squareComplexify_graph_input (y : Space (n + k)) (x : Space q) :
    ordinaryGraphInput (complexifyLinear (n + k) y) (complexifyLinear q x) =
      fun j => (realOrdinaryGraphInput y x j : ℂ) := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) l <;>
      simp only [ordinaryGraphInput, realOrdinaryGraphInput, packetOrdinaryInput, Fin.append_left,
        Fin.append_right, complexifyLinear_apply, complexify]
  · simp only [ordinaryGraphInput, realOrdinaryGraphInput, packetFreeInput, Fin.append_right,
      complexifyLinear_apply, complexify]

variable (Sq : CoreSquare P) (Rq : CoreRoom Sq) (Bq : RealOrdinaryBranch Rq.problem)
  (equation_room : ∀ y ∈ Rq.problem.sourceDomain, ∀ x ∈ Metric.closedBall u Rq.problem.radius,
    ∀ i, realOrdinaryGraphInput y x ∈ (Sq.core i).realDomain)
  {band : Fin m} (hband : band.val = 0)

include equation_room hband

/-- At each admitted real point of a core room the exact old roots of both signs give holomorphic continuations of
the real branch, read at the real mark of the context of the square.
Source: `04-calculus.tex:93–109,233–241,675–687,905–925`. -/
theorem squareFirstBandRootGerm (sign : Bool) {y : Space (n + k)} (source : y ∈ Rq.problem.sourceDomain) :
    let cy := complexifyLinear (n + k) y
    let cx := complexifyLinear q (Bq.value y)
    let mark := Sq.context.realLift (realOrdinaryGraphInput y (Bq.value y))
    let K := originalComparisonEquation P sign band mark
    ∃ c : ComplexSpace (n + k) → ComplexSpace q,
      AnalyticAt ℂ c cy ∧ c cy = cx ∧ (∀ᶠ z in 𝓝 cy, K (z, c z) = 0) ∧
      (∀ᶠ v in 𝓝 (cy, cx), K v = 0 ↔ c v.1 = v.2) ∧
      (∀ᶠ t in 𝓝 y, c (complexifyLinear (n + k) t) = complexifyLinear q (Bq.value t)) ∧
      (∀ᶠ z in 𝓝 cy, ∀ i : Fin q,
        Nonempty (RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩)
          mark (ordinaryGraphInput z (c z)))) ∧
      (∀ᶠ v in 𝓝 (cy, cx), Function.Bijective (fderiv ℝ (fun x => K (v.1, x)) v.2)) := by
  let center := realOrdinaryGraphInput y (Bq.value y)
  let mark := Sq.context.realLift center
  let place := fun v : Space (n + k) × Space q => realOrdinaryGraphInput v.1 v.2
  have continuousPlace : Continuous place := by
    unfold place realOrdinaryGraphInput packetOrdinaryInput packetFreeInput
    fun_prop
  have inBall := Rq.root_room Bq source
  obtain ⟨W, openW, hit, read⟩ := Sq.context.realLift_locally_fixed center (Rq.context_room y source _ inBall)
  have near (i : Fin q) : ∀ᶠ v in 𝓝 (y, Bq.value y), ∃ r :
      RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark
        (ordinaryGraphInput (complexifyLinear (n + k) v.1) (complexifyLinear q v.2)),
      r.value = ((Sq.field i).value (place v) : ℂ) := by
    let C := Sq.core i
    have inRoom : center ∈ C.realDomain := equation_room y source _ inBall i
    filter_upwards [continuousPlace.continuousAt.eventually (openW.mem_nhds hit),
      continuousPlace.continuousAt.eventually (C.realDomain_open.mem_nhds inRoom)] with v hW hC
    have tag : C.realLift (place v) = mark := (congrFun (Sq.lift i) _).trans (read _ hW).2
    let old := (C.realRawRoot sign (place v) hC).some
    have atRoot (j : Fin (m + 1)) (h : j = 0) : (⟨j, 0⟩ : PacketLabel m) = PacketLabel.root m := by
      subst j
      unfold PacketLabel.root
      congr 1
      funext i
      exact Fin.elim0 i
    have label := atRoot band.castSucc (Fin.ext hband)
    have fixedRaw : C.raw sign (PacketLabel.root m) = (P.equation i).raw sign ⟨band.castSucc, 0⟩ :=
      (congrArg (fun A : PacketAtlas Tag F (n + q) (Fin.append b u) => A.raw sign (PacketLabel.root m))
        (Sq.atlas i)).trans (congrArg ((P.equation i).raw sign) label.symm)
    let r := old.cast fixedRaw
    have physical := squareComplexify_graph_input v.1 v.2
    let actual : RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark
        (ordinaryGraphInput (complexifyLinear (n + k) v.1) (complexifyLinear q v.2)) :=
      ⟨r.representative, physical.symm ▸ r.contains, r.same_lift.trans tag⟩
    refine ⟨actual, ?_⟩
    have value : actual.value = r.value := by
      change ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value r.representative _ =
        ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value r.representative _
      rw [physical]
    exact value.trans ((RepresentativeAt.cast_value _ _).trans
      ((C.root_identity sign _ _ old (C.realCentral _ hC)).trans ((Sq.field i).actual _ hC)))
  let z := (complexifyLinear (n + k) y, complexifyLinear q (Bq.value y))
  have Kanalytic : AnalyticAt ℂ (originalComparisonEquation P sign band mark) z := by
    have present : ∀ i, Nonempty (RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark
        (ordinaryGraphInput z.1 z.2)) := fun i =>
      ⟨(near i).self_of_nhds.choose⟩
    have cover : ∀ w ∈ ({z} : Set _), ∀ i,
        Nonempty (RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark
          (ordinaryGraphInput w.1 w.2)) := by
      intro w hw i
      rw [mem_singleton_iff.mp hw]
      exact present i
    exact originalComparisonEquation_first_analytic (P := P) hband cover _ (mem_singleton _)
  have agrees : ∀ᶠ v : Space (n + k) × Space q in 𝓝 (y, Bq.value y),
      originalComparisonEquation P sign band mark (complexifyLinear (n + k) v.1, complexifyLinear q v.2) =
        complexifyLinear q (Rq.problem.equation (Fin.append v.1 v.2)) := by
    filter_upwards [eventually_all.mpr near] with v hv
    funext i
    obtain ⟨r, hr⟩ := hv i
    rw [originalComparisonEquation_value i r, hr, complexifyLinear_apply, complexify,
      Rq.actual_equation, Sq.equation_append]
  obtain ⟨c, analytic, atCenter, zero, unique, real⟩ :=
    holomorphicRoot_of_realBranch Rq.problem Bq source _ Kanalytic agrees
  have regular := complexUnknownJacobian_regular_near Rq.problem Bq source _ Kanalytic agrees
  refine ⟨c, analytic, atCenter, zero, unique, real, ?_, regular⟩
  let input := fun w => ordinaryGraphInput w (c w)
  have coordinates : Continuous (fun v : ComplexSpace (n + k) × ComplexSpace q =>
      ordinaryGraphInput v.1 v.2) := by
    unfold ordinaryGraphInput
    fun_prop
  have continuousInput : ContinuousAt input z.1 :=
    coordinates.continuousAt.comp (continuous_id.continuousAt.prodMk analytic.continuousAt)
  apply eventually_all.mpr
  intro i
  let f := (P.equation i).raw sign ⟨band.castSucc, 0⟩
  let r : RepresentativeAt f mark (ordinaryGraphInput z.1 z.2) := (near i).self_of_nhds.choose
  have center : input z.1 ∈ f.domain r.representative := by
    change ordinaryGraphInput z.1 (c z.1) ∈ _
    rw [atCenter]
    exact r.contains
  exact (continuousInput.eventually ((f.domain_open r.representative).mem_nhds center)).mono
    fun _ hz => ⟨⟨r.representative, hz, r.same_lift⟩⟩


/-- At an admitted real point of a core room the exact complex first-band root gives a tested sheet of each sign,
with the real mark of the context of the square. Source: `04-calculus.tex:93–109,233–241,905–925`. -/
theorem squareFirstBandTestedSheet (sign : Bool) {y : Space (n + k)} (source : y ∈ Rq.problem.sourceDomain) :
    ∃ sheet : TestedSheet P sign band (complexifyLinear (n + k) y),
      sheet.lift = Sq.context.realLift (realOrdinaryGraphInput y (Bq.value y)) ∧
      sheet.graph (complexifyLinear (n + k) y) = complexifyLinear q (Bq.value y) ∧
      ∀ᶠ t in 𝓝 y, sheet.graph (complexifyLinear (n + k) t) = complexifyLinear q (Bq.value t) := by
  classical
  let cy := complexifyLinear (n + k) y
  let cx := complexifyLinear q (Bq.value y)
  let mark := Sq.context.realLift (realOrdinaryGraphInput y (Bq.value y))
  let K := originalComparisonEquation P sign band mark
  let raw := fun i : Fin q => (P.equation i).raw sign ⟨band.castSucc, 0⟩
  let place := fun w : ComplexSpace (n + k) × ComplexSpace q => ordinaryGraphInput w.1 w.2
  have placeContinuous : Continuous place := (ordinaryGraphEquiv n k q).continuous
  obtain ⟨c, analytic, center, zero, unique, real, reps, regular⟩ :=
    squareFirstBandRootGerm Sq Rq Bq equation_room hband sign source
  have atCenter (i : Fin q) : Nonempty (RepresentativeAt (raw i) mark (place (cy, cx))) := by
    have h := reps.self_of_nhds i
    rw [center] at h
    exact h
  let rep (i : Fin q) := (atCenter i).some
  have nearRep (i : Fin q) : ∀ᶠ w in 𝓝 (cy, cx), place w ∈ (raw i).domain (rep i).representative :=
    placeContinuous.continuousAt.eventually (((raw i).domain_open _).mem_nhds (rep i).contains)
  have near : ∀ᶠ w in 𝓝 (cy, cx),
      (∀ i, place w ∈ (raw i).domain (rep i).representative) ∧
      (K w = 0 ↔ c w.1 = w.2) ∧ Function.Bijective (fderiv ℝ (fun x => K (w.1, x)) w.2) :=
    (eventually_all.mpr nearRep).and (unique.and regular)
  obtain ⟨ambient, ambientPaid, ambientOpen, ambientCenter⟩ := _root_.mem_nhds_iff.mp near
  let graphPoint := fun t => (t, c t)
  have graphContinuous : ContinuousAt graphPoint cy := continuousAt_id.prodMk analytic.continuousAt
  have atRoot : graphPoint cy ∈ ambient := by
    change (cy, c cy) ∈ ambient
    rw [center]
    exact ambientCenter
  have graphNear := graphContinuous.eventually (ambientOpen.mem_nhds atRoot)
  have domainNear : ∀ᶠ z in 𝓝 cy, graphPoint z ∈ ambient ∧ K (z, c z) = 0 ∧ AnalyticAt ℂ c z :=
    graphNear.and (zero.and analytic.eventually_analyticAt)
  obtain ⟨domain, paid, domainOpen, contains⟩ := _root_.mem_nhds_iff.mp domainNear
  have read (w : ComplexSpace (n + k) × ComplexSpace q) (hw : w ∈ ambient) (i : Fin q) :
      K w i = (raw i).value (rep i).representative (place w) :=
    originalComparisonEquation_value i ⟨(rep i).representative, (ambientPaid hw).1 i, (rep i).same_lift⟩
  refine ⟨{
    lift := mark
    domain := domain
    domain_open := domainOpen
    contains := contains
    graph := c
    graph_smooth := fun z hz => (((paid hz).2.2.restrictScalars (𝕜 := ℝ)).contDiffAt).contDiffWithinAt
    root_holomorphic := fun _ _ hz => (paid hz).2.2
    equationRepresentative := fun i => (rep i).representative
    equation_lift := fun i => (rep i).same_lift
    ambient := ambient
    ambient_open := ambientOpen
    graph_room := fun _ hz => (paid hz).1
    equation_room := fun _ _ hw i => (ambientPaid hw).1 i
    exact_equation := ?_
    graph_regular := ?_
    unique := ?_
    retained_independence := ?_
  }, rfl, center, real⟩
  · intro z hz i
    change (raw i).value (rep i).representative (place (graphPoint z)) = 0
    rw [← read _ (paid hz).1 i]
    exact congrFun (paid hz).2.1 i
  · intro z hz
    have gluing : (fun x => fun i => (raw i).value (rep i).representative (place (z, x))) =ᶠ[𝓝 (c z)]
        (fun x => K (z, x)) := by
      have slice : IsOpen {x | (z, x) ∈ ambient} := ambientOpen.preimage (continuous_const.prodMk continuous_id)
      filter_upwards [slice.mem_nhds (paid hz).1] with x hx
      exact funext fun i => (read (z, x) hx i).symm
    change Function.Bijective (fderiv ℝ _ (c z))
    rw [gluing.fderiv_eq]
    exact (ambientPaid (paid hz).1).2.2
  · intro z x _ hx exactZero
    have Kzero : K (z, x) = 0 := funext fun i => (read (z, x) hx i).trans (exactZero i)
    exact ((ambientPaid hx).2.1.mp Kzero).symm
  · intro v w _ _ ordinary free
    have same : v = w := by
      funext i
      refine Fin.addCases ordinary (fun l => free l ?_) i
      change band.val ≤ (F.freeNode l).val
      rw [hband]
      exact Nat.zero_le _
    exact congrArg c same

#print axioms squareFirstBandRootGerm
#print axioms squareFirstBandTestedSheet

end Hilbert16.CleanRoom
