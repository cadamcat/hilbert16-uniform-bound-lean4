import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.CastValue
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.HolomorphicRealRoot
import Hilbert16.CleanRoom.Calculus.HolomorphicRootRegular
import Hilbert16.CleanRoom.Calculus.OldTubeEquation
import Hilbert16.TerminalModels.RealFactorCharts
/-! # The two first-band roots through the actual real chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem)

private theorem complexify_graph_input (y : Space (n + k)) (x : Space q) :
    ordinaryGraphInput (complexifyLinear (n + k) y) (complexifyLinear q x) =
      fun j => (realOrdinaryGraphInput y x j : ℂ) := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) l <;>
      simp only [ordinaryGraphInput, realOrdinaryGraphInput, packetOrdinaryInput, Fin.append_left,
        Fin.append_right, complexifyLinear_apply, complexify]
  · simp only [ordinaryGraphInput, realOrdinaryGraphInput, packetFreeInput, Fin.append_right,
      complexifyLinear_apply, complexify]

/-- At each admitted real point the exact old roots of both signs
give holomorphic continuations of the one calculated real branch.
The old raw marks are the actual common real marks there.
Source: `04-calculus.tex:93–109,233–241,675–687,905–925`. -/
theorem regularFirstBandRealRootGerm (sign : Bool) {y : Space (n + k)} (source : y ∈ R.problem.sourceDomain) :
    let cy := complexifyLinear (n + k) y
    let cx := complexifyLinear q (B.value y)
    let mark := S.context.realLift (realOrdinaryGraphInput y (B.value y))
    let K := originalComparisonEquation P sign S.context.firstBand mark
    ∃ c : ComplexSpace (n + k) → ComplexSpace q,
      AnalyticAt ℂ c cy ∧ c cy = cx ∧ (∀ᶠ z in 𝓝 cy, K (z, c z) = 0) ∧
      (∀ᶠ v in 𝓝 (cy, cx), K v = 0 ↔ c v.1 = v.2) ∧
      (∀ᶠ t in 𝓝 y, c (complexifyLinear (n + k) t) = complexifyLinear q (B.value t)) ∧
      (∀ᶠ z in 𝓝 cy, ∀ i : Fin q,
        Nonempty (RepresentativeAt ((P.equation i).raw sign ⟨S.context.firstBand.castSucc, 0⟩)
          mark (ordinaryGraphInput z (c z)))) ∧
      (∀ᶠ v in 𝓝 (cy, cx), Function.Bijective (fderiv ℝ (fun x => K (v.1, x)) v.2)) := by
  let center := realOrdinaryGraphInput y (B.value y)
  let mark := S.context.realLift center
  let band := S.context.firstBand
  let place := fun v : Space (n + k) × Space q => realOrdinaryGraphInput v.1 v.2
  have continuousPlace : Continuous place := by
    unfold place realOrdinaryGraphInput packetOrdinaryInput packetFreeInput
    fun_prop
  have inBall := R.root_room B source
  obtain ⟨W, openW, hit, read⟩ := S.context.realLift_locally_fixed center (R.context_room y source _ inBall)
  have near (i : Fin q) : ∀ᶠ v in 𝓝 (y, B.value y), ∃ r :
      RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark
        (ordinaryGraphInput (complexifyLinear (n + k) v.1) (complexifyLinear q v.2)),
      r.value = ((S.field i).value (place v) : ℂ) := by
    let C := S.tuple.core i
    have inRoom : center ∈ C.realDomain := R.equation_room y source _ inBall i
    filter_upwards [continuousPlace.continuousAt.eventually (openW.mem_nhds hit),
      continuousPlace.continuousAt.eventually (C.realDomain_open.mem_nhds inRoom)] with v hW hC
    have tag : C.realLift (place v) = mark := (congrFun (S.tuple.lift i) _).trans (read _ hW).2
    let old := (C.realRawRoot sign (place v) hC).some
    have atRoot (j : Fin (m + 1)) (h : j = 0) : (⟨j, 0⟩ : PacketLabel m) = PacketLabel.root m := by
      subst j
      unfold PacketLabel.root
      congr 1
      funext i
      exact Fin.elim0 i
    have label := atRoot band.castSucc (Fin.ext S.context.firstBand_zero)
    have fixedRaw : C.raw sign (PacketLabel.root m) = (P.equation i).raw sign ⟨band.castSucc, 0⟩ :=
      (congrArg (fun D : PacketCore Tag F (n + q) (Fin.append b u) => D.raw sign (PacketLabel.root m))
        (S.equations i)).trans (congrArg ((P.equation i).raw sign) label.symm)
    let r := old.cast fixedRaw
    have physical := complexify_graph_input v.1 v.2
    let actual : RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark
        (ordinaryGraphInput (complexifyLinear (n + k) v.1) (complexifyLinear q v.2)) :=
      ⟨r.representative, physical.symm ▸ r.contains, r.same_lift.trans tag⟩
    refine ⟨actual, ?_⟩
    have value : actual.value = r.value := by
      change ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value r.representative _ =
        ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value r.representative _
      rw [physical]
    exact value.trans ((RepresentativeAt.cast_value _ _).trans
      ((C.root_identity sign _ _ old (C.realCentral _ hC)).trans ((S.field i).actual _ hC)))
  let z := (complexifyLinear (n + k) y, complexifyLinear q (B.value y))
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
    exact originalComparisonEquation_first_analytic (P := P) S.context.firstBand_zero cover _ (mem_singleton _)
  have agrees : ∀ᶠ v : Space (n + k) × Space q in 𝓝 (y, B.value y),
      originalComparisonEquation P sign band mark (complexifyLinear (n + k) v.1, complexifyLinear q v.2) =
        complexifyLinear q (R.problem.equation (Fin.append v.1 v.2)) := by
    filter_upwards [eventually_all.mpr near] with v hv
    funext i
    obtain ⟨r, hr⟩ := hv i
    rw [originalComparisonEquation_value i r, hr, complexifyLinear_apply, complexify,
      R.actual_equation, S.equation_append]
  obtain ⟨c, analytic, atCenter, zero, unique, real⟩ :=
    holomorphicRoot_of_realBranch R.problem B source _ Kanalytic agrees
  have regular := complexUnknownJacobian_regular_near R.problem B source _ Kanalytic agrees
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

#print axioms regularFirstBandRealRootGerm

end Hilbert16.CleanRoom
