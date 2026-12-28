import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.CastValue
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.ResidualCurveJet
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FirstBandResidual
import Hilbert16.CleanRoom.Calculus.HolomorphicRealRoot
import Hilbert16.CleanRoom.Calculus.OldTubeEquation
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.RealPathInput
import Hilbert16.CleanRoom.Calculus.VerticalAnalyticTaylor
import Hilbert16.DifferentialClearing.TaylorResidual
import Hilbert16.PacketCalculus.TriangularAnalytic
import Hilbert16.TerminalModels.RealFactorCharts
/-! # The first equations of a square at a real point of its branch

At the determination of the real chart the first equations of a square have a holomorphic root near every real
point of the branch. Along a vertical line the Taylor polynomial of the branch therefore solves them at the real
axis to its order.
Source: `04-calculus.tex:93–109,233–241,675–687,825–839,856–887,905–925`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CoreSquare

open Filter Set Metric Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.FlagContours
open scoped Topology ContDiff

open private composition_eq_of_curve_jets from Hilbert16.CleanRoom.Calculus.FirstBandResidual

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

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

/-- The first equations at the real determination have a holomorphic root through the branch.
Source: `04-calculus.tex:93–109,233–241,675–687,905–925`. -/
theorem firstBand_realRoot {S : CoreSquare P} (rooms : ∀ c, S.context.realDomain ⊆ (S.core c).realDomain)
    (R : CoreRoom S) (B : RealOrdinaryBranch R.problem) (sign : Bool) {y : Space (n + k)}
    (source : y ∈ R.problem.sourceDomain) :
    let cy := complexifyLinear (n + k) y
    let cx := complexifyLinear q (B.value y)
    let mark := S.context.realLift (realOrdinaryGraphInput y (B.value y))
    let K := originalComparisonEquation P sign S.context.firstBand mark
    ∃ c : ComplexSpace (n + k) → ComplexSpace q,
      AnalyticAt ℂ c cy ∧ c cy = cx ∧ (∀ᶠ z in 𝓝 cy, K (z, c z) = 0) ∧
      (∀ᶠ t in 𝓝 y, c (complexifyLinear (n + k) t) = complexifyLinear q (B.value t)) ∧
      ∀ i, Nonempty (RepresentativeAt ((P.equation i).raw sign ⟨S.context.firstBand.castSucc, 0⟩) mark
        (ordinaryGraphInput cy cx)) := by
  let center := realOrdinaryGraphInput y (B.value y)
  let mark := S.context.realLift center
  let band := S.context.firstBand
  let place := fun v : Space (n + k) × Space q => realOrdinaryGraphInput v.1 v.2
  have continuousPlace : Continuous place := by
    unfold place realOrdinaryGraphInput packetOrdinaryInput packetFreeInput
    fun_prop
  have inBall := R.root_room B source
  have inContext := R.context_room y source _ inBall
  obtain ⟨W, openW, hit, read⟩ := S.context.realLift_locally_fixed center inContext
  have near (i : Fin q) : ∀ᶠ v in 𝓝 (y, B.value y), ∃ r :
      RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark
        (ordinaryGraphInput (complexifyLinear (n + k) v.1) (complexifyLinear q v.2)),
      r.value = ((S.field i).value (place v) : ℂ) := by
    let C := S.core i
    have inRoom : center ∈ C.realDomain := rooms i inContext
    filter_upwards [continuousPlace.continuousAt.eventually (openW.mem_nhds hit),
      continuousPlace.continuousAt.eventually (C.realDomain_open.mem_nhds inRoom)] with v hW hC
    have tag : C.realLift (place v) = mark := (congrFun (S.lift i) _).trans (read _ hW).2
    let old := (C.realRawRoot sign (place v) hC).some
    have atRoot (j : Fin (m + 1)) (h : j = 0) : (⟨j, 0⟩ : PacketLabel m) = PacketLabel.root m := by
      subst j
      unfold PacketLabel.root
      congr 1
      funext i
      exact Fin.elim0 i
    have label := atRoot band.castSucc (Fin.ext S.context.firstBand_zero)
    have fixedRaw : C.raw sign (PacketLabel.root m) = (P.equation i).raw sign ⟨band.castSucc, 0⟩ :=
      (congrArg (fun D : PacketAtlas Tag F (n + q) (Fin.append b u) => D.raw sign (PacketLabel.root m))
        (S.atlas i)).trans (congrArg ((P.equation i).raw sign) label.symm)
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
  have present (i : Fin q) : Nonempty (RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark
      (ordinaryGraphInput z.1 z.2)) := ⟨(near i).self_of_nhds.choose⟩
  have Kanalytic : AnalyticAt ℂ (originalComparisonEquation P sign band mark) z := by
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
  obtain ⟨c, analytic, atCenter, zero, _, real⟩ := holomorphicRoot_of_realBranch R.problem B source _ Kanalytic agrees
  exact ⟨c, analytic, atCenter, zero, real, present⟩

/-- Along a vertical line through a real point of the branch the Taylor polynomial of the branch solves the first
equations at the real axis to its order. Source: `04-calculus.tex:825–839,856–887`. -/
theorem firstBand_start {S : CoreSquare P} (rooms : ∀ c, S.context.realDomain ⊆ (S.core c).realDomain)
    (R : CoreRoom S) (B : RealOrdinaryBranch R.problem) {O : PacketRequest m n k b} (T : PacketTest F n b O) {t : ℝ}
    (ordinary : (t : ℂ) ∈ T.ordinary.domain) (path : T.path.start < t)
    (source : packetRealSourcePath T t ∈ R.problem.sourceDomain) (sign : Bool) (N : ℕ) :
    let mark := S.context.realLift (realOrdinaryGraphInput (packetRealSourcePath T t)
      (B.value (packetRealSourcePath T t)))
    let value := fun v => originalComparisonEquation P sign S.context.firstBand mark
      (T.input (atHeight sign t v), branchTaylor B.value T N (atHeight sign t v))
    (∀ a : ℕ, ContDiffAt ℝ a value 0) ∧ ∀ a ≤ N, residualCurveJet a value 0 = 0 := by
  let y := packetRealSourcePath T t
  let mark := S.context.realLift (realOrdinaryGraphInput y (B.value y))
  let K := originalComparisonEquation P sign S.context.firstBand mark
  obtain ⟨c, analytic, atCenter, rootEvent, real, present⟩ := firstBand_realRoot rooms R B sign source
  simp only [complexifyLinear_apply] at analytic atCenter rootEvent real present
  have inputCenter : T.input (t : ℂ) = complexify y := realPathInput_eq_of_domains T ordinary path
  have pathRoom := T.path.ray t path
  have inputAnalytic := Hilbert16.PacketCalculus.PacketTest.input_analyticAt T ordinary pathRoom
  have composed : AnalyticAt ℂ (c ∘ T.input) (t : ℂ) :=
    (inputCenter.symm ▸ analytic).comp inputAnalytic
  have sameReal : (fun s : ℝ => c (T.input (s : ℂ))) =ᶠ[𝓝 t]
      (fun s => complexify (B.value (packetRealSourcePath T s))) := by
    have read := (realTestPath_analyticAt_of_domains T ordinary pathRoom).continuousAt.eventually real
    have ordinaryNear := Complex.ofRealCLM.continuous.continuousAt.eventually
      (T.ordinary.domain_open.mem_nhds ordinary)
    filter_upwards [Ioi_mem_nhds path, ordinaryNear, read] with s late hadm agrees
    rw [realPathInput_eq_of_domains T (u := s) hadm late]
    exact agrees
  let z := fun v : ℝ => atHeight sign t v
  have at0 : z 0 = (t : ℂ) := by simp [z, atHeight]
  have zSmooth : ContDiff ℝ (⊤ : ℕ∞) z := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (t : ℂ) +
      Complex.I * ((lateralSign sign : ℂ) * Complex.ofRealCLM v))
    exact contDiff_const.add (contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff))
  let f := fun v : ℝ => (T.input (z v), c (T.input (z v)))
  let g := fun v : ℝ => (T.input (z v), branchTaylor B.value T N (z v))
  have inputSmooth (a : ℕ) : ContDiffAt ℝ a (T.input ∘ z) 0 := by
    refine ContDiffAt.comp (0 : ℝ) ?_ (zSmooth.contDiffAt.of_le (by exact_mod_cast (le_top : (a : ℕ∞) ≤ ⊤)))
    rw [at0]
    exact (inputAnalytic.restrictScalars (𝕜 := ℝ)).contDiffAt
  have rootSmooth (a : ℕ) : ContDiffAt ℝ a ((c ∘ T.input) ∘ z) 0 := by
    refine ContDiffAt.comp (0 : ℝ) ?_ (zSmooth.contDiffAt.of_le (by exact_mod_cast (le_top : (a : ℕ∞) ≤ ⊤)))
    rw [at0]
    exact (composed.restrictScalars (𝕜 := ℝ)).contDiffAt
  have polynomial (a : ℕ) : ContDiff ℝ a (fun v => branchTaylor B.value T N (z v)) := by
    apply contDiff_pi.mpr
    intro i
    simp only [z, branchTaylor, atHeight_re, atHeight_im]
    unfold realTaylor
    have line : ContDiff ℝ a (fun v : ℝ => (Complex.I * (lateralSign sign : ℂ)) * Complex.ofRealCLM v) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    have eq (v : ℝ) : Complex.I * ((lateralSign sign * v : ℝ) : ℂ) =
        (Complex.I * (lateralSign sign : ℂ)) * Complex.ofRealCLM v := by
      simp only [Complex.ofReal_mul, Complex.ofRealCLM_apply, mul_assoc]
    simp_rw [eq]
    exact ContDiff.sum fun j _ => ((line.pow j).div_const _).mul contDiff_const
  have same : g 0 = f 0 := by
    have centre : c (T.input (z 0)) = complexify (B.value y) := by rw [at0, inputCenter, atCenter]
    refine Prod.ext rfl ?_
    change branchTaylor B.value T N (z 0) = c (T.input (z 0))
    rw [centre, at0]
    funext i
    simp only [branchTaylor, Complex.ofReal_re, Complex.ofReal_im]
    unfold realTaylor
    rw [Finset.sum_eq_single 0]
    · simp [realJet, complexify, y, packetRealSourcePath]
    · intro a _ ha
      simp [ha]
    · simp
  have inside : ∀ i, Nonempty (RepresentativeAt
      ((P.equation i).raw sign ⟨S.context.firstBand.castSucc, 0⟩) mark (ordinaryGraphInput (f 0).1 (f 0).2)) := by
    have e : f 0 = (complexify y, complexify (B.value y)) := by
      refine Prod.ext ?_ ?_
      · change T.input (z 0) = _
        rw [at0, inputCenter]
      · change c (T.input (z 0)) = _
        rw [at0, inputCenter, atCenter]
    rw [e]
    exact present
  have outer (a : ℕ) : ContDiffAt ℝ a K (f 0) :=
    ((originalComparisonEquation_first_analytic (P := P) (tube := {(f 0)}) S.context.firstBand_zero
      (fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ inside) _ (mem_singleton _)).restrictScalars
       (𝕜 := ℝ)).contDiffAt
  refine ⟨fun a => ?_, fun a order => ?_⟩
  · change ContDiffAt ℝ a (K ∘ g) 0
    refine ContDiffAt.comp (0 : ℝ) ?_ ((inputSmooth a).prodMk (polynomial a).contDiffAt)
    rw [same]
    exact outer a
  have fSmooth : ContDiffAt ℝ a f 0 := (inputSmooth a).prodMk (rootSmooth a)
  have gSmooth : ContDiffAt ℝ a g 0 := (inputSmooth a).prodMk (polynomial a).contDiffAt
  have jets (j : ℕ) (hj : j ≤ a) : iteratedFDeriv ℝ j f 0 = iteratedFDeriv ℝ j g 0 := by
    have hj' : (j : WithTop ℕ∞) ≤ a := by exact_mod_cast hj
    apply ContinuousMultilinearMap.ext
    intro v
    apply Prod.ext
    · let obs := ContinuousLinearMap.fst ℝ (ComplexSpace (n + k)) (ComplexSpace q)
      have eq' : obs ∘ f = obs ∘ g := rfl
      have seen := congrArg (fun h => iteratedFDeriv ℝ j h 0 v) eq'
      rw [obs.iteratedFDeriv_comp_left fSmooth hj', obs.iteratedFDeriv_comp_left gSmooth hj'] at seen
      exact seen
    · funext i
      let obs := (ContinuousLinearMap.proj i : ComplexSpace q →L[ℝ] ℂ).comp
        (ContinuousLinearMap.snd ℝ (ComplexSpace (n + k)) (ComplexSpace q))
      have hc : AnalyticAt ℂ (fun w => c (T.input w) i) (t : ℂ) :=
        analyticAt_pi_iff.mp composed i
      have realScalar : (fun x : ℝ => c (T.input (x : ℂ)) i) =ᶠ[𝓝 t]
          (fun x => (B.value (packetRealSourcePath T x) i : ℂ)) :=
        sameReal.mono fun _ eq => congrFun eq i
      have seen := analytic_verticalJet_matches_realTaylor hc realScalar sign (hj.trans order)
      have seen' : iteratedDeriv j (obs ∘ f) 0 = iteratedDeriv j (obs ∘ g) 0 := by
        change iteratedDeriv j (fun v => c (T.input (atHeight sign t v)) i) 0 =
          iteratedDeriv j (fun v => branchTaylor B.value T N (atHeight sign t v) i) 0
        simpa only [branchTaylor, packetRealSourcePath, atHeight_re, atHeight_im,
          realJet, ← iteratedDeriv_eq_iterate] using seen
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
        obs.iteratedFDeriv_comp_left fSmooth hj', obs.iteratedFDeriv_comp_left gSmooth hj'] at seen'
      change ((iteratedFDeriv ℝ j f 0) fun _ => 1).2 i =
        ((iteratedFDeriv ℝ j g 0) fun _ => 1).2 i at seen'
      rw [← iteratedDeriv_eq_iteratedFDeriv, ← iteratedDeriv_eq_iteratedFDeriv] at seen'
      simpa only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Pi.smul_apply, Prod.smul_snd]
        using congrArg (fun w : ℂ => (∏ j, v j) • w) seen'
  have atInput : Tendsto (T.input ∘ z) (𝓝 0) (𝓝 (complexify y)) := by
    have h := (inputSmooth 0).continuousAt
    simpa only [ContinuousAt, Function.comp_apply, at0, inputCenter] using h
  have zero : K ∘ f =ᶠ[𝓝 0] (fun _ => 0) := atInput.eventually rootEvent
  have transfer := composition_eq_of_curve_jets fSmooth gSmooth (outer a) jets
  change residualCurveJet a (K ∘ g) 0 = 0
  rw [residualCurveJet, ← iteratedDeriv_eq_iterate, ← transfer, zero.iteratedDeriv_eq a]
  simp

#print axioms firstBand_realRoot
#print axioms firstBand_start

end Hilbert16.CleanRoom.CoreSquare
