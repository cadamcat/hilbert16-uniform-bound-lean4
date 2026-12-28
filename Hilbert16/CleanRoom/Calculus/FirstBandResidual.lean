import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.ResidualCurveJet
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.OldTubeEquation
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.RealCentralAtlas
import Hilbert16.CleanRoom.Calculus.RealPathInput
import Hilbert16.CleanRoom.Calculus.VerticalAnalyticTaylor
import Hilbert16.DifferentialClearing.TaylorResidual
import Hilbert16.PacketCalculus.TriangularAnalytic
/-! # The initial residual of the actual first-band equations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.FlagContours
open scoped Topology ContDiff

private theorem composition_eq_of_curve_jets
    {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : ℝ → E} {K : E → V} {s : ℝ} {a : ℕ}
    (smooth : ContDiffAt ℝ a f s) (smooth' : ContDiffAt ℝ a g s)
    (outer : ContDiffAt ℝ a K (f s))
    (jets : ∀ j ≤ a, iteratedFDeriv ℝ j f s = iteratedFDeriv ℝ j g s) :
    iteratedDeriv a (K ∘ f) s = iteratedDeriv a (K ∘ g) s := by
  have at_anchor : f s = g s := by
    simpa only [iteratedFDeriv_zero_apply] using
      congrArg (fun D => D (fun _ : Fin 0 => 0)) (jets 0 (Nat.zero_le a))
  have outer' : ContDiffAt ℝ a K (g s) := at_anchor ▸ outer
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [iteratedFDeriv_comp outer smooth le_rfl, iteratedFDeriv_comp outer' smooth' le_rfl, ← at_anchor]
  congr 1
  unfold FormalMultilinearSeries.taylorComp
  apply Finset.sum_congr rfl
  intro c _
  unfold FormalMultilinearSeries.compAlongOrderedFinpartition
  congr 1
  funext i
  exact jets (c.partSize i) (c.partSize_le i)

/-- The old first-band equation evaluated at the real Taylor candidate
has zero vertical residual jets at its real end. The equation uses the
actual old real lift and the actual composite real reference of the
test, for both signs.
Source: `04-calculus.tex:825–839,856–887`. -/
theorem firstBand_initialResidualJets_of_domains
    {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
    {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
    (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem)
    {O : PacketRequest m n k b} (T : PacketTest F n b O) {t : ℝ}
    (ordinary : (t : ℂ) ∈ T.ordinary.domain) (path : T.path.start < t)
    (source : packetRealSourcePath T t ∈ R.problem.sourceDomain)
    (sign : Bool) {N a : ℕ} (order : a ≤ N) :
    let mark := S.context.realLift (realOrdinaryGraphInput (packetRealSourcePath T t)
      (B.value (packetRealSourcePath T t)))
    residualCurveJet a (fun v =>
      originalComparisonEquation P sign S.context.firstBand mark
        (T.input (atHeight sign t v), branchTaylor B.value T N (atHeight sign t v))) 0 = 0 := by
  let y := packetRealSourcePath T t
  let mark := S.context.realLift (realOrdinaryGraphInput y (B.value y))
  let K := originalComparisonEquation P sign S.context.firstBand mark
  obtain ⟨c, analytic, _, real, signedZero⟩ := realFirstBand_commonRoot R B source
  change AnalyticAt ℂ c (complexify y) at analytic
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
  have inputAt : ContDiffAt ℝ a T.input (z 0) := by
    rw [at0]
    exact (inputAnalytic.restrictScalars (𝕜 := ℝ)).contDiffAt
  have rootAt : ContDiffAt ℝ a (c ∘ T.input) (z 0) := by
    rw [at0]
    exact (composed.restrictScalars (𝕜 := ℝ)).contDiffAt
  have inputSmooth : ContDiffAt ℝ a (T.input ∘ z) 0 :=
    inputAt.comp _ (zSmooth.contDiffAt.of_le (by exact_mod_cast (le_top : (a : ℕ∞) ≤ ⊤)))
  have rootSmooth : ContDiffAt ℝ a ((c ∘ T.input) ∘ z) 0 :=
    rootAt.comp _ (zSmooth.contDiffAt.of_le (by exact_mod_cast (le_top : (a : ℕ∞) ≤ ⊤)))
  have polynomial : ContDiff ℝ a (fun v => branchTaylor B.value T N (z v)) := by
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
  have fSmooth : ContDiffAt ℝ a f 0 := inputSmooth.prodMk rootSmooth
  have gSmooth : ContDiffAt ℝ a g 0 := inputSmooth.prodMk polynomial.contDiffAt
  have jets (j : ℕ) (hj : j ≤ a) : iteratedFDeriv ℝ j f 0 = iteratedFDeriv ℝ j g 0 := by
    have hj' : (j : ℕ∞ω) ≤ a := by exact_mod_cast hj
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
  have rootEvent := signedZero sign
  have atInput : Tendsto (T.input ∘ z) (𝓝 0) (𝓝 (complexify y)) := by
    have h := inputSmooth.continuousAt
    simpa only [ContinuousAt, Function.comp_apply, at0, inputCenter] using h
  have zero : K ∘ f =ᶠ[𝓝 0] (fun _ => 0) := (atInput.eventually rootEvent).mono fun v h => h.1
  have present : ∀ i, Nonempty (RepresentativeAt
      ((P.equation i).raw sign ⟨S.context.firstBand.castSucc, 0⟩) mark
      (ordinaryGraphInput (f 0).1 (f 0).2)) := by
    have h := ((atInput.eventually rootEvent).self_of_nhds).2
    simpa only [f, Function.comp_apply] using h
  have outer : ContDiffAt ℝ a K (f 0) :=
    ((originalComparisonEquation_first_analytic (P := P) (tube := {(f 0)}) S.context.firstBand_zero
      (fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ present) _ (mem_singleton _)).restrictScalars
       (𝕜 := ℝ)).contDiffAt
  have transfer := composition_eq_of_curve_jets fSmooth gSmooth outer jets
  change residualCurveJet a (K ∘ g) 0 = 0
  rw [residualCurveJet, ← iteratedDeriv_eq_iterate, ← transfer, zero.iteratedDeriv_eq a]
  simp

/-- The first piece starts at a real point of the first band strictly
past the prescribed backstep.
Source: `04-calculus.tex:46–77,825–839,856–887`. -/
theorem firstBand_initialResidualJets_of_backstep
    {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
    {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
    (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem)
    {O : PacketRequest m n k b} (T : PacketTest F n b O) {t : ℝ}
    (after : T.workingAnchor - O.backstep < t)
    (source : packetRealSourcePath T t ∈ R.problem.sourceDomain)
    (sign : Bool) {N a : ℕ} (order : a ≤ N) :
    let mark := S.context.realLift (realOrdinaryGraphInput (packetRealSourcePath T t)
      (B.value (packetRealSourcePath T t)))
    residualCurveJet a (fun v =>
      originalComparisonEquation P sign S.context.firstBand mark
        (T.input (atHeight sign t v), branchTaylor B.value T N (atHeight sign t v))) 0 = 0 := by
  let band := S.context.firstBand
  have room := T.root_ray_of_cut_lt band S.context.firstBand_zero true after
  have ordinary := (T.room_ordinary_range room).1
  have common : T.geometry.commonStart < t := T.geometry_backstep.trans_lt after
  exact firstBand_initialResidualJets_of_domains R B T ordinary
    (T.geometry.path_start.trans_lt common) source sign order

/-- The initial residual on the original forward real ray.
Source: `04-calculus.tex:825–839,856–887`. -/
theorem firstBand_initialResidualJets
    {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
    {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
    (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem)
    {O : PacketRequest m n k b} (T : PacketTest F n b O) {t : ℝ}
    (after : T.workingAnchor < t) (source : packetRealSourcePath T t ∈ R.problem.sourceDomain)
    (sign : Bool) {N a : ℕ} (order : a ≤ N) :
    let mark := S.context.realLift (realOrdinaryGraphInput (packetRealSourcePath T t)
      (B.value (packetRealSourcePath T t)))
    residualCurveJet a (fun v =>
      originalComparisonEquation P sign S.context.firstBand mark
        (T.input (atHeight sign t v), branchTaylor B.value T N (atHeight sign t v))) 0 = 0 :=
  firstBand_initialResidualJets_of_backstep R B T
    ((sub_le_self _ O.backstep_nonnegative).trans_lt after) source sign order

#print axioms firstBand_initialResidualJets_of_domains
#print axioms firstBand_initialResidualJets_of_backstep
#print axioms firstBand_initialResidualJets

end Hilbert16.CleanRoom
