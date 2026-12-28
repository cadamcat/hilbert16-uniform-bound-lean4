import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Pending.BackgroundImaginarySlope
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CentreComparison
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.RecordedSheets
import Hilbert16.CleanRoom.Calculus.WideFirstBand
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.Rules
import Hilbert16.TerminalModels.RealFactorCharts
/-! # Recorded real sheets of any core square

The tested first-band sheets through the real branch of a core square are recorded at the real points over the far
region of a scheme, exactly as those of the room of the system: the record asks of the room only the tested sheet with
its real value and the lift of the real determination.
Source: `04-calculus.tex:93–109,233–241,675–687,905–925`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.ImplicitRoots Hilbert16.TerminalModels
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {X : CentreScheme F n q}
  {K : SheetRule Tag m n k q}

private theorem squareRealTaylor_const (M : ℕ) (c : ℂ) (v : ℝ) : realTaylor M (fun _ => c) 0 v = c := by
  unfold realTaylor
  rw [Finset.sum_eq_single 0]
  · simp [realJet]
  · intro a _ ne
    rw [realJet, ← iteratedDeriv_eq_iterate, iteratedDeriv_const, if_neg ne, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos M)) h

/-- The real branch of any core square is recorded at the real points over the far region of a scheme.
Source: `04-calculus.tex:93–109,233–241,675–687,905–925`. -/
theorem squareRealSheet_recorded (Sq : CoreSquare P) (Rq : CoreRoom Sq) (Bq : RealOrdinaryBranch Rq.problem)
    (equation_room : ∀ y ∈ Rq.problem.sourceDomain, ∀ x ∈ Metric.closedBall u Rq.problem.radius,
      ∀ i, realOrdinaryGraphInput y x ∈ (Sq.core i).realDomain) (height : 0 < X.height)
    (broad : 0 < X.broad) (sign : Bool) {y : Space (n + k)}
    (source : y ∈ Rq.problem.sourceDomain) (ordinary : packetOrdinaryInput y ∈ X.room)
    (far : packetFreeInput y ∈ farFree F (Real.exp 1 * X.level))
    (value : X.branch (Fin.append (packetOrdinaryInput y) fun l => Real.log (packetFreeInput y l)) = Bq.value y)
    (kept : ∀ᶠ z in 𝓝 (complexify y, complexify (Bq.value y)), K sign S.context.firstBand
      (Sq.context.realLift (realOrdinaryGraphInput y (Bq.value y)), none) z.1 z.2) :
    ∃ sheet : TestedSheet P sign S.context.firstBand (complexify y),
      RecordedSheet S X K sign S.context.firstBand
        (Sq.context.realLift (realOrdinaryGraphInput y (Bq.value y)), none) sheet ∧
      sheet.graph (complexify y) = complexify (Bq.value y) := by
  obtain ⟨sheet, lift, center, _⟩ := squareFirstBandTestedSheet Sq Rq Bq equation_room S.context.firstBand_zero sign source
  rw [← complexifyLinear_apply (Bq.value y), ← complexifyLinear_apply y]
  let p : Space k := packetFreeInput y
  let point : Space (n + k) := Fin.append (packetOrdinaryInput y) fun l => Real.log (p l)
  have positive (l : Fin k) : 0 < p l := far.1 l
  obtain ⟨r, r0, single⟩ := testedSheet_single_near sheet
  let v := min (min X.height 1) (r / 4)
  have v0 : 0 < v := lt_min (lt_min height one_pos) (by positivity)
  have v1 : v ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have small : 4 * v ^ X.broad ≤ r := by
    have h₁ : v ^ X.broad ≤ v := pow_le_of_le_one v0.le v1 (by omega)
    have h₂ : v ≤ r / 4 := min_le_right _ _
    linarith
  have constant (a : ℕ) (one : 1 ≤ a) (c : ℝ) : iteratedDeriv a (fun _ : ℝ => c) 0 = 0 := by
    rw [iteratedDeriv_const, if_neg (by omega)]
  have continuous : ContinuousAt sheet.graph (complexifyLinear (n + k) y) :=
    sheet.graph_smooth.continuousOn.continuousAt (sheet.domain_open.mem_nhds sheet.contains)
  have sample : CurveSample X (complexifyLinear (n + k) y) (sheet.graph (complexifyLinear (n + k) y)) v 1
      (fun _ => point) := by
    refine ⟨v0, (min_le_left _ _).trans (min_le_left _ _), le_rfl, by rw [one_pow, one_mul]; exact v1,
      ⟨contDiffAt_const, ?_, ?_, fun a one _ j => ?_, fun a one _ l => ?_⟩, fun j => ?_, ?_⟩
    · simpa only [point, Fin.append_left] using ordinary
    · have same : (fun l => Real.exp (point (Fin.natAdd n l))) = p := by
        funext l
        simp only [point, Fin.append_right, Real.exp_log (positive l)]
      rw [same]
      exact far
    · rw [constant a one, abs_zero]
      exact zero_le_one
    · rw [constant a one, abs_zero]
      exact (Real.exp_pos _).le
    · rw [squareRealTaylor_const]
      have same : ((point (Fin.castAdd k j) : ℝ) : ℂ) = complexifyLinear (n + k) y (Fin.castAdd k j) := by
        rw [complexifyLinear_apply]
        simp only [point, Fin.append_left, packetOrdinaryInput, complexify]
      rw [same, sub_self, norm_zero]
      exact pow_pos v0 _
    · have same : curveCentre X.branch X.order (fun _ => point) v = complexifyLinear q (Bq.value y) := by
        rw [complexifyLinear_apply]
        funext i
        change realTaylor X.order (fun _ => (X.branch point i : ℂ)) 0 v = _
        rw [squareRealTaylor_const, show X.branch point = Bq.value y from value]
        rfl
      rw [center, same, sub_self, norm_zero]
      exact pow_pos v0 _
  have near := sample.firstBand_near (E := fun i => (P.equation i).central) (t := sheet.lift) continuous
    ((testedSheet_zero_near sheet).mono fun w h => h.central_of_first S.context.firstBand_zero)
    (single.mono fun w h x x' hx hx' => h.2 S.context.firstBand_zero x x' (hx.trans small) (hx'.trans small))
    (fun l => ⟨(Real.log (p l) : ℂ), by
      rw [← Complex.ofReal_exp, Real.exp_log (positive l), complexifyLinear_apply]
      rfl, by rw [Complex.ofReal_im, abs_zero]; exact Real.pi_pos, by
        simp only [point, Fin.append_right, Complex.ofReal_re, sub_self, abs_zero]
        norm_num, by
        rw [squareRealTaylor_const]
        simp only [point, Fin.append_right, sub_self, norm_zero]
        exact mul_pos (pow_pos v0 _) (Real.exp_pos _)⟩)
  rw [lift] at near
  have pair : ContinuousAt (fun w => (w, sheet.graph w)) (complexifyLinear (n + k) y) := continuousAt_id.prodMk continuous
  have ruled : ∀ᶠ w in 𝓝 (complexifyLinear (n + k) y), K sign S.context.firstBand
      (Sq.context.realLift (realOrdinaryGraphInput y (Bq.value y)), none) w (sheet.graph w) := by
    refine pair.eventually (p := fun z => K sign S.context.firstBand _ z.1 z.2) ?_
    beta_reduce
    rw [center, complexifyLinear_apply, complexifyLinear_apply]
    exact kept
  obtain ⟨chosen, recorded, same, _⟩ := recordedSheet_of_near (S := S) sheet
    (Sq.context.realLift (realOrdinaryGraphInput y (Bq.value y)), none) lift (fun _ => rfl) near ruled
  exact ⟨chosen, recorded, by rw [same]; exact center⟩

#print axioms squareRealSheet_recorded

end Hilbert16.CleanRoom
