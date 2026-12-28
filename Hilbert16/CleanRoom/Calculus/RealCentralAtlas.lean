import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FirstBandRealGerm
import Hilbert16.CleanRoom.Calculus.OldTubeEquation
import Hilbert16.CleanRoom.Calculus.OrdinaryTerminal
import Hilbert16.TerminalModels.RealFactorCharts
/-! # The central atlas of the original calculated real branch -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem)

private theorem shrinkHolomorphicRealBall {p q : ℕ} {y : Space p}
    {f : ComplexSpace p → ComplexSpace q} {g : Space p → Space q}
    (analytic : AnalyticAt ℂ f (complexify y))
    (real : ∀ᶠ t in 𝓝 y, f (complexify t) = complexify (g t)) :
    ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℂ f (ball (complexify y) r) ∧
      ∀ t : Space p, complexify t ∈ ball (complexify y) r → f (complexify t) = complexify (g t) := by
  obtain ⟨complexRadius, complexPositive, complexInside⟩ := Metric.mem_nhds_iff.mp
    analytic.eventually_analyticAt
  obtain ⟨realRadius, realPositive, realInside⟩ := Metric.mem_nhds_iff.mp real
  let r := min complexRadius realRadius
  refine ⟨r, lt_min complexPositive realPositive, fun z hz => complexInside
    (ball_subset_ball (min_le_left _ _) hz), fun t ht => realInside ?_⟩
  apply ball_subset_ball (min_le_right _ _)
  have short : 0 < r := lt_min complexPositive realPositive
  apply (dist_pi_lt_iff short).mpr
  intro j
  have point := (dist_pi_lt_iff short).mp ht j
  change dist ((t j : ℝ) : ℂ) ((y j : ℝ) : ℂ) < r at point
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm] at point
  exact point

/-- The mutually compatible holomorphic neighborhoods centered on
the actual real graph form its central atlas. At each real point the
representative retains the corresponding old primitive lift.
Source: `04-calculus.tex:233–241,675–687,915–939`. -/
theorem realChartCentralAtlas :
    ∃ central : LiftedVectorFunction Tag (n + k) q,
      (∀ r, AnalyticOnNhd ℂ (central.value r) (central.domain r)) ∧
      ∀ y : Space (n + k), y ∈ R.problem.sourceDomain →
        ∃ r : VectorRepresentativeAt central (S.context.realLift (realOrdinaryGraphInput y (B.value y)))
          (complexify y), r.value = complexify (B.value y) := by
  let Admitted := R.problem.sourceDomain
  have localRoot (y : Admitted) :
      ∃ (c : ComplexSpace (n + k) → ComplexSpace q) (r : ℝ), 0 < r ∧
        AnalyticOnNhd ℂ c (ball (complexify y.val) r) ∧
        ∀ t : Space (n + k), complexify t ∈ ball (complexify y.val) r →
          c (complexify t) = complexify (B.value t) := by
    obtain ⟨c, analytic, _, _, _, real, _⟩ := firstBandRealRootGerm R B false y.property
    have hc : AnalyticAt ℂ c (complexify y.val) := by
      simpa only [complexifyLinear_apply] using analytic
    have read : ∀ᶠ t in 𝓝 y.val, c (complexify t) = complexify (B.value t) := by
      simpa only [complexifyLinear_apply] using real
    obtain ⟨r, positive, room, actual⟩ := shrinkHolomorphicRealBall hc read
    exact ⟨c, r, positive, room, actual⟩
  choose c r positive analytic agrees using localRoot
  let central : LiftedVectorFunction Tag (n + k) q := {
    Representative := Admitted
    tag := fun y => S.context.realLift (realOrdinaryGraphInput y.val (B.value y.val))
    domain := fun y => ball (complexify y.val) (r y)
    domain_open := fun _ => isOpen_ball
    value := c
    smooth := fun y z hz => (((analytic y z hz).restrictScalars (𝕜 := ℝ)).contDiffAt).contDiffWithinAt
    overlap := fun y v _ => realCenteredSheetOverlap (c y) (c v) B.value y.val v.val (r y) (r v)
      (analytic y) (analytic v) (agrees y) (agrees v)
  }
  refine ⟨central, analytic, fun y hy => ?_⟩
  let a : Admitted := ⟨y, hy⟩
  have atCenter : complexify y ∈ ball (complexify a.val) (r a) := mem_ball_self (positive a)
  exact ⟨⟨a, atCenter, rfl⟩, agrees a y atCenter⟩

/-- The two original first-band equations have one holomorphic root
at an admitted real point. Both sets of old raw representatives are
present on a neighborhood at the actual real determination.
Source: `04-calculus.tex:93–109,233–241,905–925`. -/
theorem realFirstBand_commonRoot {y : Space (n + k)} (source : y ∈ R.problem.sourceDomain) :
    let cy := complexify y
    let mark := S.context.realLift (realOrdinaryGraphInput y (B.value y))
    ∃ c : ComplexSpace (n + k) → ComplexSpace q,
      AnalyticAt ℂ c cy ∧ c cy = complexify (B.value y) ∧
      (∀ᶠ t in 𝓝 y, c (complexify t) = complexify (B.value t)) ∧
      ∀ sign, ∀ᶠ z in 𝓝 cy,
        originalComparisonEquation P sign S.context.firstBand mark (z, c z) = 0 ∧
        ∀ i : Fin q,
          Nonempty (RepresentativeAt ((P.equation i).raw sign ⟨S.context.firstBand.castSucc, 0⟩)
            mark (ordinaryGraphInput z (c z))) := by
  let cy := complexify y
  obtain ⟨c, hc, atCenter, zero, _, real, reps⟩ := firstBandRealRootGerm R B false source
  obtain ⟨d, hd, _, zero', _, real', reps'⟩ := firstBandRealRootGerm R B true source
  simp only [complexifyLinear_apply] at hc hd atCenter zero real reps zero' real' reps'
  obtain ⟨r, hr, analytic, agrees⟩ := shrinkHolomorphicRealBall hc real
  obtain ⟨r', hr', analytic', agrees'⟩ := shrinkHolomorphicRealBall hd real'
  have same : c =ᶠ[𝓝 cy] d := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr : cy ∈ ball cy r),
      isOpen_ball.mem_nhds (mem_ball_self hr' : cy ∈ ball cy r')] with w h₁ h₂
    exact realCenteredSheetOverlap c d B.value y y r r' analytic analytic' agrees agrees' ⟨h₁, h₂⟩
  refine ⟨c, hc, atCenter, real, ?_⟩
  intro sign
  cases sign
  · exact zero.and reps
  · filter_upwards [same, zero', reps'] with w eq root present
    rw [eq]
    exact ⟨root, present⟩

#print axioms realChartCentralAtlas
#print axioms realFirstBand_commonRoot

end Hilbert16.CleanRoom
