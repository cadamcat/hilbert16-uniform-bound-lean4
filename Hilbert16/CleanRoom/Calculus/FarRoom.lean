import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.BranchRayJets
import Hilbert16.CleanRoom.Calculus.ClosedPointReads
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.GraphProductRoom
import Hilbert16.CleanRoom.Calculus.PartialDerivativeSmall
import Hilbert16.CleanRoom.Calculus.RealComparisonRoom
import Hilbert16.CleanRoom.Calculus.RealContractionMargin
import Hilbert16.CleanRoom.Calculus.RealPacketContraction
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.SampledPacketTimeJets
import Hilbert16.CleanRoom.Calculus.SquareRealReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.Retest.FormalArray
/-! # One real room for the far points of all explicit families

The strict contraction of a regular square holds, over one ordinary neighbourhood, at the far columns of
the tuned paths, explicit from their working starts, of every controlled family. The real room of the branch contains every input with the strict
contraction. It therefore contains the product of one ordinary ball with a free room that holds all these
far free points and all chosen real targets. The free room is fixed before any request.
Source: `04-calculus.tex:46–77,197–241,561–586,675–687,825–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots
open scoped Topology ContDiff

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

private theorem realFrame_le_one {d : ℕ} (i : Fin d) : ‖(realFrame d).vec i‖ ≤ 1 := by
  change ‖(Pi.single i (1 : ℝ) : Space d)‖ ≤ 1
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  by_cases h : j = i
  · subst h
    rw [Pi.single_eq_same, norm_one]
  · rw [Pi.single_eq_of_ne h, norm_zero]
    exact zero_le_one

/-- Near the hit the limiting equation is the leading coefficient and has a bounded second derivative.
Source: `04-calculus.tex:197–221,561–586`. -/
theorem limitingEquation_near (P : OrdinaryImplicitProblem Tag F n q b u) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ v in 𝓝 (Fin.append b u),
      (∀ c, ((P.equation c).coefficient true 0).value (Blueprint.complexify v) = (P.limitingEquation v c : ℂ)) ∧
        ContDiffAt ℝ 2 P.limitingEquation v ∧
        ∀ word : Fin 2 → Fin q, ‖iteratedFDeriv ℝ 2 P.limitingEquation v
          (fun e => (realFrame (n + q)).vec (Fin.natAdd n (word e)))‖ ≤ M := by
  have continuous : ContinuousAt (fun v => ‖iteratedFDeriv ℝ 2 P.limitingEquation v‖) (Fin.append b u) :=
    ((P.limiting_analytic.contDiffAt (n := 2)).continuousAt_iteratedFDeriv le_rfl).norm
  refine ⟨‖iteratedFDeriv ℝ 2 P.limitingEquation (Fin.append b u)‖ + 1, by positivity, ?_⟩
  filter_upwards [Filter.eventually_all.mpr fun c => leadingCoefficient_eventually P c,
    P.limiting_analytic.eventually_analyticAt, continuous.eventually (gt_mem_nhds (lt_add_one _))] with v eq an small
  refine ⟨eq, an.contDiffAt, fun word => ?_⟩
  refine ((iteratedFDeriv ℝ 2 P.limitingEquation v).le_opNorm _).trans (le_trans ?_ small.le)
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Fin.prod_univ_two]
  exact mul_le_one₀ (realFrame_le_one _) (norm_nonneg _) (realFrame_le_one _)

/-- The strict contraction at the far columns of all tuned families, explicit from their working starts, a lead past a lower end beyond the cut, where a
threshold fixed with the family is ready and from one unit before which the free inputs stay in the room, over one
ordinary neighbourhood and the unknown ball of the limiting equation. Source: `04-calculus.tex:46–77,561–586,675–687`. -/
theorem farStrictComparison (S : RealSquarePacketSystem P) {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} (large : 2 < power) (serves : ServesFrame S.context mark order power)
    (slow : SlowBackgrounds S.context) (anchors : PacketRegimeWitness C₀)
    (laws : ∀ c, AngularChartLaw (S.tuple.core c) S.context power mark) :
    ∃ (N : Set (Space (n + q))) (jets : ℕ), IsOpen N ∧ Fin.append b u ∈ N ∧
      ∀ (r : ℝ) (V : Set (Space n)), 0 < r →
        (∀ c ∈ V, ∀ x ∈ closedBall u r, Fin.append c x ∈ N ∧
          ‖(squareRealLinearization P).toContinuousLinearMap -
            fderiv ℝ (fun v => P.limitingEquation (Fin.append c v)) x‖ ≤
              1 / (8 * (‖(squareRealLinearization P).symm.toContinuousLinearMap‖ + 1))) →
        (∀ c ∈ V, ‖P.limitingEquation (Fin.append c u)‖ ≤
          r / (16 * (‖(squareRealLinearization P).symm.toContinuousLinearMap‖ + 1))) →
        ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
          (A : ControlledPacketTests F b₁ R₁ ι),
          jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder →
          (∀ i, TunedFreeRules (A.test i).path) →
          (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
          ∃ (far start : RateThreshold m) (lead : ℝ), CommonFar A far ∧ CommonFar A start ∧ 0 ≤ lead ∧
            ∀ i (lower t : ℝ), (A.test i).workingAnchor - R₁.backstep < lower →
              FreeRay S.context (A.test i).path (lower - 1) → start.Ready (A.test i).path lower → lower + lead < t →
              pathFreePoint (A.test i).path t ∈ S.context.freeDomain → far.Ready (A.test i).path t →
              ∀ c ∈ V, StrictRealComparison S.equation (squareRealDomain S) (squareRealLinearization P) u r
                (Fin.append c (pathFreePoint (A.test i).path t)) := by
  obtain ⟨N₀, jets, openN₀, inN₀, reads⟩ := closedPointReads S large serves slow anchors laws 2
  obtain ⟨M₂, M₂Positive, near⟩ := limitingEquation_near P
  obtain ⟨σ, σPositive, fit⟩ := Metric.eventually_nhds_iff_ball.mp (near.and (openN₀.mem_nhds inN₀))
  refine ⟨ball (Fin.append b u) (σ / 2), jets, isOpen_ball, mem_ball_self (half_pos σPositive), ?_⟩
  intro r V rPositive limitBounds residualLimit n₁ b₁ R₁ ι A jetOrder taylorOrder tuned explicit
  obtain ⟨start, M, lead, commonStart, MPositive, lead0, small⟩ := reads A jetOrder taylorOrder tuned explicit
  let size := ‖(squareRealLinearization P).symm.toContinuousLinearMap‖
  have sized : 0 ≤ size := norm_nonneg _
  let ε₁ := 1 / (8 * (size + 1))
  let ε₀ := r / (16 * (size + 1))
  have ε₁Positive : 0 < ε₁ := by positivity
  have ε₀Positive : 0 < ε₀ := by positivity
  let K : ℝ := q * q * M + q * q * M₂
  have KNonneg : 0 ≤ K := by positivity
  let h := min (σ / 4) (ε₁ / (2 * (K + 1)))
  have hPositive : 0 < h := by positivity
  have hσ : h ≤ σ / 4 := min_le_left _ _
  have hK : K * h ≤ ε₁ / 2 := by
    calc K * h ≤ (K + 1) * (ε₁ / (2 * (K + 1))) :=
          mul_le_mul (by linarith) (min_le_right _ _) hPositive.le (by linarith)
      _ = ε₁ / 2 := by field_simp
  let ε := min ε₀ (ε₁ * h / 4)
  have εPositive : 0 < ε := by positivity
  have εh : 2 * ε / h ≤ ε₁ / 2 := by
    rw [div_le_iff₀ hPositive]
    have := min_le_right ε₀ (ε₁ * h / 4)
    change ε ≤ _ at this
    linarith
  obtain ⟨far, common, read⟩ := small 0 ε εPositive
  refine ⟨far, start, lead 0 ε, common, commonStart, lead0 0 ε,
    fun i lower t cut ray readyStart before free ready c hc => ?_⟩
  let w := pathFreePoint (A.test i).path t
  let y : Space (n + k) := Fin.append c w
  have places (x : Space q) : squareRealProjection n k q (Fin.append y x) = Fin.append (Fin.append c x) w := by
    rw [squareRealProjection_append]
    funext j
    refine Fin.addCases (Fin.addCases (fun l => ?_) (fun l => ?_)) (fun l => ?_) j <;>
      simp only [realOrdinaryGraphInput, packetOrdinaryInput, packetFreeInput, y, Fin.append_left, Fin.append_right]
  have good (x : Space q) (hx : Fin.append c x ∈ ball (Fin.append b u) σ) :=
    read i lower t cut ray readyStart before free ready _ (fit _ hx).2 _ (places x)
  have half (x : Space q) (hx : x ∈ closedBall u r) : Fin.append c x ∈ ball (Fin.append b u) (σ / 2) :=
    (limitBounds c hc x hx).1
  have whole (x : Space q) (hx : x ∈ closedBall u r) : Fin.append c x ∈ ball (Fin.append b u) σ :=
    ball_subset_ball (by linarith) (half x hx)
  have inner (x : Space q) (hx : x ∈ closedBall u r) (v : Space q) (hv : v ∈ closedBall x h) :
      Fin.append c v ∈ ball (Fin.append b u) σ := by
    have old := mem_ball_iff_norm.mp (half x hx)
    have move := mem_closedBall_iff_norm.mp hv
    refine mem_ball_iff_norm.mpr ((pi_norm_lt_iff σPositive).mpr fun j => ?_)
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · have part := norm_le_pi_norm (Fin.append c x - Fin.append b u) (Fin.castAdd q l)
      simp only [Pi.sub_apply, Fin.append_left] at part ⊢
      linarith
    · have part := norm_le_pi_norm (Fin.append c x - Fin.append b u) (Fin.natAdd n l)
      have shift := norm_le_pi_norm (v - x) l
      simp only [Pi.sub_apply, Fin.append_right] at part shift ⊢
      have triangle := norm_add_le (v l - x l) (x l - u l)
      rw [sub_add_sub_cancel] at triangle
      linarith
  have value (x : Space q) (hx : Fin.append c x ∈ ball (Fin.append b u) σ) :
      ‖S.equation (Fin.append y x) - P.limitingEquation (Fin.append c x)‖ ≤ ε := by
    refine (pi_norm_le_iff_of_nonneg εPositive.le).mpr fun e => ?_
    have h := (good x hx).value e
    rw [(fit _ hx).1.1 e, ← Complex.ofReal_sub, Complex.norm_real] at h
    exact h
  have smooth (x : Space q) (hx : Fin.append c x ∈ ball (Fin.append b u) σ) :
      ContDiffAt ℝ 2 S.equation (Fin.append y x) := (squareRealEquation_analytic S _ (good x hx).room).contDiffAt
  have unknownSlots (word : Fin 2 → Fin q) (e : Fin 2) :
      Fin.natAdd (n + k) (word e) ∉ range (timePacketFreeSlots n k q) := by
    rintro ⟨l, hl⟩
    have := congrArg Fin.val hl
    change (Fin.castAdd q (Fin.natAdd n l)).val = _ at this
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have derivative (x : Space q) (hx : x ∈ closedBall u r) :
      ‖fderiv ℝ (fun v => S.equation (Fin.append y v)) x -
        fderiv ℝ (fun v => P.limitingEquation (Fin.append c v)) x‖ ≤ ε₁ := by
    have centre : x ∈ closedBall x h := mem_closedBall_self hPositive.le
    have first (v : Space q) (hv : v ∈ closedBall x h) :
        DifferentiableAt ℝ (fun v => S.equation (Fin.append y v)) v :=
      ((smooth v (inner x hx v hv)).differentiableAt (by norm_num)).comp v (unknownInsert_hasFDerivAt y v).differentiableAt
    have second (v : Space q) (hv : v ∈ closedBall x h) :
        DifferentiableAt ℝ (fun v => P.limitingEquation (Fin.append c v)) v :=
      ((fit _ (inner x hx v hv)).1.2.1.differentiableAt (by norm_num)).comp v
        (unknownInsert_hasFDerivAt c v).differentiableAt
    have split (v : Space q) (hv : v ∈ closedBall x h) :
        fderiv ℝ (fun v => S.equation (Fin.append y v) - P.limitingEquation (Fin.append c v)) v =
          fderiv ℝ (fun v => S.equation (Fin.append y v)) v -
            fderiv ℝ (fun v => P.limitingEquation (Fin.append c v)) v :=
      ((first v hv).hasFDerivAt.sub (second v hv).hasFDerivAt).fderiv
    have varyFirst := unknownDerivative_vary (f := S.equation) (y := y) hPositive.le MPositive.le
      (fun v hv => smooth v (inner x hx v hv))
      (fun v hv word => (good v (inner x hx v hv)).ordinary 2 le_rfl (fun e => Fin.natAdd (n + k) (word e))
        (unknownSlots word))
    have varySecond := unknownDerivative_vary (f := P.limitingEquation) (y := c) hPositive.le M₂Positive.le
      (fun v hv => (fit _ (inner x hx v hv)).1.2.1) (fun v hv word => (fit _ (inner x hx v hv)).1.2.2 word)
    have total := fderiv_le_of_small
      (f := fun v => S.equation (Fin.append y v) - P.limitingEquation (Fin.append c v)) (K := K * h) hPositive (by positivity) εPositive.le
      (fun v hv => (first v hv).sub (second v hv)) (fun v hv => value v (inner x hx v hv))
      (fun v hv => by
        rw [split v hv, split x centre, sub_sub_sub_comm]
        refine (norm_sub_le _ _).trans ((add_le_add (varyFirst v hv) (varySecond v hv)).trans (le_of_eq ?_))
        dsimp only [K]
        ring)
    rw [split x centre] at total
    linarith
  exact strictRealComparison_of_errors S.equation (squareRealDomain S) (squareRealLinearization P) u rPositive y
    (fun x => P.limitingEquation (Fin.append c x)) (fun x hx => (good x (whole x hx)).room)
    (fun x hx => (limitBounds c hc x hx).2) derivative (residualLimit c hc)
    ((value u (whole u (mem_closedBall_self rPositive.le))).trans (min_le_left _ _))

/-- One real room and one product room, fixed before all requests, contain the far free points of the
tuned paths of every controlled family, explicit from their working starts, a lead past a ready lower end beyond the cut.
Source: `04-calculus.tex:46–77,197–241,561–586,675–687,825–855`. -/
theorem exists_farRoom (S : RealSquarePacketSystem P) {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} (large : 2 < power) (serves : ServesFrame S.context mark order power)
    (slow : SlowBackgrounds S.context) (anchors : PacketRegimeWitness C₀)
    (laws : ∀ c, AngularChartLaw (S.tuple.core c) S.context power mark) (L : ∀ i, OrdinaryPacketLimit (S.field i))
    (request : PacketRequest m (n + q) k (Fin.append b u)) {D : Set (Space n)} (openD : IsOpen D) (baseD : b ∈ D) :
    ∃ (R : PacketRealImplicitRoom S) (G : GraphProductRoom R D) (jets : ℕ),
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
        (A : ControlledPacketTests F b₁ R₁ ι),
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder →
        (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∃ (far start : RateThreshold m) (lead : ℝ), CommonFar A far ∧ CommonFar A start ∧ 0 ≤ lead ∧
          ∀ i (lower t : ℝ), (A.test i).workingAnchor - R₁.backstep < lower →
            FreeRay S.context (A.test i).path (lower - 1) → start.Ready (A.test i).path lower → lower + lead < t →
            pathFreePoint (A.test i).path t ∈ S.context.freeDomain → far.Ready (A.test i).path t →
            pathFreePoint (A.test i).path t ∈ G.free := by
  obtain ⟨N, jets, openN, inN, strict⟩ := farStrictComparison S large serves slow anchors laws
  obtain ⟨r, V, R, rPositive, openV, baseV, limitBounds, residualLimit, admits⟩ :=
    realPacketRoom_near S L (fun i => (S.tuple.free_domain i).symm.le) request openN inN
  obtain ⟨G, contains⟩ := exists_graphProductRoom R request openD baseD openV baseV
  refine ⟨R, G, jets, fun A jetOrder taylorOrder tuned explicit => ?_⟩
  obtain ⟨far, start, lead, common, commonStart, lead0, paid⟩ :=
    strict r V rPositive limitBounds residualLimit A jetOrder taylorOrder tuned explicit
  exact ⟨far, start, lead, common, commonStart, lead0, fun i lower t cut ray readyStart before free ready =>
    contains _ fun c hc => admits _ (paid i lower t cut ray readyStart before free ready c hc)⟩

#print axioms limitingEquation_near
#print axioms farStrictComparison
#print axioms exists_farRoom

end Hilbert16.CleanRoom
