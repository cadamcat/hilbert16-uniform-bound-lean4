import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarRoom
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.PartialDerivativeSmall
import Hilbert16.CleanRoom.Calculus.RealComparisonRoom
import Hilbert16.CleanRoom.Calculus.RealContractionMargin
import Hilbert16.CleanRoom.Calculus.RealLimitRadius
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.SampledPacketTimeJets
import Hilbert16.CleanRoom.Calculus.WideCore
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Room
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.Retest.FormalArray
/-! # The real branch of a square over a whole far region

The strict contraction of a regular square holds over one ordinary neighbourhood and one whole far region.
The real branch is therefore defined and analytic there. On the common points it is the branch over any
smaller real room.
Source: `04-calculus.tex:46–77,197–241,561–586,675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CoreSquare

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots
open scoped Topology ContDiff

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

private theorem realFrame_le_one {d : ℕ} (i : Fin d) : ‖(realFrame d).vec i‖ ≤ 1 := by
  change ‖(Pi.single i (1 : ℝ) : Space d)‖ ≤ 1
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  by_cases h : j = i
  · subst h
    rw [Pi.single_eq_same, norm_one]
  · rw [Pi.single_eq_of_ne h, norm_zero]
    exact zero_le_one

/-- The strict contraction over one ordinary neighbourhood and a whole far region, on the unknown ball of the
limiting equation. Source: `04-calculus.tex:46–77,561–586,675–687`. -/
theorem regionStrictComparison (S : CoreSquare P) (reads : S.RegionReads) :
    ∃ N : Set (Space (n + q)), IsOpen N ∧ Fin.append b u ∈ N ∧
      ∀ (r : ℝ) (V : Set (Space n)), 0 < r →
        (∀ c ∈ V, ∀ x ∈ closedBall u r, Fin.append c x ∈ N ∧
          ‖(squareRealLinearization P).toContinuousLinearMap -
            fderiv ℝ (fun v => P.limitingEquation (Fin.append c v)) x‖ ≤
              1 / (8 * (‖(squareRealLinearization P).symm.toContinuousLinearMap‖ + 1))) →
        (∀ c ∈ V, ‖P.limitingEquation (Fin.append c u)‖ ≤
          r / (16 * (‖(squareRealLinearization P).symm.toContinuousLinearMap‖ + 1))) →
        ∃ T : ℝ, 0 ≤ T ∧ ∀ w ∈ farFree F T, ∀ c ∈ V, StrictRealComparison S.equation (squareRealDomain S)
          (squareRealLinearization P) u r (Fin.append c w) := by
  obtain ⟨N₀, M, openN₀, inN₀, MPositive, small⟩ := reads 2
  obtain ⟨M₂, M₂Positive, near⟩ := limitingEquation_near P
  obtain ⟨σ, σPositive, fit⟩ := Metric.eventually_nhds_iff_ball.mp (near.and (openN₀.mem_nhds inN₀))
  refine ⟨ball (Fin.append b u) (σ / 2), isOpen_ball, mem_ball_self (half_pos σPositive), ?_⟩
  intro r V rPositive limitBounds residualLimit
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
  obtain ⟨T, nonneg, read⟩ := small 0 ε εPositive
  refine ⟨T, nonneg, fun w hw c hc => ?_⟩
  let y : Space (n + k) := Fin.append c w
  have places (x : Space q) : squareRealProjection n k q (Fin.append y x) = Fin.append (Fin.append c x) w := by
    rw [squareRealProjection_append]
    funext j
    refine Fin.addCases (Fin.addCases (fun l => ?_) (fun l => ?_)) (fun l => ?_) j <;>
      simp only [realOrdinaryGraphInput, packetOrdinaryInput, packetFreeInput, y, Fin.append_left, Fin.append_right]
  have good (x : Space q) (hx : Fin.append c x ∈ ball (Fin.append b u) σ) :=
    read _ (fit _ hx).2 w hw _ (places x)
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

/-- One regular real problem of a square contains the product of an ordinary neighbourhood and a far region.
Its unknown ball lies in a given neighbourhood of the hit.
Source: `04-calculus.tex:46–77,197–241,561–586,675–687`. -/
theorem exists_regionRoom (S : CoreSquare P) (reads : S.RegionReads) {A : FlagSequence F} (sat : Saturated A)
    {near : Set (Space (n + q))} (openNear : IsOpen near) (inNear : Fin.append b u ∈ near) :
    ∃ (R : CoreRoom S) (V : Set (Space n)) (T : ℝ), IsOpen V ∧ b ∈ V ∧ 0 ≤ T ∧
      R.problem.linearization = squareRealLinearization P ∧
      (∀ c ∈ V, ∀ x ∈ closedBall u R.problem.radius, Fin.append c x ∈ near) ∧
      productSet V (farFree F T) ⊆ R.problem.sourceDomain := by
  obtain ⟨N, openN, inN, strict⟩ := regionStrictComparison S reads
  obtain ⟨r, positive, V, openV, inV, bounds, residual⟩ := squareRealLimit_radius P (openNear.inter openN) ⟨inNear, inN⟩
  obtain ⟨T, nonneg, paid⟩ := strict r V positive (fun c hc x hx =>
    ⟨(bounds c hc x hx).1.2, (bounds c hc x hx).2.2⟩) residual
  obtain ⟨a, far⟩ := (saturated_farFree sat T).exists
  obtain ⟨C, equation, rootEq, radius, linearization, ambient, _, admits⟩ :=
    real_room_from_strict_comparisons S.equation (squareRealDomain_open S) (squareRealEquation_analytic S)
      (squareRealLinearization P) u positive (paid _ far b inV)
  refine ⟨{
    problem := C
    root_eq := rootEq
    actual_equation := equation
    context_room := fun y hy x hx => ?_ }, V, T, openV, inV, nonneg, linearization, fun c hc x hx =>
      (bounds c hc x (by rwa [radius] at hx)).1.1, fun x hx => ?_⟩
  · have old := C.full_room y hy x (by simpa only [rootEq] using hx)
    rw [ambient] at old
    have parts : squareRealProjection n k q (Fin.append y x) ∈
        S.context.realDomain ∩ ⋂ i, (S.core i).realDomain := old
    simpa only [squareRealProjection_append] using parts.1
  · have h := admits _ (paid _ hx.2 _ hx.1)
    rwa [← eq_append x] at h

#print axioms regionStrictComparison
#print axioms exists_regionRoom

end Hilbert16.CleanRoom.CoreSquare
