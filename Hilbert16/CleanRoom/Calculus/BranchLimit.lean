import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.CutColumns
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.EliminationCharts.ImplicitGraphScales
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.Retest.FormalArray
/-! # The real branch near the limiting graph

The real branch of a regular room is within twice the corrected residual of every point of its unknown ball. Over an
ordinary point near the ordinary point, the limiting root lies in that ball, and the residual of the square there is as
small as wanted once the free point is far enough. So the real branch is as close as wanted to the limiting root,
uniformly over one ordinary ball, on a far enough free region, and in particular at the far columns of every tuned
family. Source: `04-calculus.tex:46–77,540–605,675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}

/-- A point of the unknown ball is within twice the corrected residual of the real branch: the corrected map contracts
by one half. -/
theorem realBranch_dist_le_residual {p q : ℕ} {P : RealRegularImplicitProblem p q}
    (B : RealOrdinaryBranch P) {y : Space p} (hy : y ∈ P.sourceDomain) {x : Space q}
    (hx : x ∈ closedBall P.root P.radius) :
    ‖x - B.value y‖ ≤ 2 * ‖P.linearization.symm (P.equation (Fin.append y x))‖ := by
  let h : Space q → Space q := fun v => P.equation (Fin.append y v)
  let g : Space q → Space q := fun v => v - P.linearization.symm (h v)
  have hβ : B.value y ∈ closedBall P.root P.radius :=
    closedBall_subset_closedBall (by linarith [P.radius_positive]) (B.inside y hy)
  have hdiff : ∀ v ∈ closedBall P.root P.radius, DifferentiableAt ℝ h v := fun v hv => by
    have inner : HasFDerivAt (fun w : Space q => EliminationNumerics.srcIncl p q y + EliminationNumerics.unkIncl p q w)
        (EliminationNumerics.unkIncl p q) v :=
      (EliminationNumerics.unkIncl p q).hasFDerivAt.const_add _
    have e : h = P.equation ∘ fun w => EliminationNumerics.srcIncl p q y + EliminationNumerics.unkIncl p q w := by
      funext w
      simp only [h, Function.comp_apply, ← EliminationNumerics.append_eq_add]
    rw [e]
    have hmem : EliminationNumerics.srcIncl p q y + EliminationNumerics.unkIncl p q v ∈ P.ambient := by
      rw [← EliminationNumerics.append_eq_add]
      exact P.full_room y hy v hv
    exact (P.analytic _ hmem).differentiableAt.comp v inner.differentiableAt
  have hg : ∀ v ∈ closedBall P.root P.radius, HasFDerivAt g
      (ContinuousLinearMap.id ℝ (Space q) -
        P.linearization.symm.toContinuousLinearMap.comp (fderiv ℝ h v)) v := fun v hv =>
    (hasFDerivAt_id v).sub
      (P.linearization.symm.toContinuousLinearMap.hasFDerivAt.comp v (hdiff v hv).hasFDerivAt)
  have gbound : ∀ v ∈ closedBall P.root P.radius, ‖fderiv ℝ g v‖ ≤ 1 / 2 := fun v hv => by
    rw [(hg v hv).fderiv]
    exact P.derivative_close y hy v hv
  have step := (convex_closedBall P.root P.radius).norm_image_sub_le_of_norm_fderiv_le
    (fun v hv => (hg v hv).differentiableAt) gbound hβ hx
  have hz : h (B.value y) = 0 := B.equation y hy
  have eg : g x - g (B.value y) = (x - B.value y) - P.linearization.symm (h x) := by
    simp only [g, hz, map_zero, sub_zero]
    abel
  rw [eg] at step
  have tri : ‖x - B.value y‖ ≤
      ‖(x - B.value y) - P.linearization.symm (h x)‖ + ‖P.linearization.symm (h x)‖ := by
    calc ‖x - B.value y‖ =
          ‖((x - B.value y) - P.linearization.symm (h x)) + P.linearization.symm (h x)‖ := by
          rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hle : ‖x - B.value y‖ ≤ 1 / 2 * ‖x - B.value y‖ + ‖P.linearization.symm (h x)‖ :=
    tri.trans (add_le_add step le_rfl)
  change ‖x - B.value y‖ ≤ 2 * ‖P.linearization.symm (h x)‖
  linarith

/-- The limiting input over an ordinary point is that point followed by its limiting root. -/
theorem limitRealInput_split (L : OrdinaryImplicitLimit P) (x : Space n) :
    L.realInput x = Fin.append x (fun j => L.realInput x (Fin.natAdd n j)) := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · rw [Fin.append_left]
    exact L.real_source x l
  · rw [Fin.append_right]

/-- Two points with one ordinary part are as far apart as their unknown parts. -/
theorem norm_append_sub_append_le {a c : ℕ} (x : Space a) (v w : Space c) {ρ : ℝ} (positive : 0 < ρ)
    (close : ‖v - w‖ < ρ) : ‖Fin.append x v - Fin.append x w‖ < ρ := by
  refine (pi_norm_lt_iff positive).mpr fun j => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · simpa only [Pi.sub_apply, Fin.append_left, sub_self, norm_zero] using positive
  · simpa only [Pi.sub_apply, Fin.append_right] using (norm_le_pi_norm (v - w) l).trans_lt close

/-- Over one ordinary ball about the ordinary point, the real branch of a room of a wide square is as close as wanted to
the limiting root on a far enough free region. Source: `04-calculus.tex:46–77,540–605,675–687`. -/
theorem WideSquare.branch_near_limit (X : WideSquare S W) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    (L : OrdinaryImplicitLimit P) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ρ : ℝ, 0 < ρ → ∃ T : ℝ, 0 ≤ T ∧ ∀ x : Space n, ‖x - b‖ < κ → ∀ p ∈ farFree F T,
      Fin.append x p ∈ room.problem.sourceDomain →
      x ∈ L.realDomain ∧ ‖Fin.append x (B.value (Fin.append x p)) - L.realInput x‖ < ρ := by
  classical
  obtain ⟨N, M, openN, inN, -, reads⟩ := X.reads 0
  let size := ‖room.problem.linearization.symm.toContinuousLinearMap‖
  have sized : 0 ≤ size := norm_nonneg _
  obtain ⟨σ, σ0, σN⟩ := Metric.isOpen_iff.mp openN _ inN
  let r₀ := min σ room.problem.radius
  have r₀0 : 0 < r₀ := lt_min σ0 room.problem.radius_positive
  obtain ⟨κ₁, κ₁0, κ₁fit⟩ := Metric.continuousAt_iff.mp L.real_analytic.continuousAt r₀ r₀0
  obtain ⟨κ₂, κ₂0, κ₂fit⟩ := Metric.isOpen_iff.mp L.real_open b L.real_contains
  refine ⟨min κ₁ κ₂, lt_min κ₁0 κ₂0, fun ρ ρ0 => ?_⟩
  let ε := ρ / (4 * (size + 1))
  have ε0 : 0 < ε := by positivity
  obtain ⟨T, T0, read⟩ := reads 0 ε ε0
  refine ⟨T, T0, fun x hx p hp source => ?_⟩
  have hx₁ : dist x b < κ₁ := by
    rw [dist_eq_norm]
    exact hx.trans_le (min_le_left _ _)
  have limitRoom : x ∈ L.realDomain := κ₂fit (by
    rw [mem_ball, dist_eq_norm]
    exact hx.trans_le (min_le_right _ _))
  have near : ‖L.realInput x - Fin.append b u‖ < r₀ := by
    rw [← dist_eq_norm, ← L.real_base]
    exact κ₁fit hx₁
  let v : Space q := fun j => L.realInput x (Fin.natAdd n j)
  have split : L.realInput x = Fin.append x v := limitRealInput_split L x
  have vBall : v ∈ closedBall room.problem.root room.problem.radius := by
    rw [room.root_eq, mem_closedBall, dist_eq_norm]
    have part : ‖v - u‖ ≤ ‖L.realInput x - Fin.append b u‖ := by
      rw [split]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
      have h := norm_le_pi_norm (Fin.append x v - Fin.append b u) (Fin.natAdd n j)
      simpa only [Pi.sub_apply, Fin.append_right] using h
    linarith [min_le_right σ room.problem.radius]
  have inN' : L.realInput x ∈ N := σN (by
    rw [mem_ball, dist_eq_norm]
    exact near.trans_le (min_le_left _ _))
  -- the residual of the square at the limiting root
  let z : Space ((n + k) + q) := Fin.append (Fin.append x p) v
  have projection : squareRealProjection n k q z = Fin.append (L.realInput x) p := by
    have ordinaryPart : packetOrdinaryInput (Fin.append x p) = x := funext fun l => Fin.append_left x p l
    have freePart : packetFreeInput (Fin.append x p) = p := funext fun l => Fin.append_right x p l
    rw [squareRealProjection_append, realOrdinaryGraphInput, ordinaryPart, freePart, split]
  have reading := read (L.realInput x) inN' p hp z projection
  have zero (c : Fin q) : ((P.equation c).coefficient true 0).value (Blueprint.complexify (L.realInput x)) = 0 := by
    have h := L.equation true c _ (L.real_complex_room x limitRoom)
    rw [L.reality x limitRoom] at h
    exact h
  have residual : ‖room.problem.equation (Fin.append (Fin.append x p) v)‖ ≤ ε := by
    refine (pi_norm_le_iff_of_nonneg ε0.le).mpr fun c => ?_
    rw [room.actual_equation]
    have h := reading.value c
    rw [zero c, sub_zero, Complex.norm_real] at h
    exact h
  have distance := realBranch_dist_le_residual B source vBall
  have operator := room.problem.linearization.symm.toContinuousLinearMap.le_opNorm
    (room.problem.equation (Fin.append (Fin.append x p) v))
  change ‖room.problem.linearization.symm (room.problem.equation (Fin.append (Fin.append x p) v))‖ ≤
    size * ‖room.problem.equation (Fin.append (Fin.append x p) v)‖ at operator
  have product : size * ‖room.problem.equation (Fin.append (Fin.append x p) v)‖ ≤ (size + 1) * ε :=
    mul_le_mul (by linarith) residual (norm_nonneg _) (by positivity)
  have value : (size + 1) * ε = ρ / 4 := by
    dsimp only [ε]
    field_simp
  have final : ‖B.value (Fin.append x p) - v‖ < ρ := by
    rw [norm_sub_rev]
    linarith
  refine ⟨limitRoom, ?_⟩
  rw [split]
  exact norm_append_sub_append_le x _ _ ρ0 final

/-- At the far columns of every tuned family over one ordinary ball about the ordinary point, the real branch of a room
of a wide square is as close as wanted to the limiting root. Source: `04-calculus.tex:46–77,540–605,675–687`. -/
theorem WideSquare.familyBranch_near_limit (X : WideSquare S W) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem) (L : OrdinaryImplicitLimit P) {A₀ : FlagSequence F} (sat : Saturated A₀) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ρ : ℝ, 0 < ρ → ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
      (∀ i, TunedFreeRules (A.test i).path) → ∃ far : RateThreshold m, CommonFar A far ∧
        ∀ i t, (A.test i).workingAnchor - R.backstep ≤ t → far.Ready (A.test i).path t →
          ‖(A.test i).ordinary.real_reference t - b‖ < κ →
          packetRealSourcePath (A.test i) t ∈ room.problem.sourceDomain →
          (A.test i).ordinary.real_reference t ∈ L.realDomain ∧
          ‖Fin.append ((A.test i).ordinary.real_reference t) (B.value (packetRealSourcePath (A.test i) t)) -
            L.realInput ((A.test i).ordinary.real_reference t)‖ < ρ := by
  obtain ⟨κ, κ0, near⟩ := X.branch_near_limit room B L
  refine ⟨κ, κ0, fun ρ ρ0 R ι A tuned => ?_⟩
  obtain ⟨T, T0, close⟩ := near ρ ρ0
  obtain ⟨far, common, free⟩ := controlledFamily_farFree_closed sat A tuned T0
  exact ⟨far, common, fun i t cut ready hx source =>
    close _ hx (pathFreePoint (A.test i).path t) (free i t cut ready) source⟩

#print axioms realBranch_dist_le_residual
#print axioms limitRealInput_split
#print axioms norm_append_sub_append_le
#print axioms WideSquare.branch_near_limit
#print axioms WideSquare.familyBranch_near_limit

end Hilbert16.CleanRoom
