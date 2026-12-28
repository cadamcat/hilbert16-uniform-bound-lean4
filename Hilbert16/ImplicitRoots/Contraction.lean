import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-!
# Near-identity contractions

For an equation `G x = 0` whose derivative stays within `1/2` of a fixed
invertible linearization `L`, the map `x ↦ x - L⁻¹ G x` contracts. This
gives roots in closed balls, uniqueness by comparison on convex sets, and
an invertible actual Jacobian with inverse at most `2 ‖L⁻¹‖`.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Set Metric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The coordinate concatenation `Fin.append` as a continuous linear map. -/
def appendL (𝕜 : Type*) [NontriviallyNormedField 𝕜] (R : Type*) [NormedAddCommGroup R]
    [NormedSpace 𝕜 R] (n m : ℕ) : (Fin n → R) × (Fin m → R) →L[𝕜] (Fin (n + m) → R) :=
  ContinuousLinearMap.pi fun i => Fin.addCases
    (motive := fun _ => (Fin n → R) × (Fin m → R) →L[𝕜] R)
    (fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst 𝕜 _ _))
    (fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd 𝕜 _ _)) i

@[simp]
theorem appendL_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] (R : Type*) [NormedAddCommGroup R]
    [NormedSpace 𝕜 R] (n m : ℕ) (z : (Fin n → R) × (Fin m → R)) :
    appendL 𝕜 R n m z = Fin.append z.1 z.2 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [appendL]

/-- Comparison of two points through the residual difference. -/
theorem near_identity_comparison (G : X → X) (L : X ≃L[ℝ] X) {S : Set X} (hS : Convex ℝ S)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ G x)
    (hclose : ∀ x ∈ S, ‖ContinuousLinearMap.id ℝ X -
      L.symm.toContinuousLinearMap.comp (fderiv ℝ G x)‖ ≤ (1 / 2 : ℝ))
    {x z : X} (hx : x ∈ S) (hz : z ∈ S) :
    ‖x - z‖ ≤ 2 * ‖L.symm (G x - G z)‖ := by
  set Φ : X → X := fun w => w - L.symm (G w) with hΦ
  have hΦd : ∀ w ∈ S, HasFDerivAt Φ (ContinuousLinearMap.id ℝ X -
      L.symm.toContinuousLinearMap.comp (fderiv ℝ G w)) w := fun w hw =>
    (hasFDerivAt_id w).sub (L.symm.toContinuousLinearMap.hasFDerivAt.comp w
      (hdiff w hw).hasFDerivAt)
  have hmv : ‖Φ x - Φ z‖ ≤ (1 / 2 : ℝ) * ‖x - z‖ :=
    hS.norm_image_sub_le_of_norm_fderiv_le (fun w hw => (hΦd w hw).differentiableAt)
      (fun w hw => by rw [(hΦd w hw).fderiv]; exact hclose w hw) hz hx
  have hsplit : x - z = (Φ x - Φ z) + L.symm (G x - G z) := by
    simp only [hΦ, map_sub]; abel
  have := norm_add_le (Φ x - Φ z) (L.symm (G x - G z))
  rw [← hsplit] at this
  linarith

/-- A root of a near-identity equation in a closed ball. -/
theorem near_identity_root [CompleteSpace X] (G : X → X) (L : X ≃L[ℝ] X) (c : X) {ρ : ℝ}
    (hdiff : ∀ x ∈ closedBall c ρ, DifferentiableAt ℝ G x)
    (hclose : ∀ x ∈ closedBall c ρ, ‖ContinuousLinearMap.id ℝ X -
      L.symm.toContinuousLinearMap.comp (fderiv ℝ G x)‖ ≤ (1 / 2 : ℝ))
    (hres : ‖L.symm (G c)‖ ≤ ρ / 2) :
    ∃ x ∈ closedBall c ρ, G x = 0 ∧ ‖x - c‖ ≤ 2 * ‖L.symm (G c)‖ := by
  have hρ : 0 ≤ ρ := by linarith [norm_nonneg (L.symm (G c))]
  set Φ : X → X := fun w => w - L.symm (G w) with hΦ
  have hΦd : ∀ w ∈ closedBall c ρ, HasFDerivAt Φ (ContinuousLinearMap.id ℝ X -
      L.symm.toContinuousLinearMap.comp (fderiv ℝ G w)) w := fun w hw =>
    (hasFDerivAt_id w).sub (L.symm.toContinuousLinearMap.hasFDerivAt.comp w
      (hdiff w hw).hasFDerivAt)
  have hlip : LipschitzOnWith (1 / 2 : NNReal) Φ (closedBall c ρ) := by
    refine (convex_closedBall c ρ).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun w hw => (hΦd w hw).differentiableAt) (fun w hw => ?_)
    rw [(hΦd w hw).fderiv, ← NNReal.coe_le_coe, coe_nnnorm]
    simpa using hclose w hw
  have hmaps : MapsTo Φ (closedBall c ρ) (closedBall c ρ) := by
    intro w hw
    have h1 : dist (Φ w) (Φ c) ≤ (1 / 2 : ℝ) * dist w c := by
      have := hlip.dist_le_mul w hw c (mem_closedBall_self hρ)
      simpa using this
    have h2 : dist (Φ c) c = ‖L.symm (G c)‖ := by
      simp [hΦ]
    rw [mem_closedBall] at hw ⊢
    calc dist (Φ w) c ≤ dist (Φ w) (Φ c) + dist (Φ c) c := dist_triangle _ _ _
      _ ≤ (1 / 2 : ℝ) * ρ + ρ / 2 := by
        rw [h2]; gcongr; linarith [mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ = ρ := by ring
  have hcontr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict Φ _ _) :=
    ⟨by rw [show (1 / 2 : NNReal) = 2⁻¹ by norm_num]; rw [← NNReal.coe_lt_coe]; norm_num,
      hlip.mapsToRestrict hmaps⟩
  obtain ⟨x, hx, hfix, -⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (mem_closedBall_self hρ) (edist_ne_top _ _)
  have hGx : G x = 0 := by
    have : L.symm (G x) = 0 := by
      have h := hfix.eq
      simp only [hΦ] at h
      have : x - L.symm (G x) - x = x - x := by rw [h]
      simpa using this
    simpa using congrArg L this
  refine ⟨x, hx, hGx, ?_⟩
  have := near_identity_comparison G L (convex_closedBall c ρ) hdiff hclose hx
    (mem_closedBall_self hρ)
  simpa [hGx] using this

/-- An actual Jacobian within `1/2` of a fixed invertible linearization is invertible, with
inverse at most twice the fixed inverse. -/
theorem near_identity_equiv [CompleteSpace X] (L : X ≃L[ℝ] X) (J : X →L[ℝ] X)
    (h : ‖ContinuousLinearMap.id ℝ X - L.symm.toContinuousLinearMap.comp J‖ ≤ (1 / 2 : ℝ)) :
    ∃ e : X ≃L[ℝ] X, e.toContinuousLinearMap = J ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ 2 * ‖L.symm.toContinuousLinearMap‖ := by
  set M : X →L[ℝ] X := L.symm.toContinuousLinearMap.comp J with hM
  have h' : ‖1 - M‖ < 1 := by
    have : (1 : X →L[ℝ] X) = ContinuousLinearMap.id ℝ X := rfl
    rw [this]; linarith
  set u := Units.oneSub (1 - M) h'
  have hu : (u : X →L[ℝ] X) = M := by simp [u, Units.val_oneSub]
  set e : X ≃L[ℝ] X := (ContinuousLinearEquiv.unitsEquiv ℝ X u).trans L with he
  have heJ : e.toContinuousLinearMap = J := by
    ext x
    simp only [he, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.unitsEquiv_apply, hu, hM, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨e, heJ, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  set w := e.symm z
  have hJw : J w = z := by
    rw [← heJ]; simp [w]
  have hMw : M w = L.symm z := by simp [hM, hJw]
  have hsub : ‖w - M w‖ ≤ (1 / 2 : ℝ) * ‖w‖ := by
    have : w - M w = (ContinuousLinearMap.id ℝ X - M) w := by simp
    rw [this]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have h1 : ‖w‖ ≤ ‖M w‖ + (1 / 2 : ℝ) * ‖w‖ := by
    have := norm_sub_norm_le w (M w)
    linarith
  have h2 : ‖L.symm z‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖z‖ :=
    L.symm.toContinuousLinearMap.le_opNorm z
  show ‖w‖ ≤ 2 * ‖L.symm.toContinuousLinearMap‖ * ‖z‖
  rw [hMw] at h1
  nlinarith

end Hilbert16.ImplicitRoots
