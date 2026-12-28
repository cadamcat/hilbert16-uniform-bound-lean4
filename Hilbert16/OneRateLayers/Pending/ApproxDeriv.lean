import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChargeTransformAnalytic
import Hilbert16.OneRateLayers.Pending.FullDriftProfile
import Hilbert16.OneRateLayers.Pending.OneRateBoxOpen
import Hilbert16.OneRateLayers.Pending.ProfileFlow
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Derivative of the approximate solution along fast time
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma layerFastProfile_hasDerivAt (S : LayerSpec) (q D : ℂ) (w : LayerBoundedPoint S) :
    HasDerivAt (fun D' => layerFastProfile S q D' w)
      ((Fin.append
        (fun i => -(S.left.weight i : ℂ) * (w.1 i * Complex.exp (-(S.left.weight i : ℂ) * D)))
        (fun i => (S.right.weight i : ℂ) * (w.2.1 i * Complex.exp (-(S.right.weight i : ℂ) * (q - D))))) :
        ComplexSpace (layerFastDimension S))
      D := by
  apply hasDerivAt_pi.2
  intro i
  unfold layerFastDimension at i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [layerFastProfile, Fin.append_left]
    have h1 : HasDerivAt (fun D' => -(S.left.weight i : ℂ) * D') (-(S.left.weight i : ℂ)) D := by
      simpa using (hasDerivAt_id D).const_mul (-(S.left.weight i : ℂ))
    have h2 := (h1.cexp).const_mul (w.1 i)
    convert h2 using 1
    ring
  · simp only [layerFastProfile, Fin.append_right]
    have h1 : HasDerivAt (fun D' => q - D') (-1) D :=
      (hasDerivAt_id' D).const_sub q
    have h2 : HasDerivAt (fun D' => -(S.right.weight i : ℂ) * (q - D')) (S.right.weight i : ℂ) D := by
      have h := h1.const_mul (-(S.right.weight i : ℂ))
      convert h using 1
      ring
    have h3 := (h2.cexp).const_mul (w.2.1 i)
    convert h3 using 1
    ring

private lemma layerFlowFast_hasDerivAt_zero (S : LayerSpec) (q D : ℂ) (w : LayerBoundedPoint S) :
    HasDerivAt (fun τ => layerFlowFast S τ (layerFastProfile S q D w))
      ((Fin.append
        (fun i => -(S.left.weight i : ℂ) * (w.1 i * Complex.exp (-(S.left.weight i : ℂ) * D)))
        (fun i => (S.right.weight i : ℂ) * (w.2.1 i * Complex.exp (-(S.right.weight i : ℂ) * (q - D))))) :
        ComplexSpace (layerFastDimension S))
      0 := by
  apply hasDerivAt_pi.2
  intro i
  unfold layerFastDimension at i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [layerFlowFast, Fin.append_left, layerFastProfile]
    have h1 : HasDerivAt (fun τ => -(S.left.weight i : ℂ) * τ) (-(S.left.weight i : ℂ)) 0 := by
      simpa using (hasDerivAt_id 0).const_mul (-(S.left.weight i : ℂ))
    have h2 := (h1.cexp).const_mul (w.1 i * Complex.exp (-(S.left.weight i : ℂ) * D))
    convert h2 using 1
    simp
    ring
  · simp only [layerFlowFast, Fin.append_right, layerFastProfile]
    have h1 : HasDerivAt (fun τ => (S.right.weight i : ℂ) * τ) (S.right.weight i : ℂ) 0 := by
      simpa using (hasDerivAt_id 0).const_mul (S.right.weight i : ℂ)
    have h2 := (h1.cexp).const_mul (w.2.1 i * Complex.exp (-(S.right.weight i : ℂ) * (q - D)))
    convert h2 using 1
    simp
    ring

/- Proof sketch. Let `η = w.2.2.2`, `h = q⁻¹`, `T z = chargeTransform N K J z.1 z.2.1 z.2.2`, analytic hence differentiable at `((D / q, U (D / q), η), layerFastProfile S q D w, h)` by `analyticOnNhd_chargeTransform` (the box is open, `oneRateBox_isOpen`; `‖E‖ < N.fastRadius`). The map `D' ↦ ((D' / q, U (D' / q), η), layerFastProfile S q D' w, h)` has derivative `((q⁻¹, U' q⁻¹, 0), deriv of the profile, 0)` (`hU.comp` with `D' ↦ D' / q`; the profile is a `Fin.append` of exponentials). Chain rule (`HasFDerivAt.comp_hasDerivAt`) and splitting the Fréchet derivative into the three partial derivatives (each partial derivative is the `deriv` of the corresponding one-variable slice: compose with the affine slice maps and use uniqueness of derivatives) give `deriv = q⁻¹ * U' + q⁻¹ * ∂ₛT + ∂ᵤT * (q⁻¹ * U') + ∂_D T`. Here `q⁻¹ * U' = Complex.exp (-q) * chargeDrift … = chargeFullDrift N K J x (layerFastProfile S q D w) h` (`chargeFullDrift_layerFastProfile`, `hq`) and `∂_D T = deriv (fun τ => T x (layerFlowFast S τ E)) 0` by `layerFastProfile_add` (translate `D' = D + τ`). The target is `R.field (…) - layerNormalResidual …`; unfold `layerNormalResidual`, `reducedApprox` and `ring`. -/
set_option maxHeartbeats 800000

/-- The approximate solution has fast-time derivative equal to the rectified field at the approximate state minus the normalization residual at the reduced state, when the reduced state solves the reduced drift in complex slow time. -/
theorem reducedApprox_hasDerivAt {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) {U : ℂ → ℂ} {q D : ℂ} (hq : q ≠ 0)
    {w : LayerBoundedPoint S}
    (hU : HasDerivAt U (q * Complex.exp (-q) *
      chargeDrift N K J w (D / q, U (D / q), w.2.2.2) (Complex.exp (-q)) q⁻¹) (D / q))
    (hx : (D / q, U (D / q), w.2.2.2) ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (hE : ‖layerFastProfile S q D w‖ < N.fastRadius) :
    HasDerivAt (reducedApprox N K J U q w)
      (R.field ((D / q, reducedApprox N K J U q w D, w.2.2.2), layerFastProfile S q D w) -
        layerNormalResidual N K J (D / q, U (D / q), w.2.2.2) (layerFastProfile S q D w) q⁻¹) D := by
  set x₀ : OneRatePoint S.ordinaryDimension := (D / q, U (D / q), w.2.2.2)
  set E₀ : ComplexSpace (layerFastDimension S) := layerFastProfile S q D w
  set h₀ : ℂ := q⁻¹
  set z₀ : OneRatePoint S.ordinaryDimension × ComplexSpace (layerFastDimension S) × ℂ := (x₀, E₀, h₀)
  set E' : ComplexSpace (layerFastDimension S) :=
    (Fin.append
      (fun i => -(S.left.weight i : ℂ) * (w.1 i * Complex.exp (-(S.left.weight i : ℂ) * D)))
      (fun i => (S.right.weight i : ℂ) * (w.2.1 i * Complex.exp (-(S.right.weight i : ℂ) * (q - D)))) :
      ComplexSpace (layerFastDimension S))
  set C : ℂ := chargeFullDrift N K J x₀ E₀ h₀

  have hDq : HasDerivAt (fun D' => D' / q) q⁻¹ D := by
    simpa [one_div] using (hasDerivAt_id D).div_const q

  have hU_val : q * Complex.exp (-q) *
      chargeDrift N K J w x₀ (Complex.exp (-q)) q⁻¹ * q⁻¹ = C := by
    change q * Complex.exp (-q) * chargeDrift N K J w x₀ (Complex.exp (-q)) q⁻¹ * q⁻¹ =
      chargeFullDrift N K J x₀ E₀ h₀
    rw [chargeFullDrift_layerFastProfile N K J hx q D w q⁻¹]
    have hqinv : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
    calc q * Complex.exp (-q) * chargeDrift N K J w x₀ (Complex.exp (-q)) q⁻¹ * q⁻¹
      _ = (q * q⁻¹) * (Complex.exp (-q) * chargeDrift N K J w x₀ (Complex.exp (-q)) q⁻¹) := by ring
      _ = 1 * (Complex.exp (-q) * chargeDrift N K J w x₀ (Complex.exp (-q)) q⁻¹) := by rw [hqinv]
      _ = Complex.exp (-q) * chargeDrift N K J w x₀ (Complex.exp (-q)) q⁻¹ := by ring

  have hU_comp : HasDerivAt (fun D' => U (D' / q)) C D := by
    have h := hU.comp D hDq
    rwa [hU_val] at h

  have hg1 : HasDerivAt (fun D' => (D' / q, U (D' / q), w.2.2.2))
      (q⁻¹, C, (0 : ComplexSpace S.ordinaryDimension)) D :=
    hDq.prodMk (hU_comp.prodMk (hasDerivAt_const D w.2.2.2))
  have hg2 := layerFastProfile_hasDerivAt S q D w
  have hg3 : HasDerivAt (fun _ : ℂ => q⁻¹) 0 D := hasDerivAt_const D q⁻¹

  have hg : HasDerivAt (fun D' => ((D' / q, U (D' / q), w.2.2.2), layerFastProfile S q D' w, q⁻¹))
      ((q⁻¹, C, (0 : ComplexSpace S.ordinaryDimension)), E', 0) D :=
    hg1.prodMk (hg2.prodMk hg3)

  set T : OneRatePoint S.ordinaryDimension × ComplexSpace (layerFastDimension S) × ℂ → ℂ :=
    fun z => chargeTransform N K J z.1 z.2.1 z.2.2
  have hT_an : AnalyticAt ℂ T z₀ :=
    (analyticOnNhd_chargeTransform N K J) z₀
      ⟨hx, Metric.mem_ball.2 (by simpa [dist_zero_right] using hE), trivial⟩
  have hT_diff : DifferentiableAt ℂ T z₀ := hT_an.differentiableAt
  set L := fderiv ℂ T z₀
  have hT_fderiv : HasFDerivAt T L z₀ := hT_diff.hasFDerivAt

  have hT_comp : HasDerivAt
      (fun D' => chargeTransform N K J (D' / q, U (D' / q), w.2.2.2) (layerFastProfile S q D' w) q⁻¹)
      (L ((q⁻¹, C, (0 : ComplexSpace S.ordinaryDimension)), E', 0)) D :=
    hT_fderiv.comp_hasDerivAt_of_eq D hg rfl

  have hgs : HasDerivAt (fun s => ((s, U (D / q), w.2.2.2), E₀, h₀))
      ((1, 0, (0 : ComplexSpace S.ordinaryDimension)), 0, 0) (D / q) :=
    ((hasDerivAt_id' (D / q)).prodMk ((hasDerivAt_const (D / q) (U (D / q))).prodMk
      (hasDerivAt_const (D / q) w.2.2.2))).prodMk
      ((hasDerivAt_const (D / q) E₀).prodMk (hasDerivAt_const (D / q) h₀))
  have hTs : HasDerivAt (fun s => chargeTransform N K J (s, U (D / q), w.2.2.2) E₀ h₀)
      (L ((1, 0, 0), 0, 0)) (D / q) :=
    hT_fderiv.comp_hasDerivAt_of_eq (D / q) hgs rfl
  have h_deriv_s : deriv (fun s => chargeTransform N K J (s, U (D / q), w.2.2.2) E₀ h₀) (D / q) =
      L ((1, 0, 0), 0, 0) := hTs.deriv

  have hgy : HasDerivAt (fun y => ((D / q, y, w.2.2.2), E₀, h₀))
      ((0, 1, (0 : ComplexSpace S.ordinaryDimension)), 0, 0) (U (D / q)) :=
    ((hasDerivAt_const (U (D / q)) (D / q)).prodMk ((hasDerivAt_id' (U (D / q))).prodMk
      (hasDerivAt_const (U (D / q)) w.2.2.2))).prodMk
      ((hasDerivAt_const (U (D / q)) E₀).prodMk (hasDerivAt_const (U (D / q)) h₀))
  have hTy : HasDerivAt (fun y => chargeTransform N K J (D / q, y, w.2.2.2) E₀ h₀)
      (L ((0, 1, 0), 0, 0)) (U (D / q)) :=
    hT_fderiv.comp_hasDerivAt_of_eq (U (D / q)) hgy rfl
  have h_deriv_y : deriv (fun y => chargeTransform N K J (D / q, y, w.2.2.2) E₀ h₀) (U (D / q)) =
      L ((0, 1, 0), 0, 0) := hTy.deriv

  have hgtau : HasDerivAt (fun τ => (x₀, layerFlowFast S τ E₀, h₀))
      (((0 : ℂ), (0 : ℂ), (0 : ComplexSpace S.ordinaryDimension)), E', 0) 0 :=
    ((hasDerivAt_const 0 x₀.1).prodMk ((hasDerivAt_const 0 x₀.2.1).prodMk
      (hasDerivAt_const 0 x₀.2.2))).prodMk
      ((layerFlowFast_hasDerivAt_zero S q D w).prodMk (hasDerivAt_const 0 h₀))
  have hz0_eq : z₀ = (x₀, layerFlowFast S 0 E₀, h₀) := by
    have h : layerFastProfile S q D w = layerFlowFast S 0 E₀ := by
      have h1 := layerFastProfile_add S q D 0 w
      rw [add_zero] at h1
      exact h1
    change (x₀, E₀, h₀) = (x₀, layerFlowFast S 0 E₀, h₀)
    rw [← h]
  have hTtau : HasDerivAt (fun τ => chargeTransform N K J x₀ (layerFlowFast S τ E₀) h₀)
      (L ((0, 0, 0), E', 0)) 0 :=
    hT_fderiv.comp_hasDerivAt_of_eq 0 hgtau hz0_eq
  have h_deriv_tau : deriv (fun τ => chargeTransform N K J x₀ (layerFlowFast S τ E₀) h₀) 0 =
      L ((0, 0, 0), E', 0) := hTtau.deriv

  have hv : ((q⁻¹, C, (0 : ComplexSpace S.ordinaryDimension)), E', (0 : ℂ)) =
      q⁻¹ • (((1 : ℂ), (0 : ℂ), (0 : ComplexSpace S.ordinaryDimension)),
        (0 : ComplexSpace (layerFastDimension S)), (0 : ℂ)) +
      C • (((0 : ℂ), (1 : ℂ), (0 : ComplexSpace S.ordinaryDimension)),
        (0 : ComplexSpace (layerFastDimension S)), (0 : ℂ)) +
      (((0 : ℂ), (0 : ℂ), (0 : ComplexSpace S.ordinaryDimension)), E', (0 : ℂ)) := by
    ext <;> simp

  have hL_split : L ((q⁻¹, C, (0 : ComplexSpace S.ordinaryDimension)), E', 0) =
      q⁻¹ * deriv (fun s => chargeTransform N K J (s, x₀.2.1, x₀.2.2) E₀ h₀) x₀.1 +
      deriv (fun y => chargeTransform N K J (x₀.1, y, x₀.2.2) E₀ h₀) x₀.2.1 * C +
      deriv (fun τ => chargeTransform N K J x₀ (layerFlowFast S τ E₀) h₀) 0 := by
    rw [hv, map_add, map_add, map_smul, map_smul]
    rw [← h_deriv_s, ← h_deriv_y, ← h_deriv_tau]
    simp only [smul_eq_mul]
    ring

  have h_sum := hU_comp.add hT_comp
  have h_approx_eq : ((fun D' => U (D' / q)) +
      fun D' => chargeTransform N K J (D' / q, U (D' / q), w.2.2.2) (layerFastProfile S q D' w) q⁻¹) =
      reducedApprox N K J U q w := by
    ext D'
    rfl
  rw [h_approx_eq] at h_sum
  have h_target : R.field ((D / q, reducedApprox N K J U q w D, w.2.2.2), layerFastProfile S q D w) -
      layerNormalResidual N K J (D / q, U (D / q), w.2.2.2) (layerFastProfile S q D w) q⁻¹ =
      C + L ((q⁻¹, C, (0 : ComplexSpace S.ordinaryDimension)), E', 0) := by
    rw [hL_split]
    unfold layerNormalResidual reducedApprox
    dsimp only
    ring

  rw [h_target]
  exact h_sum

end Hilbert16.OneRateLayers
