import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.Weighted.Pending.FastFieldEstimates
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

private theorem analyticAt_finAppend {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {m n : ℕ} {f : V → ComplexSpace m} {g : V → ComplexSpace n} {x : V}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => Fin.append (f y) (g y)) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hf) j
  · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hg) j

private theorem complexify_append {m n : ℕ} (A : Space m) (B : Space n) :
    complexify (Fin.append A B) = Fin.append (complexify A) (complexify B) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [complexify]

private theorem norm_complexify_mixed_real {n : ℕ} (x : Space n) :
    ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (complexify x) j

private theorem norm_complexify_mixedProfiles_le (R : MixedRateList) {L W t : ℝ}
    (hL : 0 < L) (hr : ∀ j, 0 < R.rate (W / L) j) (ht : 0 ≤ t)
    (e : Space R.count) :
    ‖complexify (mixedProfiles R L W t e)‖ ≤ ‖e‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg e)).mpr
  intro j
  have hprofile : 0 ≤ R.rate (W / L) j * L * t :=
    mul_nonneg (mul_nonneg (hr j).le hL.le) ht
  have hexp : Real.exp (-R.rate (W / L) j * L * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hneg : -R.rate (W / L) j * L * t = -(R.rate (W / L) j * L * t) := by ring
    rw [hneg]
    exact neg_nonpos.mpr hprofile
  calc
    ‖complexify (mixedProfiles R L W t e) j‖ =
        ‖e j‖ * Real.exp (-R.rate (W / L) j * L * t) := by
          simp only [complexify, mixedProfiles, Complex.norm_real, Real.norm_eq_abs,
            norm_mul, abs_of_nonneg (Real.exp_nonneg _)]
    _ ≤ ‖e j‖ * 1 := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
    _ ≤ ‖e‖ := by rw [mul_one]; exact norm_le_pi_norm e j

private theorem complexify_mixedProfiles_eq (R : MixedRateList) {L W t : ℝ}
    (hslope : ∀ j, R.slope j = 0) (e : Space R.count) :
    complexify (mixedProfiles R L W t e) =
      mixedComplexProfiles R (L : ℂ) (W : ℂ) (t : ℂ) (complexify e) := by
  funext j
  simp [complexify, mixedProfiles, mixedComplexProfiles, MixedRateList.rate, hslope j,
    Complex.ofReal_exp]

private theorem mixedFastField_state_lipschitz {S : MixedSpec} (h : S.damped = true)
    (L W : ℂ) (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count)
    (η : ComplexSpace S.ordinaryDimension) (hE : ‖E‖ < S.profileRadius)
    (hH : ‖H‖ < S.profileRadius)
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < S.stateRadius) :
    LipschitzOnWith
      ⟨‖W‖ + ‖L‖ * (S.field.bound / ((S.stateRadius - r) / 4)), by
        have hδ : 0 < (S.stateRadius - r) / 4 := div_pos (sub_pos.mpr hr) (by norm_num)
        exact add_nonneg (norm_nonneg W)
          (mul_nonneg (norm_nonneg L) (div_nonneg S.field.bound_positive.le hδ.le))⟩
      (fun z => -W * z + L * S.field.value
        (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η))
      (Metric.closedBall 0 r) := by
  have hcenter : (S.stateCenter : ℂ) = 0 := by simp [S.damped_center h]
  let ψ : ℂ → ℂ := fun z => S.field.value
    (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η)
  let ρ : ℝ := (S.stateRadius - r) / 4
  let R' : ℝ := (S.stateRadius + r) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hR' : 0 < R' := by dsimp [R']; linarith [S.stateRadius_positive, hr0]
  have hR'lt : R' < S.stateRadius := by dsimp [R']; linarith
  have hρR' : ρ + R' < S.stateRadius := by dsimp [ρ, R']; linarith
  have hψan : ∀ z ∈ Metric.ball (0 : ℂ) S.stateRadius, AnalyticAt ℂ ψ z := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have hzc : ‖z - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      simpa [hcenter, sub_zero] using hz
    have hdom := S.larger_room E H z η hE hH hzc hη
    let m : ℂ → ComplexSpace (S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
      fun u => Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => u)) η
    have hEH : AnalyticAt ℂ (fun _ : ℂ => Fin.append E H) z :=
      analyticAt_finAppend analyticAt_const analyticAt_const
    have hstate : AnalyticAt ℂ (fun u : ℂ => fun _ : Fin 1 => u) z := by
      apply analyticAt_pi_iff.mpr
      intro i
      exact analyticAt_id
    have hEHz : AnalyticAt ℂ
        (fun u => Fin.append (Fin.append E H) (fun _ : Fin 1 => u)) z :=
      analyticAt_finAppend hEH hstate
    have hmap : AnalyticAt ℂ m z := analyticAt_finAppend hEHz analyticAt_const
    have hfield : AnalyticAt ℂ S.field.value (m z) := S.field.analytic (m z) hdom
    simpa [Function.comp_def, ψ, m] using AnalyticAt.comp hfield hmap
  have hψdiff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) S.stateRadius) := by
    intro z hz
    exact (hψan z hz).differentiableAt.differentiableWithinAt
  have hψbound : ∀ z ∈ Metric.ball (0 : ℂ) S.stateRadius, ‖ψ z‖ ≤ S.field.bound := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have hzc : ‖z - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      simpa [hcenter, sub_zero] using hz
    exact S.field.bounded _ (S.larger_room E H z η hE hH hzc hη)
  have hderiv : ∀ z ∈ Metric.ball (0 : ℂ) R',
      ‖deriv ψ z‖ ≤ S.field.bound / ρ := by
    intro z hz
    have hsub : Metric.closedBall z ρ ⊆ Metric.ball (0 : ℂ) S.stateRadius := by
      intro y hy
      rw [Metric.mem_closedBall] at hy
      rw [mem_ball_zero_iff]
      have hzy : ‖y - z‖ ≤ ρ := by simpa [dist_eq_norm] using hy
      have htri : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by
        simpa [dist_eq_norm, dist_zero_right] using dist_triangle y z (0 : ℂ)
      have hz' : ‖z‖ < R' := by simpa [mem_ball_zero_iff] using hz
      linarith
    have hdiffCl : DiffContOnCl ℂ ψ (Metric.ball z ρ) := hψdiff.diffContOnCl_ball hsub
    have hsphere : ∀ y ∈ Metric.sphere z ρ, ‖ψ y‖ ≤ S.field.bound := by
      intro y hy
      exact hψbound y (hsub (Metric.sphere_subset_closedBall hy))
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdiffCl hsphere
  have hdiffR' : ∀ z ∈ Metric.ball (0 : ℂ) R', DifferentiableAt ℂ ψ z := by
    intro z hz
    have hzFull : z ∈ Metric.ball (0 : ℂ) S.stateRadius := by
      rw [mem_ball_zero_iff] at hz ⊢
      exact (show ‖z‖ < R' from by simpa [mem_ball_zero_iff] using hz).trans hR'lt
    exact (hψan z hzFull).differentiableAt
  have hfieldLip {z z' : ℂ} (hz : z ∈ Metric.closedBall 0 r) (hz' : z' ∈ Metric.closedBall 0 r) :
      ‖ψ z - ψ z'‖ ≤ (S.field.bound / ρ) * ‖z - z'‖ := by
    have hz0 : ‖z‖ ≤ r := by simpa [mem_closedBall_zero_iff] using hz
    have hz'0 : ‖z'‖ ≤ r := by simpa [mem_closedBall_zero_iff] using hz'
    have hrR' : r < R' := by dsimp [R']; linarith
    have hzm : z ∈ Metric.ball (0 : ℂ) R' := by
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_lt hz0 hrR'
    have hz'm : z' ∈ Metric.ball (0 : ℂ) R' := by
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_lt hz'0 hrR'
    have hlip := (convex_ball (0 : ℂ) R').norm_image_sub_le_of_norm_deriv_le
      hdiffR' hderiv hz'm hzm
    exact hlip
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz z' hz'
  rw [dist_eq_norm]
  have hlinear : ‖-W * z - (-W * z')‖ = ‖W‖ * ‖z - z'‖ := by
    rw [show -W * z - (-W * z') = -W * (z - z') by ring, norm_mul, norm_neg]
  have hfield := hfieldLip hz hz'
  have hscaled : ‖L * (ψ z - ψ z')‖ ≤ (‖L‖ * (S.field.bound / ρ)) * ‖z - z'‖ := by
    rw [norm_mul]
    calc
      ‖L‖ * ‖ψ z - ψ z'‖ ≤ ‖L‖ * ((S.field.bound / ρ) * ‖z - z'‖) :=
        mul_le_mul_of_nonneg_left hfield (norm_nonneg _)
      _ = (‖L‖ * (S.field.bound / ρ)) * ‖z - z'‖ := by ring
  have hsum := norm_add_le (-W * (z - z')) (L * (ψ z - ψ z'))
  have heq : (-W * z + L * ψ z) - (-W * z' + L * ψ z') =
      (-W * (z - z')) + L * (ψ z - ψ z') := by ring
  rw [heq]
  calc
    ‖-W * (z - z') + L * (ψ z - ψ z')‖ ≤
        ‖-W * (z - z')‖ + ‖L * (ψ z - ψ z')‖ := hsum
    _ = ‖W‖ * ‖z - z'‖ + ‖L * (ψ z - ψ z')‖ := by
      rw [norm_mul, norm_neg]
    _ ≤ ‖W‖ * ‖z - z'‖ +
        (‖L‖ * (S.field.bound / ρ)) * ‖z - z'‖ := by nlinarith [hscaled]
    _ = (‖W‖ + ‖L‖ * (S.field.bound / ρ)) * ‖z - z'‖ := by ring
    _ = (‖W‖ + ‖L‖ * (S.field.bound / ((S.stateRadius - r) / 4))) * dist z z' := by
      simp [ρ, dist_eq_norm]

/- Proof sketch. Put `(L, W, e, d, z₀, η) := C.layout x`, `P := mixedKernelPoint C x` (complexified). The real kernel solution
`w t := (K.solution x t : ℂ)` satisfies `w 0 = z₀` (`K.solution_initial`, `C.input_identity`), stays in `‖w t‖ < S.stateRadius`
(`C.trajectory_room`, `S.damped_center h`), and `HasDerivWithinAt w (mixedFastField S L W t (w t) P) (Icc 0 1) t`:
`K.solution_derivative` with `C.field_identity` (damped branch `-W z`), `mixedProfiles` complexify to `mixedComplexProfiles`
(`Complex.ofReal_exp`, slope `0` not needed: the rate formula is the same) and `S.field.value` at a complexified real point is the
complexification of `realValue` (`S.field.real_values`; the point is in the domain by `S.larger_room`). Both `w` and `z` stay in
the compact disk `‖·‖ ≤ r'` for some `r' < S.stateRadius` (continuity on `[0, 1]`; `z` even in half the disk). On that disk the
field is Lipschitz in the state, uniformly in `t ∈ [0,1]` (Cauchy estimate with margin `S.stateRadius - r'`; profiles bounded), so
`w = z` on `[0, 1]` (Gronwall, e.g. `ODE_solution_unique_of_mem_Icc_right` on `ℂ`). Hence `z 1 = K.solution x 1 = K.transfer x`
(`K.transfer_identity`). -/
/-- At an admitted real argument the actual transfer is the endpoint of any solution of the damped equation from the same
input that stays in half the state disk. Source: `08-mixed.tex:3–39`. -/
theorem mixedFast_transfer_eq_of_solution {S : MixedSpec} (h : S.damped = true) {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (x : Space a) (hx : x ∈ K.domain) (z : ℝ → ℂ)
    (hz0 : z 0 = (mixedKernelPoint C x).2.2.1)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, ‖z t‖ < S.stateRadius / 2 ∧
      HasDerivWithinAt z (mixedFastField S ((C.layout x).1 : ℂ) ((C.layout x).2.1 : ℂ) t (z t) (mixedKernelPoint C x))
        (Icc 0 1) t) :
    (K.transfer x : ℂ) = z 1 := by
  let w : ℝ → ℂ := fun t => (K.solution x t : ℂ)
  rcases hlay : C.layout x with ⟨L, W, e, d, z₀, η⟩
  have hadm := (C.admitted x).mp hx
  rcases hadm with ⟨hL, hW, _, hrateL, hrateR, _, _, he, hd, hz₀, hη⟩
  have hlayL : (C.layout x).1 = L :=
    congrArg (fun q : MixedArguments S.left.count S.right.count S.ordinaryDimension => q.1) hlay
  have hlayW : (C.layout x).2.1 = W :=
    congrArg (fun q : MixedArguments S.left.count S.right.count S.ordinaryDimension => q.2.1) hlay
  have hlayE : (C.layout x).2.2.1 = e :=
    congrArg (fun q : MixedArguments S.left.count S.right.count S.ordinaryDimension => q.2.2.1) hlay
  have hlayD : (C.layout x).2.2.2.1 = d :=
    congrArg (fun q : MixedArguments S.left.count S.right.count S.ordinaryDimension => q.2.2.2.1) hlay
  have hlayZ : (C.layout x).2.2.2.2.1 = z₀ :=
    congrArg (fun q : MixedArguments S.left.count S.right.count S.ordinaryDimension => q.2.2.2.2.1) hlay
  have hlayη : (C.layout x).2.2.2.2.2 = η :=
    congrArg (fun q : MixedArguments S.left.count S.right.count S.ordinaryDimension => q.2.2.2.2.2) hlay
  have hL' : 0 < L := by rw [← hlayL]; exact hL
  have hrateL' : ∀ j, 0 < S.left.rate (W / L) j := by
    intro j
    rw [← hlayW, ← hlayL]
    exact hrateL j
  have hrateR' : ∀ j, 0 < S.right.rate (W / L) j := by
    intro j
    rw [← hlayW, ← hlayL]
    exact hrateR j
  have he' : ‖e‖ < C.amplitude := by rw [← hlayE]; exact he
  have hd' : ‖d‖ < C.amplitude := by rw [← hlayD]; exact hd
  have hηBound : ‖η - S.parameterCenter‖ < C.parameterSlack := by
    rw [← hlayη]
    exact hη
  have hcenter : S.stateCenter = 0 := S.damped_center h
  have hP : mixedKernelPoint C x =
      (complexify e, complexify d, (z₀ : ℂ), complexify η) := by
    simp [mixedKernelPoint, hlay]
  have hPstate : (mixedKernelPoint C x).2.2.1 = (z₀ : ℂ) := by rw [hP]
  have hinput := C.input_identity x hx
  simp only [hlay] at hinput
  have hw0 : w 0 = (mixedKernelPoint C x).2.2.1 := by
    dsimp [w]
    rw [K.solution_initial x hx, hinput]
    exact hPstate.symm
  have hzroom : ∀ t ∈ Icc (0 : ℝ) 1, ‖z t‖ < S.stateRadius := by
    intro t ht
    exact (hz t ht).1.trans (half_lt_self S.stateRadius_positive)
  have hwroom : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ < S.stateRadius := by
    intro t ht
    have h := C.trajectory_room x hx t ht
    rw [hcenter, sub_zero] at h
    simpa [w, Complex.norm_real, Real.norm_eq_abs] using h
  have hwd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt w (mixedFastField S (L : ℂ) (W : ℂ) t (w t) (mixedKernelPoint C x))
        (Icc 0 1) t := by
    intro t ht
    have hstate := K.solution_room x hx t ht
    have hfi := C.field_identity x t (K.solution x t) hstate hx
    simp only [hlay] at hfi
    have hleft := norm_complexify_mixedProfiles_le S.left hL' hrateL' ht.1 e
    have hright := norm_complexify_mixedProfiles_le S.right hL' hrateR' (sub_nonneg.mpr ht.2) d
    have hE : ‖complexify (mixedProfiles S.left L W t e)‖ < S.profileRadius :=
      lt_of_le_of_lt hleft (lt_trans he' C.amplitude_small)
    have hH : ‖complexify (mixedProfiles S.right L W (1 - t) d)‖ < S.profileRadius :=
      lt_of_le_of_lt hright (lt_trans hd' C.amplitude_small)
    have hη' : ‖complexify η - complexify S.parameterCenter‖ < S.parameterRadius := by
      have heq : complexify η - complexify S.parameterCenter = complexify (η - S.parameterCenter) := by
        funext j
        simp [complexify]
      rw [heq, norm_complexify_mixed_real]
      exact lt_trans hηBound C.parameterSlack_small
    have hstate' : ‖w t - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      have h := C.trajectory_room x hx t ht
      rw [hcenter, sub_zero] at h
      simpa [w, hcenter, Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h
    have hdom := S.larger_room (complexify (mixedProfiles S.left L W t e))
      (complexify (mixedProfiles S.right L W (1 - t) d)) (w t) (complexify η)
      hE hH hstate' hη'
    let X : Space (S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
      Fin.append (Fin.append (Fin.append (mixedProfiles S.left L W t e)
        (mixedProfiles S.right L W (1 - t) d)) (fun _ : Fin 1 => K.solution x t)) η
    have hargs : complexify X = Fin.append
        (Fin.append (Fin.append (complexify (mixedProfiles S.left L W t e))
          (complexify (mixedProfiles S.right L W (1 - t) d)))
          (fun _ : Fin 1 => w t)) (complexify η) := by
      have hstateAppend : complexify (fun _ : Fin 1 => K.solution x t) =
          (fun _ : Fin 1 => w t) := by
        funext j
        rfl
      simp [X, complexify_append, hstateAppend, w]
    have hreal := S.field.real_values X (by
      change complexify X ∈ S.field.domain
      rw [hargs]
      exact hdom)
    have hvalue : (S.field.realValue X : ℂ) = S.field.value (complexify X) := by
      apply Complex.ext
      · rfl
      · simp only [BoundedAnalyticField.realValue, Complex.ofReal_im]
        exact hreal.symm
    have hprofE := complexify_mixedProfiles_eq S.left (L := L) (W := W) (t := t)
      (fun j => ((S.damped_rates h).1 j).1) e
    have hprofH := complexify_mixedProfiles_eq S.right (L := L) (W := W) (t := 1 - t)
      (fun j => ((S.damped_rates h).2 j).1) d
    have hprofH' : complexify (mixedProfiles S.right L W (1 - t) d) =
        mixedComplexProfiles S.right (L : ℂ) (W : ℂ) (1 - (t : ℂ)) (complexify d) := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_one] using hprofH
    have hfield : ((K.field (x, t, K.solution x t) : ℝ) : ℂ) =
        mixedFastField S (L : ℂ) (W : ℂ) t (w t) (mixedKernelPoint C x) := by
      rw [hfi]
      unfold mixedFastField
      simp only [h, if_true, hP]
      rw [← hprofE, ← hprofH']
      rw [hargs] at hvalue
      rw [← hvalue]
      push_cast
      ring
    have hd := (K.solution_derivative x hx t ht).ofReal_comp
    have hd' : HasDerivAt w ((K.field (x, t, K.solution x t) : ℝ) : ℂ) t := by
      simpa [w] using hd
    have hd'' : HasDerivAt w (mixedFastField S (L : ℂ) (W : ℂ) t (w t)
        (mixedKernelPoint C x)) t := by rw [← hfield]; exact hd'
    exact hd''.hasDerivWithinAt
  have hzc : ContinuousOn z (Icc (0 : ℝ) 1) := fun t ht => (hz t ht).2.continuousWithinAt
  have hwc : ContinuousOn w (Icc (0 : ℝ) 1) := fun t ht =>
    ((hwd t ht).continuousWithinAt)
  have hzabs : ContinuousOn (fun t => ‖z t‖) (Icc (0 : ℝ) 1) := hzc.norm
  have hwabs : ContinuousOn (fun t => ‖w t‖) (Icc (0 : ℝ) 1) := hwc.norm
  obtain ⟨tz, htz, hmaxz⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hzabs
  obtain ⟨tw, htw, hmaxw⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hwabs
  let r : ℝ := max ‖z tz‖ ‖w tw‖
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr : r < S.stateRadius := by
    dsimp [r]
    exact max_lt (hzroom tz htz) (hwroom tw htw)
  have hzbound : ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ Metric.closedBall (0 : ℂ) r := by
    intro t ht
    rw [mem_closedBall_zero_iff]
    exact (hmaxz ht).trans (le_max_left _ _)
  have hwbound : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ Metric.closedBall (0 : ℂ) r := by
    intro t ht
    rw [mem_closedBall_zero_iff]
    exact (hmaxw ht).trans (le_max_right _ _)
  let Klip : NNReal :=
    ⟨‖(W : ℂ)‖ + ‖(L : ℂ)‖ *
      (S.field.bound / ((S.stateRadius - r) / 4)), by
        have hδ : 0 < (S.stateRadius - r) / 4 := div_pos (sub_pos.mpr hr) (by norm_num)
        exact add_nonneg (norm_nonneg (W : ℂ))
          (mul_nonneg (norm_nonneg (L : ℂ))
            (div_nonneg S.field.bound_positive.le hδ.le))⟩
  have hLip : ∀ t ∈ Ico (0 : ℝ) 1,
      LipschitzOnWith Klip (fun u => mixedFastField S (L : ℂ) (W : ℂ) t u
        (mixedKernelPoint C x)) (Metric.closedBall 0 r) := by
    intro t ht
    have hEt := norm_complexify_mixedProfiles_le S.left hL' hrateL' ht.1 e
    have hHt := norm_complexify_mixedProfiles_le S.right hL' hrateR'
      (sub_nonneg.mpr ht.2.le) d
    have hE : ‖complexify (mixedProfiles S.left L W t e)‖ < S.profileRadius :=
      lt_of_le_of_lt hEt (lt_trans he' C.amplitude_small)
    have hH : ‖complexify (mixedProfiles S.right L W (1 - t) d)‖ < S.profileRadius :=
      lt_of_le_of_lt hHt (lt_trans hd' C.amplitude_small)
    have hη' : ‖complexify η - complexify S.parameterCenter‖ < S.parameterRadius := by
      have heq : complexify η - complexify S.parameterCenter = complexify (η - S.parameterCenter) := by
        funext j
        simp [complexify]
      rw [heq, norm_complexify_mixed_real]
      exact lt_trans hηBound C.parameterSlack_small
    have hEeq := complexify_mixedProfiles_eq S.left (L := L) (W := W) (t := t)
      (fun j => ((S.damped_rates h).1 j).1) e
    have hHeq := complexify_mixedProfiles_eq S.right (L := L) (W := W) (t := 1 - t)
      (fun j => ((S.damped_rates h).2 j).1) d
    have hHeq' : complexify (mixedProfiles S.right L W (1 - t) d) =
        mixedComplexProfiles S.right (L : ℂ) (W : ℂ) (1 - (t : ℂ)) (complexify d) := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_one] using hHeq
    rw [hP]
    unfold mixedFastField
    rw [← hEeq, ← hHeq']
    convert mixedFastField_state_lipschitz h (L : ℂ) (W : ℂ)
      (complexify (mixedProfiles S.left L W t e))
      (complexify (mixedProfiles S.right L W (1 - t) d))
      (complexify η) hE hH hη' hr0 hr using 1 <;> simp
  have hzIci : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt z
        (mixedFastField S (L : ℂ) (W : ℂ) t (z t) (mixedKernelPoint C x)) (Ici t) t := by
    intro t ht
    have hzderiv := ((hz t (Ico_subset_Icc_self ht)).2).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
    simpa only [hlayL, hlayW] using hzderiv
  have hwIci : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt w
        (mixedFastField S (L : ℂ) (W : ℂ) t (w t) (mixedKernelPoint C x)) (Ici t) t := by
    intro t ht
    exact (hwd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  have hEq : EqOn w z (Icc (0 : ℝ) 1) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun t u =>
      mixedFastField S (L : ℂ) (W : ℂ) t u (mixedKernelPoint C x))
      (s := fun _ => Metric.closedBall 0 r) hLip hwc hwIci
      (fun t ht => hwbound t (Ico_subset_Icc_self ht)) hzc hzIci
      (fun t ht => hzbound t (Ico_subset_Icc_self ht))
      (by rw [hw0, hz0])
  have h1 : w 1 = z 1 := hEq ⟨zero_le_one, le_rfl⟩
  rw [K.transfer_identity x hx]
  exact h1

end Hilbert16.MixedLayers
