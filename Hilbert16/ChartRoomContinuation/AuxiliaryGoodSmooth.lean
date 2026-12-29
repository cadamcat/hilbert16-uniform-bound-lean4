import Mathlib.Analysis.Calculus.ImplicitContDiff
import Hilbert16.OneRateLayers.PathSupply.GoodUnique
import Hilbert16.FlagContours.Trig
/-! # Smoothness of the auxiliary good contour -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Filter Set Hilbert16.Blueprint Hilbert16.FlagContours
open scoped Topology

private theorem contDiffAt_of_continuous_level
    {q : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {u d : ℝ}
    (smooth : ContDiffAt ℝ (⊤ : ℕ∞) q (u, g u))
    (vertical : HasDerivAt (fun v => q (u, v)) d (g u)) (nonzero : d ≠ 0)
    (trace : ContinuousAt g u)
    (level : ∀ᶠ v in 𝓝 u, q (v, g v) = q (u, g u)) :
    ContDiffAt ℝ (⊤ : ℕ∞) g u := by
  let verticalMap := fderiv ℝ q (u, g u) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have curve : HasDerivAt (fun v : ℝ => (u, v)) ((0, 1) : ℝ × ℝ) (g u) := by
    simpa using (hasDerivAt_const (g u) u).prodMk (hasDerivAt_id (g u))
  have evaluates : verticalMap 1 = d :=
    (((smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (g u) curve).unique vertical)
  have formula : verticalMap = (ContinuousLinearMap.id ℝ ℝ).smulRight (verticalMap 1) := by
    ext
    simp [ContinuousLinearMap.smulRight_apply]
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d nonzero)
  have e_eq : (e : ℝ →L[ℝ] ℝ) = (ContinuousLinearMap.id ℝ ℝ).smulRight d := by
    ext
    simp [e]
  have invertible : verticalMap.IsInvertible := ⟨e, by rw [formula, evaluates, e_eq]⟩
  have nearPair := smooth.eventually_apply_eq_iff_implicitFunction (by simp) invertible
  have nearTrace := (continuousAt_id.prodMk trace).tendsto.eventually nearPair
  refine (smooth.contDiffAt_implicitFunction (by simp) invertible).congr_of_eventuallyEq ?_
  filter_upwards [nearTrace, level] with v iff hv
  exact (iff.1 hv).symm

private theorem phase_contDiffAt
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (D : BandDetermination P) (sign : Bool) (j : Fin m) {u v : ℝ}
    (mem : atHeight sign u v ∈ D.domain) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => th D sign j p.1 p.2) (u, v) := by
  have logSmooth : ContDiffAt ℝ (⊤ : ℕ∞) (D.logarithm j) (atHeight sign u v) :=
    (D.logarithm_smooth j).contDiffAt (D.domain_open.mem_nhds mem)
  have heightSmooth : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => atHeight sign p.1 p.2) (u, v) := by
    have fst : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (p.1 : ℂ)) (u, v) :=
      contDiffAt_fst.continuousLinearMap_comp Complex.ofRealCLM
    have snd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (p.2 : ℂ)) (u, v) :=
      contDiffAt_snd.continuousLinearMap_comp Complex.ofRealCLM
    unfold atHeight
    exact fst.add (contDiffAt_const.mul (contDiffAt_const.mul snd))
  have imSmooth := (logSmooth.comp (u, v) heightSmooth).continuousLinearMap_comp Complex.imCLM
  exact contDiffAt_const.mul imSmooth

/-- A continuous contour of the cosine level `c / Λ`, with level strictly
between zero and one and within the broad band, is smooth. The vertical
derivative of its phase is positive, so the implicit derivative of the cosine
equation is invertible. Source: `02-flags.tex:581–597,636–655`. -/
theorem cosineLevel_contDiffOn
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    (H : PathEstimates P D N width start) (sign : Bool) (j : Fin m)
    {S c : ℝ} {g : ℝ → ℝ} (start_le : start ≤ S)
    (continuous : ContinuousOn g (Ioi S))
    (root : ∀ u, S < u → |g u| < width / P.rate j u ∧
      H.error.value u < 1 ∧ 0 < c / P.rate j u ∧ c / P.rate j u < 1 ∧
      Real.cos (th (D sign j) sign j u (g u)) = c / P.rate j u) :
    ContDiffOn ℝ (⊤ : ℕ∞) g (Ioi S) := by
  rw [isOpen_Ioi.contDiffOn_iff]
  intro u hu
  obtain ⟨height, error, levelPos, levelLt, cos_eq⟩ := root u hu
  have late : start < u := start_le.trans_lt hu
  have rate := rate_pos H j late
  have rateSmooth : ContDiff ℝ (⊤ : ℕ∞) (P.rate j) := by
    change ContDiff ℝ (⊤ : ℕ∞) (deriv (P.referenceLog j))
    simpa [Function.iterate_one] using
      ContDiff.iterate_deriv 1 (P.referenceLog_smooth j)
  let equation : ℝ × ℝ → ℝ := fun p =>
    Real.cos (th (D sign j) sign j p.1 p.2) - c / P.rate j p.1
  have smooth : ContDiffAt ℝ (⊤ : ℕ∞) equation (u, g u) := by
    have fd := phase_contDiffAt (D sign j) sign j (mem_det H sign j late height)
    exact (Real.contDiff_cos.contDiffAt.comp (u, g u) fd).sub
      (contDiffAt_const.div (rateSmooth.contDiffAt.comp (u, g u) contDiffAt_fst) rate.ne')
  obtain ⟨d, vertical, estimate⟩ := th_speed H sign (le_refl j) late height
  have dpos : 0 < d := by
    have small := mul_lt_mul_of_pos_right error rate
    linarith [(abs_le.mp estimate).1]
  have sin_ne : Real.sin (th (D sign j) sign j u (g u)) ≠ 0 := by
    intro zero
    have identity := Real.sin_sq_add_cos_sq (th (D sign j) sign j u (g u))
    rw [zero, cos_eq] at identity
    nlinarith [mul_lt_mul_of_pos_left levelLt levelPos]
  have equationVertical : HasDerivAt (fun v => equation (u, v))
      (-(Real.sin (th (D sign j) sign j u (g u))) * d) (g u) :=
    ((Real.hasDerivAt_cos _).comp (g u) vertical).sub_const (c / P.rate j u)
  have level : ∀ᶠ v in 𝓝 u, equation (v, g v) = equation (u, g u) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    simp only [equation, (root v hv).2.2.2.2, cos_eq, sub_self]
  exact contDiffAt_of_continuous_level smooth equationVertical (mul_ne_zero (neg_ne_zero.mpr sin_ne)
    dpos.ne') (continuous.continuousAt (isOpen_Ioi.mem_nhds hu)) level

end Hilbert16.OneRateLayers.PathSupply
