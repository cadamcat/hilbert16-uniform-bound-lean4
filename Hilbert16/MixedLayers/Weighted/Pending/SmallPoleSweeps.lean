import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.SmallSlotExponent
import Hilbert16.MixedLayers.Weighted.Pending.SmallSlotFactor
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The derivative of `c · exp ∘ f` at a point of differentiability of `f`. -/
private theorem sweep_exp_hasDerivAt (c : ℝ) (f : ℝ → ℝ) {u : ℝ} (hf : DifferentiableAt ℝ f u) :
    HasDerivAt (fun v => c * Real.exp (f v)) (c * (Real.exp (f u) * deriv f u)) u :=
  (hf.hasDerivAt.exp).const_mul c

/-- First derivative of `c · exp ∘ f`. -/
private theorem sweep_exp_deriv (c : ℝ) (f : ℝ → ℝ) (hf : Differentiable ℝ f) (u : ℝ) :
    deriv (fun v => c * Real.exp (f v)) u = c * Real.exp (f u) * deriv f u := by
  rw [(sweep_exp_hasDerivAt c f (hf u)).deriv]
  ring

/-- Second derivative of `c · exp ∘ f`. -/
private theorem sweep_exp_deriv_deriv (c : ℝ) (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (u : ℝ) :
    deriv (deriv (fun v => c * Real.exp (f v))) u =
      c * Real.exp (f u) * (deriv (deriv f) u + deriv f u ^ 2) := by
  have hfun : deriv (fun v => c * Real.exp (f v)) = fun v => c * Real.exp (f v) * deriv f v :=
    funext fun v => sweep_exp_deriv c f hf v
  have h : HasDerivAt (fun v => c * Real.exp (f v) * deriv f v)
      (c * (Real.exp (f u) * deriv f u) * deriv f u + c * Real.exp (f u) * deriv (deriv f) u) u :=
    (sweep_exp_hasDerivAt c f (hf u)).mul (hf' u).hasDerivAt
  rw [hfun, h.deriv]
  ring

/-- Curvature of `c · exp ∘ f`: if `|f''| ≤ B · f'²` at a point where `f' ≠ 0`, then
`|x''/x'²| ≤ (B + 1)/x` for `x = c · exp ∘ f`. -/
private theorem sweep_curvature_exp (c : ℝ) (hc : 0 < c) (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (B : ℝ) (u : ℝ)
    (hB : |deriv (deriv f) u| ≤ B * deriv f u ^ 2) (hd : deriv f u ≠ 0) :
    |deriv (deriv (fun v => c * Real.exp (f v))) u / deriv (fun v => c * Real.exp (f v)) u ^ 2| ≤
      (B + 1) / (c * Real.exp (f u)) := by
  rw [sweep_exp_deriv_deriv c f hf hf' u, sweep_exp_deriv c f hf u]
  have hE : 0 < c * Real.exp (f u) := mul_pos hc (Real.exp_pos _)
  have ha : 0 < deriv f u ^ 2 := by positivity
  have hrew : c * Real.exp (f u) * (deriv (deriv f) u + deriv f u ^ 2) /
      (c * Real.exp (f u) * deriv f u) ^ 2 =
      (deriv (deriv f) u + deriv f u ^ 2) / (c * Real.exp (f u) * deriv f u ^ 2) := by
    field_simp
  rw [hrew, abs_div, abs_of_pos (mul_pos hE ha), div_le_div_iff₀ (mul_pos hE ha) hE]
  have hsum : |deriv (deriv f) u + deriv f u ^ 2| ≤ (B + 1) * deriv f u ^ 2 := by
    calc |deriv (deriv f) u + deriv f u ^ 2|
        ≤ |deriv (deriv f) u| + |deriv f u ^ 2| := abs_add_le _ _
      _ ≤ B * deriv f u ^ 2 + deriv f u ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg (deriv f u))]; linarith
      _ = (B + 1) * deriv f u ^ 2 := by ring
  calc |deriv (deriv f) u + deriv f u ^ 2| * (c * Real.exp (f u))
      ≤ (B + 1) * deriv f u ^ 2 * (c * Real.exp (f u)) :=
        mul_le_mul_of_nonneg_right hsum hE.le
    _ = (B + 1) * (c * Real.exp (f u) * deriv f u ^ 2) := by ring

/-- Along the real ray after the common start, a controlled test has its ordinary value in the box and the
chart backgrounds equal to the real reference backgrounds. Source: `08-mixed.tex:611–631,1285–1297`. -/
private theorem chartControlledTest_realColumn {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus} {T : PacketTest F n b W}
    (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) :
    (u : ℂ) ∈ T.ordinary.domain ∧ T.ordinary.value u ∈ box ∧
      ∀ l, E.background (T.ordinary.value u) l = (T.path.referenceBackground u l : ℂ) := by
  let j₀ : Fin m := ⟨0, hm⟩
  have hstart : (T.geometry.room true j₀).start < u := by
    rw [T.geometry.common_start]
    exact hu
  have hz : (u : ℂ) ∈ (T.geometry.room true j₀).domain :=
    T.geometry.root_ray j₀ rfl true u hstart
  have hfull := T.room_ordinary_range hz
  have hbox := hT.1 true j₀ (u : ℂ) hz
  have hdrift := hT.2.2.2.2.2.1 true j₀ (u : ℂ) hz (by simp)
  refine ⟨hfull.1, hbox, fun l => ?_⟩
  have h := hdrift l
  rw [Complex.ofReal_im, abs_zero, mul_zero, Complex.ofReal_re] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- Curvature of a positive exponential sweep: if `f` is twice differentiable and `|f''(u)| ≤ (Cs - 1) f'(u)²`
with `f'(u) ≠ 0`, then the sweep `c · exp (f v)` satisfies `|x''(u) / x'(u)²| ≤ Cs / x(u)` at `u`. -/
private theorem sweep_curvature_of_exp (c : ℝ) (hc : 0 < c) (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (u Cs : ℝ) (hne : deriv f u ≠ 0)
    (hbound : |deriv (deriv f) u| ≤ (Cs - 1) * deriv f u ^ 2) :
    |deriv (deriv (fun v => c * Real.exp (f v))) u / deriv (fun v => c * Real.exp (f v)) u ^ 2| ≤
      Cs / (c * Real.exp (f u)) := by
  have h1 : deriv (fun v => c * Real.exp (f v)) = fun v => c * (Real.exp (f v) * deriv f v) :=
    funext fun v => ((hf v).hasDerivAt.exp.const_mul c).deriv
  have hx1 : deriv (fun v => c * Real.exp (f v)) u = c * (Real.exp (f u) * deriv f u) := by
    rw [h1]
  have h2 : deriv (fun v => c * (Real.exp (f v) * deriv f v)) u =
      c * (Real.exp (f u) * deriv f u * deriv f u + Real.exp (f u) * deriv (deriv f) u) :=
    (((hf u).hasDerivAt.exp.mul (hf' u).hasDerivAt).const_mul c).deriv
  have hE : 0 < Real.exp (f u) := Real.exp_pos _
  have hc0 : c ≠ 0 := hc.ne'
  have hE0 : Real.exp (f u) ≠ 0 := hE.ne'
  have hd2 : 0 < deriv f u ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm
  have hk : |deriv f u ^ 2 + deriv (deriv f) u| ≤ Cs * deriv f u ^ 2 := by
    calc |deriv f u ^ 2 + deriv (deriv f) u|
        ≤ |deriv f u ^ 2| + |deriv (deriv f) u| := abs_add_le _ _
      _ = deriv f u ^ 2 + |deriv (deriv f) u| := by rw [abs_of_nonneg (sq_nonneg _)]
      _ ≤ deriv f u ^ 2 + (Cs - 1) * deriv f u ^ 2 := by linarith
      _ = Cs * deriv f u ^ 2 := by ring
  have hden1 : (c * (Real.exp (f u) * deriv f u)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero hc0 (mul_ne_zero hE0 hne))
  have hden2 : c * Real.exp (f u) * deriv f u ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc0 hE0) hd2.ne'
  have hq : c * (Real.exp (f u) * deriv f u * deriv f u + Real.exp (f u) * deriv (deriv f) u) /
      (c * (Real.exp (f u) * deriv f u)) ^ 2 =
        (deriv f u ^ 2 + deriv (deriv f) u) / (c * Real.exp (f u) * deriv f u ^ 2) := by
    rw [div_eq_div_iff hden1 hden2]
    ring
  rw [hx1, h1, h2, hq, abs_div, abs_of_pos (mul_pos (mul_pos hc hE) hd2),
    div_le_div_iff₀ (mul_pos (mul_pos hc hE) hd2) (mul_pos hc hE)]
  calc |deriv f u ^ 2 + deriv (deriv f) u| * (c * Real.exp (f u))
      ≤ Cs * deriv f u ^ 2 * (c * Real.exp (f u)) :=
        mul_le_mul_of_nonneg_right hk (mul_pos hc hE).le
    _ = Cs * (c * Real.exp (f u) * deriv f u ^ 2) := by ring

/-- Cauchy's estimate for the second derivative of a complex function on a disc: if `f` is holomorphic on the
closed disc of radius `R` about `c` and bounded by `C` on its boundary circle, then `|f''(c)| ≤ 2 C / R²`. -/
private theorem cauchy_second_deriv_le {f : ℂ → ℂ} {c : ℂ} {R C : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c R)) (hC : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ C) :
    ‖deriv (deriv f) c‖ ≤ 2 * C / R ^ 2 := by
  have hd : DiffContOnCl ℂ f (Metric.ball c R) := hf.diffContOnCl_ball subset_rfl
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR hd hC
  have h2 : iteratedDeriv 2 f c = deriv (deriv f) c := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2] at h
  simpa [Nat.factorial] using h

open scoped Topology

/-- Second-order Taylor polynomial of `f` at `p`. -/
private def poleSweepTaylor (f : ℝ → ℝ) (p u : ℝ) : ℝ :=
  f p + deriv f p * (u - p) + deriv (deriv f) p * (u - p) ^ 2 / 2

/-- First-order Taylor polynomial of `deriv f` at `p`. -/
private def poleSweepDerivTaylor (f : ℝ → ℝ) (p u : ℝ) : ℝ :=
  deriv f p + deriv (deriv f) p * (u - p)

private theorem hasDerivAt_poleSweepTaylor (f : ℝ → ℝ) (p t : ℝ) :
    HasDerivAt (poleSweepTaylor f p) (poleSweepDerivTaylor f p t) t := by
  unfold poleSweepTaylor poleSweepDerivTaylor
  have hsub : HasDerivAt (fun u : ℝ => u - p) (1 : ℝ) t := (hasDerivAt_id t).sub_const p
  have hlin : HasDerivAt (fun u => deriv f p * (u - p)) (deriv f p) t := by
    simpa [mul_one] using hsub.const_mul (deriv f p)
  have hsq : HasDerivAt (fun u => (u - p) ^ 2) (2 * (t - p)) t := by
    have h := hsub.pow 2
    simp only [show (2 : ℕ) - 1 = 1 from by decide, pow_one, mul_one, Nat.cast_ofNat] at h
    exact h
  have hquad : HasDerivAt (fun u => deriv (deriv f) p * (u - p) ^ 2 / 2)
      (deriv (deriv f) p * (t - p)) t := by
    have h := (hsq.const_mul (deriv (deriv f) p)).div_const 2
    have hcoef : (deriv (deriv f) p * (2 * (t - p))) / 2 = deriv (deriv f) p * (t - p) := by
      ring
    rwa [hcoef] at h
  exact (hlin.const_add (f p)).add hquad

private theorem hasDerivAt_poleSweepTaylor_base (f : ℝ → ℝ) (p : ℝ) :
    HasDerivAt (poleSweepTaylor f p) (deriv f p) p := by
  simpa [poleSweepDerivTaylor, sub_self, mul_zero, add_zero] using hasDerivAt_poleSweepTaylor f p p

private theorem hasDerivAt_poleSweepDerivTaylor (f : ℝ → ℝ) (p t : ℝ) :
    HasDerivAt (poleSweepDerivTaylor f p) (deriv (deriv f) p) t := by
  unfold poleSweepDerivTaylor
  have hsub : HasDerivAt (fun u : ℝ => u - p) (1 : ℝ) t := (hasDerivAt_id t).sub_const p
  simpa [mul_one] using (hsub.const_mul (deriv (deriv f) p)).const_add (deriv f p)

/-- Extend `f` off `[a, b]` by its second-order Taylor polynomials. -/
private def poleSweepExtend (f : ℝ → ℝ) (a b u : ℝ) : ℝ :=
  if u < a then poleSweepTaylor f a u else if u ≤ b then f u else poleSweepTaylor f b u

/-- Derivative of the Taylor extension: the first-order extension of `deriv f`. -/
private def poleSweepExtendDeriv (f : ℝ → ℝ) (a b u : ℝ) : ℝ :=
  if u < a then poleSweepDerivTaylor f a u else if u ≤ b then deriv f u
  else poleSweepDerivTaylor f b u

/-- Second derivative of the Taylor extension. On `[a, b]` it is `deriv (deriv f)`. -/
private def poleSweepExtendSecond (f : ℝ → ℝ) (a b u : ℝ) : ℝ :=
  if u < a then deriv (deriv f) a else if b < u then deriv (deriv f) b else deriv (deriv f) u

private theorem hasDerivAt_of_contDiffOn_open {Ω : Set ℝ} {f : ℝ → ℝ} {u : ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) (hu : u ∈ Ω) : HasDerivAt f (deriv f u) u := by
  have hd : DifferentiableOn ℝ f Ω := hf.differentiableOn (by decide)
  exact ((hd u hu).differentiableAt (hΩ.mem_nhds hu)).hasDerivAt

private theorem hasDerivAt_deriv_of_contDiffOn_open {Ω : Set ℝ} {f : ℝ → ℝ} {u : ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) (hu : u ∈ Ω) :
    HasDerivAt (deriv f) (deriv (deriv f) u) u := by
  have h1 : ContDiffOn ℝ 1 (deriv f) Ω := hf.deriv_of_isOpen hΩ (by decide)
  have hd : DifferentiableOn ℝ (deriv f) Ω := h1.differentiableOn (by decide)
  exact ((hd u hu).differentiableAt (hΩ.mem_nhds hu)).hasDerivAt

/-- Glue two functions that meet with the same derivative. -/
private theorem hasDerivAt_join {f g h : ℝ → ℝ} {x d : ℝ}
    (hg : HasDerivAt g d x) (hh : HasDerivAt h d x)
    (hleft : ∀ y, y ≤ x → f y = g y) (hright : ∀ y, x ≤ y → f y = h y) :
    HasDerivAt f d x := by
  have hL : HasDerivWithinAt f d (Iic x) x :=
    hg.hasDerivWithinAt.congr (fun y hy => hleft y hy) (hleft x le_rfl)
  have hR : HasDerivWithinAt f d (Ici x) x :=
    hh.hasDerivWithinAt.congr (fun y hy => hright y hy) (hright x le_rfl)
  have hset : Iic x ∪ Ici x = univ := by
    ext y
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]
    exact le_total y x
  exact (hL.union hR).hasDerivAt (by simpa [hset] using univ_mem)

private theorem extend_eq_on_Icc {f : ℝ → ℝ} {a b u : ℝ} (hu : u ∈ Icc a b) :
    poleSweepExtend f a b u = f u := by
  have hua : ¬ u < a := not_lt.mpr hu.1
  simp [poleSweepExtend, hua, hu.2]

private theorem extendDeriv_eq_on_Icc {f : ℝ → ℝ} {a b u : ℝ} (hu : u ∈ Icc a b) :
    poleSweepExtendDeriv f a b u = deriv f u := by
  have hua : ¬ u < a := not_lt.mpr hu.1
  simp [poleSweepExtendDeriv, hua, hu.2]

private theorem extendSecond_eq_on_Icc {f : ℝ → ℝ} {a b u : ℝ} (hu : u ∈ Icc a b) :
    poleSweepExtendSecond f a b u = deriv (deriv f) u := by
  have hua : ¬ u < a := not_lt.mpr hu.1
  have hub : ¬ b < u := not_lt.mpr hu.2
  simp [poleSweepExtendSecond, hua, hub]

private theorem hasDerivAt_poleSweepExtend {Ω : Set ℝ} {a b : ℝ} (hΩ : IsOpen Ω) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f Ω) (hseg : Icc a b ⊆ Ω) (u : ℝ) :
    HasDerivAt (poleSweepExtend f a b) (poleSweepExtendDeriv f a b u) u := by
  have ha : a ∈ Ω := hseg ⟨le_rfl, hab⟩
  have hb : b ∈ Ω := hseg ⟨hab, le_rfl⟩
  have hfa : HasDerivAt f (deriv f a) a := hasDerivAt_of_contDiffOn_open hΩ hf ha
  have hfb : HasDerivAt f (deriv f b) b := hasDerivAt_of_contDiffOn_open hΩ hf hb
  by_cases hua : u < a
  · have heq : poleSweepExtend f a b =ᶠ[nhds u] poleSweepTaylor f a := by
      filter_upwards [Iio_mem_nhds hua] with v hv
      simp [poleSweepExtend, if_pos (mem_Iio.mp hv)]
    simpa [poleSweepExtendDeriv, if_pos hua] using
      (hasDerivAt_poleSweepTaylor f a u).congr_of_eventuallyEq heq
  by_cases hub : b < u
  · have heq : poleSweepExtend f a b =ᶠ[nhds u] poleSweepTaylor f b := by
      filter_upwards [Ioi_mem_nhds hub] with v hv
      have hv' : b < v := mem_Ioi.mp hv
      have hva : ¬ v < a := not_lt.mpr (le_of_lt (lt_of_le_of_lt hab hv'))
      have hvb : ¬ v ≤ b := not_le.mpr hv'
      simp [poleSweepExtend, if_neg hva, if_neg hvb]
    have hua' : ¬ u < a := not_lt.mpr (hab.trans (le_of_lt hub))
    have hub' : ¬ u ≤ b := not_le.mpr hub
    simpa [poleSweepExtendDeriv, if_neg hua', if_neg hub'] using
      (hasDerivAt_poleSweepTaylor f b u).congr_of_eventuallyEq heq
  have hau : a ≤ u := not_lt.mp hua
  have hub' : u ≤ b := not_lt.mp hub
  by_cases hmid : a < u ∧ u < b
  · have heq : poleSweepExtend f a b =ᶠ[nhds u] f := by
      filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with v hv
      have hv1 : a < v := (mem_Ioo.mp hv).1
      have hv2 : v < b := (mem_Ioo.mp hv).2
      have hva : ¬ v < a := not_lt.mpr (le_of_lt hv1)
      simp [poleSweepExtend, if_neg hva, if_pos (le_of_lt hv2)]
    have hu' : ¬ u < a := not_lt.mpr hau
    simpa [poleSweepExtendDeriv, if_neg hu', if_pos hub'] using
      (hasDerivAt_of_contDiffOn_open hΩ hf
        (hseg ⟨le_of_lt hmid.1, le_of_lt hmid.2⟩)).congr_of_eventuallyEq heq
  · by_cases hua_eq : u = a
    · have hua_eq' := hua_eq.symm
      subst hua_eq'
      by_cases hab' : a < b
      · let R : ℝ → ℝ := fun y => if y ≤ b then f y else poleSweepTaylor f b y
        have hR : HasDerivAt R (deriv f a) a := by
          have heq : R =ᶠ[nhds a] f := by
            filter_upwards [Iio_mem_nhds hab'] with y hy
            simp [R, if_pos (le_of_lt (mem_Iio.mp hy))]
          exact hfa.congr_of_eventuallyEq heq
        have hjoin : HasDerivAt (poleSweepExtend f a b) (deriv f a) a := by
          refine hasDerivAt_join (hasDerivAt_poleSweepTaylor_base f a) hR ?_ ?_
          · intro y hy
            by_cases hya : y < a
            · rw [poleSweepExtend, if_pos hya]
            · have hyeq : y = a := le_antisymm hy (le_of_not_gt hya)
              rw [hyeq, poleSweepExtend, if_neg (lt_irrefl a), if_pos (le_of_lt hab')]
              simp [poleSweepTaylor]
          · intro y hy
            rw [poleSweepExtend, if_neg (not_lt.mpr hy)]
        have hd : poleSweepExtendDeriv f a b a = deriv f a := by
          simp [poleSweepExtendDeriv, lt_irrefl, le_of_lt hab']
        simpa [hd] using hjoin
      · have habeq : b = a := le_antisymm (le_of_not_gt hab') hab
        have habeq' := habeq.symm
        subst habeq'
        have hjoin : HasDerivAt (poleSweepExtend f a a) (deriv f a) a := by
          refine hasDerivAt_join (hasDerivAt_poleSweepTaylor_base f a)
            (hasDerivAt_poleSweepTaylor_base f a) ?_ ?_
          · intro y hy
            by_cases hya : y < a
            · rw [poleSweepExtend, if_pos hya]
            · have hyeq : y = a := le_antisymm hy (le_of_not_gt hya)
              rw [hyeq, poleSweepExtend, if_neg (lt_irrefl a), if_pos le_rfl]
              simp [poleSweepTaylor]
          · intro y hy
            by_cases hya : y < a
            · exact False.elim (not_lt.mpr hy hya)
            · by_cases hle : y ≤ a
              · have hyeq : y = a := le_antisymm hle hy
                rw [hyeq, poleSweepExtend, if_neg (lt_irrefl a), if_pos le_rfl]
                simp [poleSweepTaylor]
              · rw [poleSweepExtend, if_neg hya, if_neg hle]
        have hd : poleSweepExtendDeriv f a a a = deriv f a := by
          simp [poleSweepExtendDeriv, lt_irrefl]
        simpa [hd] using hjoin
    · have hu_eq : u = b := by
        rcases lt_or_eq_of_le hau with hlt | heq
        · rcases lt_or_eq_of_le hub' with hlt' | heq'
          · exact False.elim (hmid ⟨hlt, hlt'⟩)
          · exact heq'
        · exact False.elim (hua_eq heq.symm)
      have hau_lt : a < u := by
        rcases lt_or_eq_of_le hau with hlt | heq
        · exact hlt
        · exact False.elim (hua_eq heq.symm)
      have hu_eq' := hu_eq.symm
      subst hu_eq'
      let L : ℝ → ℝ := fun y => if y < a then poleSweepTaylor f a y else f y
      have hL : HasDerivAt L (deriv f b) b := by
        have heq : L =ᶠ[nhds b] f := by
          filter_upwards [Ioi_mem_nhds hau_lt] with y hy
          simp [L, if_neg (not_lt.mpr (le_of_lt (mem_Ioi.mp hy)))]
        exact hfb.congr_of_eventuallyEq heq
      have hjoin : HasDerivAt (poleSweepExtend f a b) (deriv f b) b := by
        refine hasDerivAt_join hL (hasDerivAt_poleSweepTaylor_base f b) ?_ ?_
        · intro y hy
          by_cases hya : y < a
          · rw [poleSweepExtend, if_pos hya]
            unfold L
            rw [if_pos hya]
          · rw [poleSweepExtend, if_neg hya, if_pos hy]
            unfold L
            rw [if_neg hya]
        · intro y hy
          by_cases hyb : y ≤ b
          · have hyeq : y = b := le_antisymm hyb hy
            rw [hyeq, extend_eq_on_Icc ⟨le_of_lt hau_lt, le_rfl⟩]
            simp [poleSweepTaylor]
          · have hya : ¬ y < a :=
              not_lt.mpr ((le_of_lt hau_lt).trans (le_of_lt (lt_of_not_ge hyb)))
            rw [poleSweepExtend, if_neg hya, if_neg hyb]
      have hd : poleSweepExtendDeriv f a b b = deriv f b := by
        simp [poleSweepExtendDeriv, not_lt.mpr (le_of_lt hau_lt)]
      simpa [hd] using hjoin

private theorem hasDerivAt_poleSweepExtendDeriv {Ω : Set ℝ} {a b : ℝ} (hΩ : IsOpen Ω) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f Ω) (hseg : Icc a b ⊆ Ω) (u : ℝ) :
    HasDerivAt (poleSweepExtendDeriv f a b) (poleSweepExtendSecond f a b u) u := by
  have ha : a ∈ Ω := hseg ⟨le_rfl, hab⟩
  have hb : b ∈ Ω := hseg ⟨hab, le_rfl⟩
  have hfa : HasDerivAt (deriv f) (deriv (deriv f) a) a :=
    hasDerivAt_deriv_of_contDiffOn_open hΩ hf ha
  have hfb : HasDerivAt (deriv f) (deriv (deriv f) b) b :=
    hasDerivAt_deriv_of_contDiffOn_open hΩ hf hb
  by_cases hua : u < a
  · have heq : poleSweepExtendDeriv f a b =ᶠ[nhds u] poleSweepDerivTaylor f a := by
      filter_upwards [Iio_mem_nhds hua] with v hv
      simp [poleSweepExtendDeriv, if_pos (mem_Iio.mp hv)]
    simpa [poleSweepExtendSecond, if_pos hua] using
      (hasDerivAt_poleSweepDerivTaylor f a u).congr_of_eventuallyEq heq
  by_cases hub : b < u
  · have heq : poleSweepExtendDeriv f a b =ᶠ[nhds u] poleSweepDerivTaylor f b := by
      filter_upwards [Ioi_mem_nhds hub] with v hv
      have hv' : b < v := mem_Ioi.mp hv
      have hva : ¬ v < a := not_lt.mpr (le_of_lt (lt_of_le_of_lt hab hv'))
      have hvb : ¬ v ≤ b := not_le.mpr hv'
      simp [poleSweepExtendDeriv, if_neg hva, if_neg hvb]
    have hua' : ¬ u < a := not_lt.mpr (hab.trans (le_of_lt hub))
    simpa [poleSweepExtendSecond, if_neg hua', if_pos hub] using
      (hasDerivAt_poleSweepDerivTaylor f b u).congr_of_eventuallyEq heq
  have hau : a ≤ u := not_lt.mp hua
  have hub' : u ≤ b := not_lt.mp hub
  by_cases hmid : a < u ∧ u < b
  · have heq : poleSweepExtendDeriv f a b =ᶠ[nhds u] deriv f := by
      filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with v hv
      have hv1 : a < v := (mem_Ioo.mp hv).1
      have hv2 : v < b := (mem_Ioo.mp hv).2
      have hva : ¬ v < a := not_lt.mpr (le_of_lt hv1)
      simp [poleSweepExtendDeriv, if_neg hva, if_pos (le_of_lt hv2)]
    have hu' : ¬ u < a := not_lt.mpr hau
    have hub'' : ¬ b < u := not_lt.mpr hub'
    simpa [poleSweepExtendSecond, if_neg hu', if_neg hub''] using
      (hasDerivAt_deriv_of_contDiffOn_open hΩ hf
        (hseg ⟨le_of_lt hmid.1, le_of_lt hmid.2⟩)).congr_of_eventuallyEq heq
  · by_cases hua_eq : u = a
    · have hua_eq' := hua_eq.symm
      subst hua_eq'
      by_cases hab' : a < b
      · let R : ℝ → ℝ := fun y => if y ≤ b then deriv f y else poleSweepDerivTaylor f b y
        have hR : HasDerivAt R (deriv (deriv f) a) a := by
          have heq : R =ᶠ[nhds a] deriv f := by
            filter_upwards [Iio_mem_nhds hab'] with y hy
            simp [R, if_pos (le_of_lt (mem_Iio.mp hy))]
          exact hfa.congr_of_eventuallyEq heq
        have hjoin : HasDerivAt (poleSweepExtendDeriv f a b) (deriv (deriv f) a) a := by
          refine hasDerivAt_join (hasDerivAt_poleSweepDerivTaylor f a a) hR ?_ ?_
          · intro y hy
            by_cases hya : y < a
            · rw [poleSweepExtendDeriv, if_pos hya]
            · have hyeq : y = a := le_antisymm hy (le_of_not_gt hya)
              rw [hyeq, poleSweepExtendDeriv, if_neg (lt_irrefl a), if_pos (le_of_lt hab')]
              simp [poleSweepDerivTaylor, sub_self, mul_zero, add_zero]
          · intro y hy
            rw [poleSweepExtendDeriv, if_neg (not_lt.mpr hy)]
        simpa [poleSweepExtendSecond, lt_irrefl, if_neg, not_lt_of_gt hab'] using hjoin
      · have habeq : b = a := le_antisymm (le_of_not_gt hab') hab
        have habeq' := habeq.symm
        subst habeq'
        have hjoin : HasDerivAt (poleSweepExtendDeriv f a a) (deriv (deriv f) a) a := by
          refine hasDerivAt_join (hasDerivAt_poleSweepDerivTaylor f a a)
            (hasDerivAt_poleSweepDerivTaylor f a a) ?_ ?_
          · intro y hy
            by_cases hya : y < a
            · rw [poleSweepExtendDeriv, if_pos hya]
            · have hyeq : y = a := le_antisymm hy (le_of_not_gt hya)
              rw [hyeq, poleSweepExtendDeriv, if_neg (lt_irrefl a), if_pos le_rfl]
              simp [poleSweepDerivTaylor, sub_self, mul_zero, add_zero]
          · intro y hy
            by_cases hya : y < a
            · exact False.elim (not_lt.mpr hy hya)
            · by_cases hle : y ≤ a
              · have hyeq : y = a := le_antisymm hle hy
                rw [hyeq, poleSweepExtendDeriv, if_neg (lt_irrefl a), if_pos le_rfl]
                simp [poleSweepDerivTaylor, sub_self, mul_zero, add_zero]
              · rw [poleSweepExtendDeriv, if_neg hya, if_neg hle]
        simpa [poleSweepExtendSecond, lt_irrefl] using hjoin
    · have hu_eq : u = b := by
        rcases lt_or_eq_of_le hau with hlt | heq
        · rcases lt_or_eq_of_le hub' with hlt' | heq'
          · exact False.elim (hmid ⟨hlt, hlt'⟩)
          · exact heq'
        · exact False.elim (hua_eq heq.symm)
      have hau_lt : a < u := by
        rcases lt_or_eq_of_le hau with hlt | heq
        · exact hlt
        · exact False.elim (hua_eq heq.symm)
      have hu_eq' := hu_eq.symm
      subst hu_eq'
      let L : ℝ → ℝ := fun y => if y < a then poleSweepDerivTaylor f a y else deriv f y
      have hL : HasDerivAt L (deriv (deriv f) b) b := by
        have heq : L =ᶠ[nhds b] deriv f := by
          filter_upwards [Ioi_mem_nhds hau_lt] with y hy
          simp [L, if_neg (not_lt.mpr (le_of_lt (mem_Ioi.mp hy)))]
        exact hfb.congr_of_eventuallyEq heq
      have hjoin : HasDerivAt (poleSweepExtendDeriv f a b) (deriv (deriv f) b) b := by
        refine hasDerivAt_join hL (hasDerivAt_poleSweepDerivTaylor f b b) ?_ ?_
        · intro y hy
          by_cases hya : y < a
          · rw [poleSweepExtendDeriv, if_pos hya]
            unfold L
            rw [if_pos hya]
          · rw [poleSweepExtendDeriv, if_neg hya, if_pos hy]
            unfold L
            rw [if_neg hya]
        · intro y hy
          by_cases hyb : y ≤ b
          · have hyeq : y = b := le_antisymm hyb hy
            rw [hyeq, poleSweepExtendDeriv, if_neg (not_lt.mpr (le_of_lt hau_lt)), if_pos le_rfl]
            simp [poleSweepDerivTaylor, sub_self, mul_zero, add_zero]
          · have hya : ¬ y < a :=
              not_lt.mpr ((le_of_lt hau_lt).trans (le_of_lt (lt_of_not_ge hyb)))
            rw [poleSweepExtendDeriv, if_neg hya, if_neg hyb]
      simpa [poleSweepExtendSecond, lt_irrefl, not_lt_of_gt hau_lt] using hjoin

/-- A `C²` real function on an open ray extends to a twice differentiable function on `ℝ` without
changing its value or its first two derivatives on a compact subinterval. -/
private theorem exists_twice_differentiable_extension {Ω : Set ℝ} {a b : ℝ}
    (hΩ : IsOpen Ω) (hab : a ≤ b) (hseg : Icc a b ⊆ Ω) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω) :
    ∃ x : ℝ → ℝ, Differentiable ℝ x ∧ Differentiable ℝ (deriv x) ∧
      ∀ u ∈ Icc a b, x u = f u ∧ deriv x u = deriv f u ∧ deriv (deriv x) u = deriv (deriv f) u := by
  refine ⟨poleSweepExtend f a b, ?_, ?_, ?_⟩
  · intro u
    exact (hasDerivAt_poleSweepExtend hΩ hab hf hseg u).differentiableAt
  · have hder : deriv (poleSweepExtend f a b) = poleSweepExtendDeriv f a b := by
      funext u
      exact (hasDerivAt_poleSweepExtend hΩ hab hf hseg u).deriv
    rw [hder]
    intro u
    exact (hasDerivAt_poleSweepExtendDeriv hΩ hab hf hseg u).differentiableAt
  · intro u hu
    refine ⟨extend_eq_on_Icc hu, ?_, ?_⟩
    · rw [(hasDerivAt_poleSweepExtend hΩ hab hf hseg u).deriv, extendDeriv_eq_on_Icc hu]
    · have hder : deriv (poleSweepExtend f a b) = poleSweepExtendDeriv f a b := by
        funext v
        exact (hasDerivAt_poleSweepExtend hΩ hab hf hseg v).deriv
      rw [hder, (hasDerivAt_poleSweepExtendDeriv hΩ hab hf hseg u).deriv, extendSecond_eq_on_Icc hu]
/-- On the real ray after the common start, the band-zero determination logarithms are the real
reference logarithms. -/
private theorem realColumn_logarithm_eq {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W} (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) (i : Fin m) :
    (T.geometry.determination true ⟨0, hm⟩).logarithm i (u : ℂ) = (T.path.referenceLog i u : ℂ) := by
  classical
  let j₀ : Fin m := ⟨0, hm⟩
  have hroom : (T.geometry.room true j₀).start < u := by
    rw [T.geometry.common_start]
    exact hu
  have hz : (u : ℂ) ∈ (T.geometry.room true j₀).domain :=
    T.geometry.root_ray j₀ rfl true u hroom
  have hzD : (u : ℂ) ∈ (T.geometry.determination true j₀).domain :=
    T.geometry.domain_inside true j₀ hz
  have hstart : T.path.start < u := lt_of_le_of_lt T.geometry.path_start hu
  let det := T.geometry.determination true j₀
  let P := T.path
  have hmain : ∀ r : ℕ, ∀ i : Fin m, m ≤ r + i.val →
      det.logarithm i (u : ℂ) = (P.referenceLog i u : ℂ) := by
    intro r
    induction r with
    | zero =>
        intro i hi
        omega
    | succ r ih =>
        intro i hi
        by_cases hfree : i ∈ Set.range F.freeNode
        · obtain ⟨l, hl⟩ := Set.mem_range.mp hfree
          rw [← hl, det.free_identity (u : ℂ) hzD l]
          have hlog : P.freeLog (u : ℂ) l = (P.referenceLog (F.freeNode l) u : ℂ) := by
            apply Complex.ext
            · rw [Complex.ofReal_re]
              exact (P.free_agreement l u hstart).symm
            · rw [Complex.ofReal_im]
              exact P.freeLog_real u hstart l
          rw [hlog]
        · rw [det.dependency_identity (u : ℂ) hzD i hfree]
          have hbg := hT.2.1 true j₀ (u : ℂ) hz i
          have hcol := (chartControlledTest_realColumn hT hm hu).2.2 i
          have hterm : ∀ j : Fin m,
              (F.coefficient i j : ℂ) * Complex.exp (det.logarithm j (u : ℂ)) =
                Complex.ofReal (F.coefficient i j * Real.exp (P.referenceLog j u)) := by
            intro j
            by_cases hji : j ≤ i
            · have hzc := F.triangular i j hji
              simp [hzc, Complex.ofReal_zero]
            · have hlt : i < j := lt_of_not_ge hji
              have hih := ih j (by omega)
              rw [hih, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
          have hsum : (∑ j, (F.coefficient i j : ℂ) * Complex.exp (det.logarithm j (u : ℂ))) =
              ∑ j, Complex.ofReal (F.coefficient i j * Real.exp (P.referenceLog j u)) :=
            Finset.sum_congr rfl fun j _ => hterm j
          rw [hbg, hcol, hsum, ← Complex.ofReal_sum, ← Complex.ofReal_add]
          exact congrArg Complex.ofReal (P.dependent_agreement i u hstart hfree).symm
  exact hmain m i (by omega)

/-- On the real ray the complex flag scales are the real reference scales. -/
private theorem realColumn_flagScale_eq {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W} (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) (i : Fin m) :
    flagScales E (T.input (u : ℂ)) i = (Real.exp (T.path.referenceLog i u) : ℂ) := by
  let j₀ : Fin m := ⟨0, hm⟩
  have hroom : (T.geometry.room true j₀).start < u := by
    rw [T.geometry.common_start]
    exact hu
  have hz : (u : ℂ) ∈ (T.geometry.room true j₀).domain :=
    T.geometry.root_ray j₀ rfl true u hroom
  rw [flagScales_input_eq_scale E T hz (hT.2.1 true j₀ (u : ℂ) hz) i]
  rw [show (T.geometry.determination true j₀).scale i (u : ℂ) =
      Complex.exp ((T.geometry.determination true j₀).logarithm i (u : ℂ)) from rfl]
  rw [realColumn_logarithm_eq hT hm hu i, ← Complex.ofReal_exp]

/-- On the real ray the ratio unit is the positive real exponential of the reference backgrounds. -/
private theorem realColumn_ratioUnit_pos {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W} (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) :
    (g.ratioUnit E (T.ordinary.value (u : ℂ))).im = 0 ∧
      0 < (g.ratioUnit E (T.ordinary.value (u : ℂ))).re := by
  have hcol := chartControlledTest_realColumn hT hm hu
  have hB (l : Fin m) : E.background (T.ordinary.value (u : ℂ)) l =
      (T.path.referenceBackground u l : ℂ) := hcol.2.2 l
  have hc1 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hc0 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  set c : ℝ := g.leadingCoeff 0 / g.leadingCoeff 1
  have hc : 0 < c := div_pos hc1 hc0
  unfold MixedUnbalancedGeometry.ratioUnit
  have hother : otherMixedClock (0 : Fin 2) = 1 := by simp [otherMixedClock]
  rw [hother, hB (g.leadingNode 0), hB (g.leadingNode 1), hB g.ratioNode]
  have hdiff : ((T.path.referenceBackground u (g.leadingNode 0) -
      T.path.referenceBackground u (g.leadingNode 1) -
      T.path.referenceBackground u g.ratioNode : ℝ) : ℂ) =
      (T.path.referenceBackground u (g.leadingNode 0) : ℂ) -
      (T.path.referenceBackground u (g.leadingNode 1) : ℂ) -
      (T.path.referenceBackground u g.ratioNode : ℂ) := by
    simp [Complex.ofReal_sub]
  rw [← hdiff, ← Complex.ofReal_exp]
  constructor
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, zero_mul]
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos hc (Real.exp_pos _)

/-- A reference logarithm is a chart comparison. -/
private theorem chartComparison_log (j : Fin m) (c : ℝ) :
    ChartComparison (RateExpression.logarithm j, c) :=
  Or.inl ⟨j, rfl⟩

/-- A ready logarithm comparison forces that reference logarithm to be large. -/
private theorem poleSweep_ready_log {H : RateThreshold m} {P : FreePath F} {j : Fin m} {c u : ℝ}
    (hmem : (RateExpression.logarithm j, c) ∈ H.comparisons) (hready : H.Ready P u) :
    c ≤ P.referenceLog j u := by
  simpa [RateExpression.eval] using hready _ hmem

/-- A ready gap comparison forces `L_a - L_b` to be at least the threshold. -/
private theorem poleSweep_ready_gap {H : RateThreshold m} {P : FreePath F} {a b : Fin m}
    {G u : ℝ} (hmem : (gapExpression a b, G) ∈ H.comparisons) (hready : H.Ready P u) :
    G ≤ P.referenceLog a u - P.referenceLog b u := by
  have h := hready (gapExpression a b, G) hmem
  simpa [gapExpression, RateExpression.eval, sub_eq_add_neg] using h

/-- A large enough smallest-node logarithm forces a vanishing modulus under any positive tolerance. -/
private theorem poleSweep_log_forces_small (εm : VanishingModulus) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, ∀ u : ℝ, c ≤ Real.exp u → εm.value u ≤ δ := by
  obtain ⟨U, hU⟩ := (Metric.tendsto_atTop.mp εm.tends_zero) δ hδ
  refine ⟨Real.exp U, ?_⟩
  intro u hu
  have hle : U ≤ u := (Real.exp_le_exp).mp hu
  have hdist : dist (εm.value u) (0 : ℝ) < δ := hU u hle
  rw [Real.dist_eq, sub_zero] at hdist
  exact (abs_lt.mp hdist).2.le

/-- `t^k (1 + log t)^n exp(t - c exp t)` is eventually smaller than any positive tolerance. -/
private theorem poleSweep_exp_decay {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (k n : ℕ) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      t ^ k * (1 + Real.log t) ^ n * Real.exp (t - c * Real.exp t) ≤ η := by
  have hquad : Tendsto (fun s : ℝ => (s * s) * Real.exp (-c * s)) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) c hc).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    rw [Real.rpow_two s, pow_two]
  have hηn : 0 < η / (2 : ℝ) ^ n := by positivity
  obtain ⟨Sdec, hSdec⟩ := (Metric.tendsto_atTop.mp hquad) (η / (2 : ℝ) ^ n) hηn
  have hdiv : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
    have hbase : Tendsto (fun v : ℝ => v * Real.exp (-v)) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (1 : ℝ) zero_lt_one
    refine hbase.comp Real.tendsto_log_atTop |>.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    simp [Real.exp_log hu, Real.exp_neg, div_eq_mul_inv]
  have hratio : Tendsto (fun s : ℝ => Real.log (Real.log s) / Real.log s) atTop (𝓝 0) :=
    hdiv.comp Real.tendsto_log_atTop
  let q : ℕ := max (k + n) 1
  have hfrac : 0 < (1 : ℝ) / (q : ℝ) := by positivity
  obtain ⟨Spow, hSpow⟩ := (Metric.tendsto_atTop.mp hratio) ((1 : ℝ) / (q : ℝ)) hfrac
  let S0 : ℝ := max (max Sdec Spow) (Real.exp (Real.exp 1))
  refine ⟨max (Real.log S0) 0, ?_⟩
  intro t ht
  have hS0pos : (0 : ℝ) < S0 := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have hs0 : S0 ≤ Real.exp t :=
    (Real.log_le_iff_le_exp hS0pos).mp (le_trans (le_max_left _ _) ht)
  set s : ℝ := Real.exp t
  have hspos : 0 < s := Real.exp_pos _
  have hsdec : Sdec ≤ s := le_trans (le_of_eq rfl) (le_trans (le_max_left Sdec _) (le_trans (le_max_left _ _) hs0))
  have hspow : Spow ≤ s := le_trans (le_max_right Sdec Spow) (le_trans (le_max_left _ _) hs0)
  have htge : Real.exp 1 ≤ t := (Real.exp_le_exp).mp (le_trans (le_max_right _ _) hs0)
  have hlogge : Real.exp 1 ≤ Real.log s := by simpa [s, Real.log_exp] using htge
  have hlogpos : 0 < Real.log s := by linarith [Real.exp_pos 1]
  have hll : 1 ≤ Real.log (Real.log s) := by
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hlogge
  have hlogSelf : Real.log (Real.log s) ≤ Real.log s := by
    have hexp : Real.log s ≤ Real.exp (Real.log s) := by
      have h := Real.add_one_le_exp (Real.log s)
      linarith
    have hlog := Real.log_le_log hlogpos (by simpa [Real.exp_log hlogpos] using hexp)
    simpa [Real.log_exp] using hlog
  have htwo : 1 + Real.log (Real.log s) ≤ 2 * Real.log s := by
    linarith [hll, hlogSelf]
  have hdistPow := hSpow s hspow
  rw [Real.dist_eq, sub_zero] at hdistPow
  have hratio_lt : Real.log (Real.log s) / Real.log s < 1 / (q : ℝ) := (abs_lt.mp hdistPow).2
  have hnpos : 0 < (q : ℝ) := by positivity
  have hloglog_lt : Real.log (Real.log s) < (1 / (q : ℝ)) * Real.log s := by
    have hmul := mul_lt_mul_of_pos_right hratio_lt hlogpos
    simpa [div_mul_cancel₀ _ hlogpos.ne'] using hmul
  have hcoeff : (q : ℝ) * Real.log (Real.log s) < Real.log s := by
    calc (q : ℝ) * Real.log (Real.log s)
        < (q : ℝ) * ((1 / (q : ℝ)) * Real.log s) :=
          mul_lt_mul_of_pos_left hloglog_lt hnpos
      _ = Real.log s := by field_simp
  have hlogPow : (Real.log s) ^ q ≤ s := by
    have hposLog : 0 < Real.log s := hlogpos
    have hnat : (Real.log s) ^ q = Real.exp ((q : ℝ) * Real.log (Real.log s)) := by
      rw [← Real.rpow_natCast (Real.log s) q, Real.rpow_def_of_pos hposLog, mul_comm]
    rw [hnat]
    exact (Real.exp_le_exp.mpr hcoeff.le).trans (by rw [Real.exp_log hspos])
  have hquad_le : s * s * Real.exp (-c * s) ≤ η / (2 : ℝ) ^ n := by
    have hdist := hSdec s hsdec
    rw [Real.dist_eq, sub_zero] at hdist
    exact (abs_lt.mp hdist).2.le
  have htlog : t = Real.log s := by simp [s, Real.log_exp]
  have hpowLe : (Real.log s) ^ (k + n) ≤ (Real.log s) ^ q := by
    have hkn : k + n ≤ q := by
      dsimp [q]
      exact le_max_left _ _
    exact pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log s) hkn
  calc t ^ k * (1 + Real.log t) ^ n * Real.exp (t - c * s)
      = (Real.log s) ^ k * (1 + Real.log (Real.log s)) ^ n * (s * Real.exp (-c * s)) := by
        rw [htlog, Real.exp_sub, Real.exp_log hspos, div_eq_mul_inv, ← Real.exp_neg]
        ring_nf
    _ ≤ (2 : ℝ) ^ n * (Real.log s) ^ (k + n) * (s * Real.exp (-c * s)) := by
        have hpoly : (1 + Real.log (Real.log s)) ^ n ≤ (2 * Real.log s) ^ n := by
          exact pow_le_pow_left₀ (by linarith) htwo n
        have hmul : (Real.log s) ^ k * (1 + Real.log (Real.log s)) ^ n ≤
            (Real.log s) ^ k * (2 * Real.log s) ^ n :=
          mul_le_mul_of_nonneg_left hpoly (by positivity)
        have hpow : (2 * Real.log s) ^ n = (2 : ℝ) ^ n * (Real.log s) ^ n := mul_pow _ _ _
        have hform : (Real.log s) ^ k * (2 * Real.log s) ^ n =
            (2 : ℝ) ^ n * (Real.log s) ^ (k + n) := by rw [hpow]; ring
        have hmain : (Real.log s) ^ k * (1 + Real.log (Real.log s)) ^ n ≤
            (2 : ℝ) ^ n * (Real.log s) ^ (k + n) := hmul.trans (by simpa [hform])
        exact mul_le_mul_of_nonneg_right hmain (by positivity)
    _ ≤ (2 : ℝ) ^ n * (Real.log s) ^ q * (s * Real.exp (-c * s)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hpowLe (by positivity)
    _ = (2 : ℝ) ^ n * ((Real.log s) ^ q * s * Real.exp (-c * s)) := by ring_nf
    _ ≤ (2 : ℝ) ^ n * (s * s * Real.exp (-c * s)) := by
        have hinner : (Real.log s) ^ q * s ≤ s * s :=
          mul_le_mul_of_nonneg_right hlogPow hspos.le
        have hmid : (Real.log s) ^ q * s * Real.exp (-c * s) ≤ s * s * Real.exp (-c * s) :=
          mul_le_mul_of_nonneg_right hinner (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_left hmid (by positivity)
    _ ≤ (2 : ℝ) ^ n * (η / (2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left hquad_le (by positivity)
    _ = η := by field_simp

/-- After the common start, each reference rate is positive and at most the logarithmic majorant. -/
private theorem poleSweep_rate_le {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W} (_hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) (i : Fin m) :
    0 < T.path.rate i u ∧
      T.path.rate i u ≤ T.geometry.constant * T.path.referenceLog i u *
        (1 + Real.log (T.path.referenceLog i u)) ^ T.geometry.polylogPower := by
  have hroom : (T.geometry.room true ⟨0, hm⟩).start < u := by
    rw [T.geometry.common_start]
    exact hu
  have hnode : (T.geometry.room true i).start < u := by
    rw [T.geometry.common_start]
    exact hu
  exact ⟨T.geometry.rates_positive true i u hnode,
    (T.geometry.real_rate_bounds true ⟨0, hm⟩ i u hroom).2⟩

/-- The second derivative of a reference logarithm is at most `εm` times the square of its rate. -/
private theorem poleSweep_rate_second_le {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W} (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) (i : Fin m) :
    |deriv (T.path.rate i) u| ≤ εm.value u * (T.path.rate i u) ^ 2 := by
  have hroom : (T.geometry.room true ⟨0, hm⟩).start < u := by
    rw [T.geometry.common_start]
    exact hu
  exact (T.geometry.second_rate_small true ⟨0, hm⟩ i u hroom).trans
    (mul_le_mul_of_nonneg_right (hT.2.2.2.2.2.2.2.2.2.2.1 u hu.le) (sq_nonneg _))

/-- The shift exponent and its first two derivatives, written out along a free path. -/
private theorem poleSweep_sigma_deriv (P : FreePath F) (νrow : Space m) (u : ℝ) :
    let σ := fun v => ∑ l : Fin m, νrow l * Real.exp (P.referenceLog l v)
    HasDerivAt σ (∑ l : Fin m, νrow l * P.rate l u * Real.exp (P.referenceLog l u)) u ∧
      HasDerivAt (fun v => ∑ l : Fin m, νrow l * P.rate l v * Real.exp (P.referenceLog l v))
        (∑ l : Fin m, νrow l * (deriv (P.rate l) u + (P.rate l u) ^ 2) *
          Real.exp (P.referenceLog l u)) u := by
  intro σ
  have hterm (l : Fin m) : HasDerivAt (fun v => Real.exp (P.referenceLog l v))
      (Real.exp (P.referenceLog l u) * P.rate l u) u := by
    simpa [FreePath.rate] using
      (((P.referenceLog_smooth l).differentiable (by simp)).differentiableAt.hasDerivAt.exp)
  have hrate (l : Fin m) : HasDerivAt (P.rate l) (deriv (P.rate l) u) u := by
    have hiter := ContDiff.iterate_deriv 1 (P.referenceLog_smooth l)
    have hdiff : DifferentiableAt ℝ (fun v => deriv (P.referenceLog l) v) u :=
      (hiter.differentiable (by simp)).differentiableAt
    have hfun : (fun v => deriv (P.referenceLog l) v) = P.rate l := by
      funext v
      rfl
    rw [← hfun]
    exact hdiff.hasDerivAt
  refine ⟨?_, ?_⟩
  · have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m)))
      (fun l _ => (hterm l).const_mul (νrow l))
    simpa [σ, mul_comm, mul_left_comm, mul_assoc] using hsum
  · have hprod (l : Fin m) : HasDerivAt (fun v => P.rate l v * Real.exp (P.referenceLog l v))
        ((deriv (P.rate l) u + (P.rate l u) ^ 2) * Real.exp (P.referenceLog l u)) u := by
      have hmul := (hrate l).mul (hterm l)
      have hfun : (P.rate l * fun v => Real.exp (P.referenceLog l v)) =
          fun v => P.rate l v * Real.exp (P.referenceLog l v) := by
        funext v
        rfl
      rw [hfun] at hmul
      convert hmul using 1
      ring
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m)))
      (fun l _ => (hprod l).const_mul (νrow l))
    simpa [mul_comm, mul_left_comm, mul_assoc] using hsum

/-- Every gap `L_a - L_b ≥ g` with `a < b` is a chart comparison. -/
private theorem chartComparison_mem_allGapComparisons {g0 : ℝ} {e : RateExpression m × ℝ}
    (he : e ∈ allGapComparisons m g0) : ChartComparison e := by
  rw [allGapComparisons, List.mem_flatMap] at he
  obtain ⟨a, _, he⟩ := he
  rw [List.mem_filterMap] at he
  obtain ⟨b, _, hb⟩ := he
  by_cases hab : a < b
  · rw [if_pos hab] at hb
    have hb' : (gapExpression a b, g0) = e := Option.some_injective _ hb
    refine Or.inr ⟨a, b, hab, ?_⟩
    rw [← hb', gapExpression]
  · rw [if_neg hab] at hb
    simp at hb

/-- Complexification preserves distances of ordinary points. -/
private theorem poleSweep_dist_complexify {x y : Space n} :
    dist (complexify x) (complexify y) = dist x y := by
  apply le_antisymm
  · rw [dist_pi_le_iff dist_nonneg]
    intro j
    dsimp [complexify]
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
    exact dist_le_pi_dist x y j
  · rw [dist_pi_le_iff dist_nonneg]
    intro j
    have h := dist_le_pi_dist (complexify x) (complexify y) j
    dsimp [complexify] at h
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm] at h
    exact h

private theorem poleSweep_complexify_mem_ball {t s : Space n} {ρ : ℝ} :
    complexify t ∈ Metric.ball (complexify s) ρ ↔ t ∈ Metric.ball s ρ := by
  rw [Metric.mem_ball, Metric.mem_ball, poleSweep_dist_complexify]

private theorem poleSweep_complexify_analytic (x : Space n) :
    AnalyticAt ℝ (complexify : Space n → ComplexSpace n) x := by
  apply AnalyticAt.pi
  intro j
  exact (Complex.ofRealCLM.analyticAt _).comp
    ((ContinuousLinearMap.proj (R := ℝ) j).analyticAt x)


/-- On the real ball inside the fast chart, a clock value is real: it agrees with its real germ on the
chart's real ball, and the imaginary part is real-analytic on the larger ball. -/
private theorem poleSweep_clock_im_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g TC)
    (c : Fin 2) {t : Space n} (ht : t ∈ Metric.ball b (κ.radius / 2)) :
    (((fastChartData A).clock c).value (complexify t)).im = 0 := by
  let R : ℝ := 4 * κ.radius
  let U : Set (Space n) := Metric.ball b R
  let f : Space n → ℝ := fun s => (((fastChartData A).clock c).value (complexify s)).im
  have hR : 0 < R := by
    dsimp [R]
    nlinarith [κ.radius_pos]
  have hclockDom : Metric.ball (complexify b) R ⊆ ((fastChartData A).clock c).domain := by
    intro w hw
    have hwball : w ∈ Metric.ball (fun j => (b j : ℂ)) (4 * κ.radius) := by
      have heq : complexify b = fun j => (b j : ℂ) := by
        funext j
        rfl
      rw [heq] at hw
      dsimp [R] at hw
      exact hw
    have hord : w ∈ (fastChartData A).ordinaryDomain := κ.ball_inside hwball
    have hmem := hord
    change w ∈ (fastExtension D).domain ∩ ((fastChartData A).clock 0).domain ∩
      ((fastChartData A).clock 1).domain ∩ ⋂ j, ((fastChartData A).bounded j).domain at hmem
    fin_cases c
    · exact hmem.1.1.2
    · exact hmem.1.2
  have hf : AnalyticOnNhd ℝ f U := by
    intro x hx
    have hxC : complexify x ∈ Metric.ball (complexify b) R :=
      (poleSweep_complexify_mem_ball).mpr hx
    have hval : AnalyticAt ℂ ((fastChartData A).clock c).value (complexify x) :=
      ((fastChartData A).clock c).analytic (complexify x) (hclockDom hxC)
    have hcomp : AnalyticAt ℝ (fun s => ((fastChartData A).clock c).value (complexify s)) x := by
      simpa [Function.comp_def] using
        (hval.restrictScalars (𝕜 := ℝ)).comp (poleSweep_complexify_analytic x)
    simpa [f, Function.comp_def, Complex.imCLM_apply] using
      (Complex.imCLM.analyticAt _).comp hcomp
  have hr0 : 0 < min (fastExtension D).radius R :=
    lt_min (fastExtension D).radius_positive hR
  have hzero : f =ᶠ[𝓝 b] (0 : Space n → ℝ) := by
    filter_upwards [Metric.ball_mem_nhds b hr0] with s hs
    have hsE : s ∈ Metric.ball b (fastExtension D).radius :=
      Metric.ball_subset_ball (min_le_left _ _) hs
    have hagree := ((fastChartData A).clock c).real_agreement s hsE
    simp [f, hagree]
  have hU : IsPreconnected U := (convex_ball b R).isPreconnected
  have hfb : EqOn f 0 U :=
    hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU (Metric.mem_ball_self hR) hzero
  have htU : t ∈ U := by
    dsimp [U]
    exact Metric.ball_subset_ball (by nlinarith [κ.radius_pos]) ht
  simpa [f] using hfb htU

private theorem exponentOfCoordinates_neg_of_leading {m : ℕ} {v : Space m} {j : Fin m}
    (hj : v j < 0) (hzero : ∀ l, l < j → v l = 0) : exponentOfCoordinates m v < 0 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [← exponentOfCoordinates_zero (m + 1)]
    change toLex (v 0, exponentOfCoordinates m (Fin.tail v)) <
      toLex (0, exponentOfCoordinates m 0)
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases hj0 : j = 0
    · exact Or.inl (by simpa [hj0] using hj)
    · have hjpos : 0 < j.val := by
        have hjne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
      have hzeroHead : v 0 = 0 := hzero 0 (by exact hjpos)
      let j' : Fin m := ⟨j.val - 1, by omega⟩
      have hj' : j'.succ = j := by
        apply Fin.ext
        dsimp [j']
        omega
      refine Or.inr ⟨?_, ?_⟩
      · simp [hzeroHead]
      · rw [exponentOfCoordinates_zero m]
        exact ih (v := Fin.tail v) (j := j')
          (by simpa only [Fin.tail, hj'] using hj) (by
            intro l hl
            apply hzero l.succ
            rw [← hj']
            exact Fin.succ_lt_succ_iff.mpr hl)

private theorem flagFirstIndex_eq_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex ν = Nat.find h := by
  classical
  simp only [flagFirstIndex]
  exact dif_pos h

private theorem flagFirstIndex_lt_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν < m := by
  rw [flagFirstIndex_eq_of_exists h]
  exact (Nat.find_spec h).1

private theorem flagFirstIndex_ne_zero_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) {hf : flagFirstIndex ν < m} :
    ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := by
  have hidx : (⟨flagFirstIndex ν, hf⟩ : Fin m) = ⟨Nat.find h, (Nat.find_spec h).1⟩ := by
    apply Fin.ext
    exact flagFirstIndex_eq_of_exists h
  intro hzero
  exact (Nat.find_spec h).2 (by rwa [hidx] at hzero)

private theorem flagFirstIndex_zero_of_lt {m : ℕ} {ν : Space m} {l : ℕ} (hl : l < m)
    (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [flagFirstIndex_eq_of_exists hex] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

private theorem flagFirstIndex_lt_of_pos {m : ℕ} {ν : Space m}
    (hpos : 0 < exponentOfCoordinates m ν) : flagFirstIndex ν < m := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun l => h l.val l.isLt)
  exact flagFirstIndex_lt_of_exists hex

private theorem flagFirstIndex_pos {m : ℕ} {ν : Space m} (hpos : 0 < exponentOfCoordinates m ν)
    {hf : flagFirstIndex ν < m} : 0 < ν ⟨flagFirstIndex ν, hf⟩ := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun l => h l.val l.isLt)
  have hnor : ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := flagFirstIndex_ne_zero_of_exists hex
  rcases lt_trichotomy (ν ⟨flagFirstIndex ν, hf⟩) 0 with hneg | heq | hgt
  · have hbefore : ∀ l, l < (⟨flagFirstIndex ν, hf⟩ : Fin m) → ν l = 0 := by
      intro l hl
      exact flagFirstIndex_zero_of_lt l.isLt hl
    have := exponentOfCoordinates_neg_of_leading hneg hbefore
    exact absurd this (not_lt.mpr hpos.le)
  · exact absurd heq hnor
  · exact hgt

/-- Once later nodes are at least `G` below the first index, a positive lex exponent has shift sum
at least half its leading term. -/
private theorem poleSweep_shiftSum_lower {ν : Space m} {f : Fin m} (_hf : 0 < ν f)
    (hzero : ∀ l : Fin m, l < f → ν l = 0) {G : ℝ}
    (htail : Real.exp (-G) * (∑ l : Fin m, if f < l then |ν l| else 0) ≤ ν f / 2)
    {ρ : Fin m → ℝ} (hgap : ∀ l : Fin m, f < l → G ≤ ρ f - ρ l) :
    (ν f / 2) * Real.exp (ρ f) ≤ ∑ l : Fin m, ν l * Real.exp (ρ l) := by
  classical
  let late := Finset.univ.filter (fun l : Fin m => f < l)
  have hrest : ∑ l ∈ Finset.univ.filter (fun l : Fin m => ¬ f < l), ν l * Real.exp (ρ l) =
      ν f * Real.exp (ρ f) := by
    rw [Finset.sum_eq_single f]
    · intro l hm hlne
      have hnot : ¬ f < l := (Finset.mem_filter.mp hm).2
      have hle : l ≤ f := le_of_not_gt hnot
      rcases lt_or_eq_of_le hle with hlt | heq
      · simp [hzero l hlt]
      · exact absurd heq hlne
    · intro hfout
      exact False.elim (hfout (Finset.mem_filter.mpr ⟨Finset.mem_univ f, lt_irrefl f⟩))
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (fun l : Fin m => f < l) (fun l => ν l * Real.exp (ρ l))
  have hsum : ∑ l : Fin m, ν l * Real.exp (ρ l) =
      ∑ l ∈ late, ν l * Real.exp (ρ l) + ν f * Real.exp (ρ f) := by
    rw [← hsplit, hrest]
  have hterm : ∀ l ∈ late, -(|ν l| * Real.exp (ρ f - G)) ≤ ν l * Real.exp (ρ l) := by
    intro l hl
    have hfl : f < l := (Finset.mem_filter.mp hl).2
    have hexp : Real.exp (ρ l) ≤ Real.exp (ρ f - G) :=
      Real.exp_le_exp.mpr (by linarith [hgap l hfl])
    have hν : -|ν l| ≤ ν l := neg_abs_le _
    have hleft : -(|ν l| * Real.exp (ρ l)) ≤ ν l * Real.exp (ρ l) := by
      simpa [neg_mul] using mul_le_mul_of_nonneg_right hν (Real.exp_pos (ρ l)).le
    have habs : |ν l| * Real.exp (ρ l) ≤ |ν l| * Real.exp (ρ f - G) :=
      mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
    linarith
  have hlate : ∑ l ∈ late, -(|ν l| * Real.exp (ρ f - G)) ≤ ∑ l ∈ late, ν l * Real.exp (ρ l) :=
    Finset.sum_le_sum hterm
  have hnegsum : ∑ l ∈ late, -(|ν l| * Real.exp (ρ f - G)) =
      -(Real.exp (ρ f - G) * ∑ l ∈ late, |ν l|) := by
    rw [Finset.sum_neg_distrib]
    have hmul : ∀ l ∈ late, |ν l| * Real.exp (ρ f - G) = Real.exp (ρ f - G) * |ν l| := by
      intro l _
      ring
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum]
  have htailSum : ∑ l ∈ late, |ν l| = ∑ l : Fin m, if f < l then |ν l| else 0 := by
    rw [Finset.sum_filter]
  have hexpG : Real.exp (ρ f - G) = Real.exp (ρ f) * Real.exp (-G) := by
    rw [← Real.exp_add]
    ring_nf
  have hbound : -(Real.exp (ρ f) * (ν f / 2)) ≤ ∑ l ∈ late, ν l * Real.exp (ρ l) := by
    have hstep1 : -(Real.exp (ρ f - G) * ∑ l ∈ late, |ν l|) ≤ ∑ l ∈ late, ν l * Real.exp (ρ l) := by
      rw [← hnegsum]
      exact hlate
    have hstep2 : Real.exp (ρ f - G) * ∑ l ∈ late, |ν l| =
        Real.exp (ρ f) * (Real.exp (-G) * ∑ l : Fin m, if f < l then |ν l| else 0) := by
      rw [hexpG, htailSum]
      ring
    have hexp_nonneg : 0 ≤ Real.exp (ρ f) := (Real.exp_pos _).le
    have hmul : Real.exp (ρ f) * (Real.exp (-G) * ∑ l : Fin m, if f < l then |ν l| else 0) ≤
        Real.exp (ρ f) * (ν f / 2) :=
      mul_le_mul_of_nonneg_left htail hexp_nonneg
    linarith
  rw [hsum]
  linarith [Real.exp_pos (ρ f)]

/-- Flag scales of the fast extension agree with the real reference scales on the real column. -/
private theorem poleSweep_scale_ofReal {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g TC)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (i : Fin m) :
    flagScales (fastExtension D) (T.input (u : ℂ)) i =
      (Real.exp (T.path.referenceLog i u) : ℂ) := by
  simpa [flagScales, FlagChartExtension.restrict] using realColumn_flagScale_eq hT hm hu i

/-- The inverse slot is not extracted at a band at or before the ratio node. -/
private theorem poleSweep_inverse_not_early {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) {j : ℕ} (hj : j ≤ g.ratioNode.val) :
    ¬ (smallBasePres g (fastChartData A) ν hν).Early j
        (fastPoleRatio g (fastExtension D)).inverseSlot := by
  have hex : ∃ l : ℕ, ∃ hl : l < m, F.coefficient g.ratioNode ⟨l, hl⟩ ≠ 0 :=
    ⟨g.retirementNode.val, g.retirementNode.isLt, ne_of_gt g.retirement_pos⟩
  have hfind : Nat.find hex = g.retirementNode.val := by
    rw [Nat.find_eq_iff hex]
    refine ⟨⟨g.retirementNode.isLt, ne_of_gt g.retirement_pos⟩, ?_⟩
    intro l hl h
    obtain ⟨hlm, hne⟩ := h
    exact hne (g.retirement_before ⟨l, hlm⟩ (Fin.lt_iff_val_lt_val.mpr hl))
  have hfirst : flagFirstIndex (F.coefficient g.ratioNode) = g.retirementNode.val := by
    rw [flagFirstIndex_eq_of_exists hex, hfind]
  let P := smallBasePres g (fastChartData A) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  let inverse : FastSlotIndex g := ⟨FastSlot.inverse, by trivial⟩
  have hslot : ((fastSlotEquiv g).symm Q.inverseSlot).1 = FastSlot.inverse := by
    have hinv : Q.inverseSlot = fastSlotEquiv g inverse := rfl
    rw [hinv]
    exact congrArg Subtype.val (Equiv.symm_apply_apply (fastSlotEquiv g) inverse)
  have hexp : P.exponent Q.inverseSlot = F.coefficient g.ratioNode := by
    change smallSlotExponent g ν ((fastSlotEquiv g).symm Q.inverseSlot).1 = _
    rw [hslot]
    rfl
  unfold FlagPresentation.Early
  rw [hexp, hfirst]
  have hret : g.ratioNode.val < g.retirementNode.val :=
    Fin.lt_iff_val_lt_val.mp g.ratio_lt_retirement
  omega

/-- Correction coefficients are real. -/
private theorem poleSweep_theta_im {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (c : Fin 2) (s : FastSlot m) :
    (fastThetaCoeff g c s).im = 0 := by
  cases s <;> simp [fastThetaCoeff] <;> split_ifs <;> simp

/-- On the real column the ordinary value is the complexification of the real reference. -/
private theorem poleSweep_ordinary_complexify {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W} (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) :
    T.ordinary.value (u : ℂ) = complexify (T.ordinary.real_reference u) := by
  have hdom := (chartControlledTest_realColumn hT hm hu).1
  funext j
  exact congrFun (T.ordinary.real_agreement u hdom) j

/-- The real reference of a controlled test lies in the real ball of radius `κ.radius / 2`. -/
private theorem poleSweep_reference_mem_ball {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g TC)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) :
    T.ordinary.real_reference u ∈ Metric.ball b (κ.radius / 2) := by
  rw [← poleSweep_complexify_mem_ball]
  have hbox := (chartControlledTest_realColumn hT hm hu).2.1
  have hball := κ.box_inner hbox
  have hv := poleSweep_ordinary_complexify hT hm hu
  have heq : complexify b = fun j => (b j : ℂ) := by
    funext j
    rfl
  rw [hv] at hball
  rw [← heq] at hball
  exact hball

/-- Chart backgrounds on the real column are the real reference backgrounds. -/
private theorem poleSweep_background_ofReal {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g TC)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (l : Fin m) :
    (fastExtension D).background (T.ordinary.value (u : ℂ)) l =
      (T.path.referenceBackground u l : ℂ) := by
  simpa [FlagChartExtension.restrict] using (chartControlledTest_realColumn hT hm hu).2.2 l

/-- A shift monomial on the real column is the real exponential of the reference shift sum. -/
private theorem poleSweep_shift_ofReal {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g TC)
    (ν : ℝ) (hν : 0 ≤ ν) {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (νrow : Space m) :
    flagShiftFrom (fastExtension D) 0 νrow (T.input (u : ℂ)) =
      (Real.exp (-∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l u)) : ℂ) := by
  unfold flagShiftFrom
  have hterm : ∀ l : Fin m,
      (if 0 ≤ l.val then (νrow l : ℂ) * flagScales (fastExtension D) (T.input (u : ℂ)) l else 0) =
        ((νrow l * Real.exp (T.path.referenceLog l u) : ℝ) : ℂ) := by
    intro l
    rw [if_pos (Nat.zero_le l.val), poleSweep_scale_ofReal g TC κ hT hm hu l, ← Complex.ofReal_mul]
  have hsum : (∑ l : Fin m,
      if 0 ≤ l.val then (νrow l : ℂ) * flagScales (fastExtension D) (T.input (u : ℂ)) l else 0) =
      ∑ l : Fin m, ((νrow l * Real.exp (T.path.referenceLog l u) : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun l _ => hterm l
  rw [hsum, ← Complex.ofReal_sum, ← Complex.ofReal_neg, ← Complex.ofReal_exp]

private theorem poleSweep_mul_im_zero {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) : (z * w).im = 0 := by
  simp [Complex.mul_im, hz, hw]

/-- A correction coefficient times its slot argument is real on the real column. -/
private theorem poleSweep_argument_mul_theta_im {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g TC)
    (ν : ℝ) (hν : 0 ≤ ν) {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (c : Fin 2)
    (t : Fin (smallBasePres g (fastChartData A) ν hν).count) :
    (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        (smallBasePres g (fastChartData A) ν hν).argument t
          (T.input (u : ℂ))).im = 0 := by
  classical
  let P := smallBasePres g (fastChartData A) ν hν
  let s := (fastSlotEquiv g).symm t
  let x := T.input (u : ℂ)
  have harg : P.argument t x =
      flagShiftFrom (fastExtension D) 0 (P.exponent t) x * P.factor t (complexOrdinaryPart x) := rfl
  have hord : complexOrdinaryPart x = T.ordinary.value (u : ℂ) := by
    funext j
    simp [x, PacketTest.input, complexOrdinaryPart, Fin.append_left]
  have hshift : (flagShiftFrom (fastExtension D) 0 (P.exponent t) x).im = 0 := by
    rw [poleSweep_shift_ofReal g TC κ ν hν hT hm hu (P.exponent t)]
    simp only [Complex.ofReal_im]
  have hpair : (fastThetaCoeff g c s.1 * P.factor t (complexOrdinaryPart x)).im = 0 := by
    rw [hord]
    cases slot : s.1 with
    | thetaNode c' l =>
      by_cases hcc : c' = c
      · have hθ : fastThetaCoeff g c s.1 =
            ((g.clockRow c l / g.leadingCoeff c : ℝ) : ℂ) := by
          simp [slot, hcc, fastThetaCoeff]
        have hB : P.factor t (T.ordinary.value (u : ℂ)) =
            (Real.exp (T.path.referenceBackground u l -
              T.path.referenceBackground u (g.leadingNode c')) : ℂ) := by
          have hf : P.factor t = smallSlotFactor g (fastChartData A) ν s.1 := rfl
          rw [hf, slot]
          simp only [smallSlotFactor, fastSlotFactor]
          rw [poleSweep_background_ofReal g TC κ hT hm hu l,
            poleSweep_background_ofReal g TC κ hT hm hu (g.leadingNode c'),
            ← Complex.ofReal_sub, ← Complex.ofReal_exp]
        rw [← slot, hθ, hB]
        exact poleSweep_mul_im_zero (by simp only [Complex.ofReal_im])
          (by simp only [Complex.ofReal_im])
      · simp [slot, hcc, fastThetaCoeff]
    | thetaOrdinary c' =>
      by_cases hcc : c' = c
      · have hθ : fastThetaCoeff g c s.1 = (((g.leadingCoeff c)⁻¹ : ℝ) : ℂ) := by
          simp [slot, hcc, fastThetaCoeff]
        have hclock : (((fastChartData A).clock c').value (T.ordinary.value (u : ℂ))).im = 0 := by
          rw [poleSweep_ordinary_complexify hT hm hu]
          exact poleSweep_clock_im_zero g TC κ c' (poleSweep_reference_mem_ball g TC κ hT hm hu)
        have hB : Complex.exp (-(fastExtension D).background (T.ordinary.value (u : ℂ))
            (g.leadingNode c')) =
            (Real.exp (-T.path.referenceBackground u (g.leadingNode c')) : ℂ) := by
          rw [poleSweep_background_ofReal g TC κ hT hm hu (g.leadingNode c'),
            ← Complex.ofReal_neg, ← Complex.ofReal_exp]
        have hf : P.factor t (T.ordinary.value (u : ℂ)) =
            ((fastChartData A).clock c').value (T.ordinary.value (u : ℂ)) *
              Complex.exp (-(fastExtension D).background (T.ordinary.value (u : ℂ))
                (g.leadingNode c')) := by
          have hfactor : P.factor t = smallSlotFactor g (fastChartData A) ν s.1 := rfl
          rw [hfactor, slot]
          rfl
        have hfacIm : (P.factor t (T.ordinary.value (u : ℂ))).im = 0 := by
          rw [hf, hB]
          exact poleSweep_mul_im_zero hclock (by simp only [Complex.ofReal_im])
        rw [← slot, hθ]
        exact poleSweep_mul_im_zero (by simp only [Complex.ofReal_im]) hfacIm
      · simp [slot, hcc, fastThetaCoeff]
    | charge => simp [slot, fastThetaCoeff]
    | shift => simp [slot, fastThetaCoeff]
    | shiftNode l => simp [slot, fastThetaCoeff]
    | shiftOrdinary => simp [slot, fastThetaCoeff]
    | inverse => simp [slot, fastThetaCoeff]
    | leadInverse c' => simp [slot, fastThetaCoeff]
  rw [harg]
  have hcomm : fastThetaCoeff g c s.1 *
      (flagShiftFrom (fastExtension D) 0 (P.exponent t) x * P.factor t (complexOrdinaryPart x)) =
      (fastThetaCoeff g c s.1 * P.factor t (complexOrdinaryPart x)) *
        flagShiftFrom (fastExtension D) 0 (P.exponent t) x := by ring
  rw [hcomm]
  exact poleSweep_mul_im_zero hpair hshift

/-- Each correction sum at a band point on the real column is real. -/
private theorem poleSweep_correctionSum_im {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g TC)
    (ν : ℝ) (hν : 0 ≤ ν) {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (c : Fin 2) (j : ℕ) :
    (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((smallBasePres g (fastChartData A) ν hν).pointAt j
          (T.input (u : ℂ))).1 t).im = 0 := by
  classical
  let P := smallBasePres g (fastChartData A) ν hν
  let x := T.input (u : ℂ)
  have hterm : ∀ t, (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * (P.pointAt j x).1 t).im = 0 := by
    intro t
    by_cases hE : P.Early j t
    · have hy : (P.pointAt j x).1 t = 0 := by
        simp [FlagPresentation.pointAt, hE]
      simp [hy]
    · have hy : (P.pointAt j x).1 t = P.argument t x := by
        simp [FlagPresentation.pointAt, hE]
      rw [hy]
      exact poleSweep_argument_mul_theta_im g TC κ ν hν hT hm hu c t
  have him : (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * (P.pointAt j x).1 t).im =
      ∑ t, (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * (P.pointAt j x).1 t).im := by
    simpa using Complex.imLm.map_sum
      (fun t => fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * (P.pointAt j x).1 t) Finset.univ
  rw [him]
  exact Finset.sum_eq_zero fun t _ => hterm t

private theorem poleSweep_eq_ofReal {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using hz

/-- On the real column, once the denominator correction does not vanish, the retained ratio is the real
scale times the real ratio unit times the real correction quotient. -/
private theorem poleSweep_value_re {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g TC)
    (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m) (hj : j.val ≤ g.ratioNode.val)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u)
    (hden : 1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 *
        ((smallBasePres g (fastChartData A) ν hν).pointAt j.val
          (T.input (u : ℂ))).1 t ≠ 0) :
    ((fastPoleRatio g (fastExtension D)).value
        ((smallBasePres g (fastChartData A) ν hν).pointAt j.val
          (T.input (u : ℂ)))).re =
      Real.exp (T.path.referenceLog g.ratioNode u) *
        (g.ratioUnit (fastExtension D) (T.ordinary.value (u : ℂ))).re *
        ((1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
            ((smallBasePres g (fastChartData A) ν hν).pointAt j.val
              (T.input (u : ℂ))).1 t).re /
          (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 *
            ((smallBasePres g (fastChartData A) ν hν).pointAt j.val
              (T.input (u : ℂ))).1 t).re) := by
  classical
  let P := smallBasePres g (fastChartData A) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  let x := T.input (u : ℂ)
  let y := P.pointAt j.val x
  have hnot := poleSweep_inverse_not_early g ν hν hj
  have hcoord : y.1 Q.inverseSlot = P.argument Q.inverseSlot x := by
    by_cases hE : P.Early j.val Q.inverseSlot
    · exact absurd hE hnot
    · simp [y, FlagPresentation.pointAt, hE]
  let inverse : FastSlotIndex g := ⟨FastSlot.inverse, by trivial⟩
  have hkind : ((fastSlotEquiv g).symm Q.inverseSlot).1 = FastSlot.inverse := by
    have hinv : Q.inverseSlot = fastSlotEquiv g inverse := rfl
    rw [hinv]
    exact congrArg Subtype.val (Equiv.symm_apply_apply (fastSlotEquiv g) inverse)
  have hargNe : P.argument Q.inverseSlot x ≠ 0 := by
    have harg : P.argument Q.inverseSlot x =
        flagShiftFrom (fastExtension D) 0 (P.exponent Q.inverseSlot) x *
          P.factor Q.inverseSlot (complexOrdinaryPart x) := rfl
    rw [harg]
    refine mul_ne_zero ?_ ?_
    · rw [poleSweep_shift_ofReal g TC κ ν hν hT hm hu (P.exponent Q.inverseSlot)]
      exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    · have hf : P.factor Q.inverseSlot =
          smallSlotFactor g (fastChartData A) ν
            ((fastSlotEquiv g).symm Q.inverseSlot).1 := rfl
      rw [hf, hkind]
      simp only [smallSlotFactor, fastSlotFactor]
      exact Complex.exp_ne_zero _
  have hdenForm : 1 + ∑ t, Q.denominator t y.2 * y.1 t =
      1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t := by
    simp [Q, fastPoleRatio, otherMixedClock]
  have hnumForm : 1 + ∑ t, Q.numerator t y.2 * y.1 t =
      1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * y.1 t := by
    simp [Q, fastPoleRatio]
  have hexp : P.exponent Q.inverseSlot = F.coefficient g.ratioNode := by
    change smallSlotExponent g ν ((fastSlotEquiv g).symm Q.inverseSlot).1 = _
    rw [hkind]
    rfl
  have hstart : T.path.start < u := lt_of_le_of_lt T.geometry.path_start hu
  have hdep := T.path.dependent_agreement g.ratioNode u hstart g.ratio_dependent
  have hord0 : complexOrdinaryPart x = T.ordinary.value (u : ℂ) := by
    funext i
    simp [x, PacketTest.input, complexOrdinaryPart, Fin.append_left]
  have hinvArg : P.argument Q.inverseSlot x = (flagScales (fastExtension D) x g.ratioNode)⁻¹ := by
    have harg : P.argument Q.inverseSlot x =
        flagShiftFrom (fastExtension D) 0 (P.exponent Q.inverseSlot) x *
          P.factor Q.inverseSlot (complexOrdinaryPart x) := rfl
    rw [harg, hexp]
    have hshift := poleSweep_shift_ofReal g TC κ ν hν hT hm hu (F.coefficient g.ratioNode)
    have hfac : P.factor Q.inverseSlot (complexOrdinaryPart x) =
        (Real.exp (-T.path.referenceBackground u g.ratioNode) : ℂ) := by
      have hf : P.factor Q.inverseSlot =
          smallSlotFactor g (fastChartData A) ν
            ((fastSlotEquiv g).symm Q.inverseSlot).1 := rfl
      rw [hf, hkind, hord0]
      simp only [smallSlotFactor, fastSlotFactor]
      rw [poleSweep_background_ofReal g TC κ hT hm hu g.ratioNode, ← Complex.ofReal_neg,
        ← Complex.ofReal_exp]
    rw [hshift, hfac, ← Complex.ofReal_mul, ← Real.exp_add]
    have hsum : -(∑ l, F.coefficient g.ratioNode l * Real.exp (T.path.referenceLog l u)) +
        -T.path.referenceBackground u g.ratioNode = -T.path.referenceLog g.ratioNode u := by
      rw [← neg_add, hdep]
    rw [hsum, Real.exp_neg, Complex.ofReal_inv]
    rw [poleSweep_scale_ofReal g TC κ hT hm hu g.ratioNode]
  have hformula : Q.value y =
      flagScales (fastExtension D) x g.ratioNode *
        (Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
          (1 + ∑ t, Q.denominator t y.2 * y.1 t)) := by
    change Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
        (y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t)) = _
    rw [hcoord, hinvArg]
    field_simp [hargNe]
  have hNim := poleSweep_correctionSum_im g TC κ ν hν hT hm hu (0 : Fin 2) j.val
  have hDim := poleSweep_correctionSum_im g TC κ ν hν hT hm hu (1 : Fin 2) j.val
  have hscale := poleSweep_scale_ofReal g TC κ hT hm hu g.ratioNode
  have hunit := realColumn_ratioUnit_pos g hT hm hu
  have hunitSame : g.ratioUnit (fastExtension D) (T.ordinary.value (u : ℂ)) =
      g.ratioUnit ((fastExtension D).restrict κ.radius κ.radius_pos)
        (T.ordinary.value (u : ℂ)) := by
    unfold MixedUnbalancedGeometry.ratioUnit
    simp [FlagChartExtension.restrict]
  rw [hformula, hscale]
  have hU : Q.unit y.2 = g.ratioUnit (fastExtension D) (T.ordinary.value (u : ℂ)) := by
    have hy2 : y.2 = T.ordinary.value (u : ℂ) := by
      simp [y, FlagPresentation.pointAt, hord0]
    simp [Q, fastPoleRatio, hy2]
  rw [hU, hnumForm, hdenForm]
  set N := 1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * y.1 t
  set Dsum := 1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t
  have hNi : N.im = 0 := by
    have hsum : (∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * y.1 t).im = 0 := by
      simpa [y, x] using hNim
    simp only [N, Complex.add_im, Complex.one_im, hsum, zero_add]
  have hDi : Dsum.im = 0 := by
    have hsum : (∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t).im = 0 := by
      simpa [y, x] using hDim
    simp only [Dsum, Complex.add_im, Complex.one_im, hsum, zero_add]
  have hNR := poleSweep_eq_ofReal hNi
  have hDR := poleSweep_eq_ofReal hDi
  have hUi : (g.ratioUnit (fastExtension D) (T.ordinary.value (u : ℂ))).im = 0 := by
    rw [hunitSame]
    exact hunit.1
  have hUR := poleSweep_eq_ofReal hUi
  rw [hNR, hDR, hUR]
  simp only [Complex.ofReal_re, ← Complex.ofReal_div, ← Complex.ofReal_mul]
  ring

/-- The first two derivatives of each ordinary coordinate along the real column are at most `|M|`. -/
private theorem poleSweep_ordinary_coord_jet_le {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W} (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) (i : Fin n) :
    ‖deriv (fun v : ℝ => T.ordinary.value (v : ℂ) i) u‖ ≤ |M| ∧
      ‖deriv (deriv (fun v : ℝ => T.ordinary.value (v : ℂ) i)) u‖ ≤ |M| := by
  have hdom : ∀ v, T.geometry.commonStart < v → (v : ℂ) ∈ T.ordinary.domain :=
    fun v hv => (chartControlledTest_realColumn hT hm hv).1
  have hagree : ∀ v, T.geometry.commonStart < v →
      T.ordinary.value (v : ℂ) i = (T.ordinary.real_reference v i : ℂ) :=
    fun v hv => congrFun (T.ordinary.real_agreement v (hdom v hv)) i
  have hev : (fun v : ℝ => T.ordinary.value (v : ℂ) i) =ᶠ[𝓝 u]
      (fun v : ℝ => (T.ordinary.real_reference v i : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact hagree v hv
  have hev' : deriv (fun v : ℝ => T.ordinary.value (v : ℂ) i) =ᶠ[𝓝 u]
      deriv (fun v : ℝ => (T.ordinary.real_reference v i : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    have hevv : (fun w : ℝ => T.ordinary.value (w : ℂ) i) =ᶠ[𝓝 v]
        (fun w : ℝ => (T.ordinary.real_reference w i : ℂ)) := by
      filter_upwards [Ioi_mem_nhds hv] with w hw
      exact hagree w hw
    exact hevv.deriv_eq
  have hjet1 := hT.2.2.2.1 i 1 (by decide) (by decide) u hu (hdom u hu)
  have hjet2 := hT.2.2.2.1 i 2 (by decide) (by decide) u hu (hdom u hu)
  refine ⟨?_, ?_⟩
  · rw [hev.deriv_eq]
    simpa [realJet] using hjet1.trans (le_abs_self M)
  · rw [hev'.deriv_eq]
    simpa [realJet] using hjet2.trans (le_abs_self M)

/-- Cauchy bounds for the first two derivatives of an affine slice of a holomorphic function. -/
private theorem poleSweep_affine_slice_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {w v : E} {R B : ℝ} (hR : 0 < R) (hg : AnalyticOnNhd ℂ g (Metric.ball w (2 * R)))
    (hB : ∀ z ∈ Metric.ball w (2 * R), ‖g z‖ ≤ B) {M : ℝ} (hv : ‖v‖ ≤ |M|) :
    ‖deriv (fun t : ℂ => g (w + t • v)) 0‖ ≤ |B| / (R / (|M| + 1)) ∧
      ‖deriv (deriv (fun t : ℂ => g (w + t • v))) 0‖ ≤ 2 * |B| / (R / (|M| + 1)) ^ 2 := by
  let φ : ℂ → ℂ := fun t => g (w + t • v)
  let r := R / (|M| + 1)
  have hr : 0 < r := by positivity
  have hdisk : Metric.closedBall (0 : ℂ) r ⊆ {t | w + t • v ∈ Metric.ball w (2 * R)} := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    rw [Set.mem_setOf, Metric.mem_ball, dist_eq_norm]
    have htv : ‖t • v‖ ≤ R := by
      rw [norm_smul]
      calc ‖t‖ * ‖v‖ ≤ r * (|M| + 1) :=
              mul_le_mul ht (hv.trans (by linarith)) (norm_nonneg v) hr.le
        _ = R := div_mul_cancel₀ _ (by positivity)
    calc
      ‖w + t • v - w‖ = ‖t • v‖ := by simp
      _ ≤ R := htv
      _ < 2 * R := by linarith
  have hdiff : DifferentiableOn ℂ φ (Metric.closedBall 0 r) := by
    intro t ht
    have hmem := hdisk ht
    have hinner : DifferentiableAt ℂ (fun s : ℂ => w + s • v) t := by
      fun_prop
    exact ((hg _ hmem).differentiableAt.comp t hinner).differentiableWithinAt
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖φ z‖ ≤ |B| := by
    intro z hz
    have hz' : z ∈ Metric.closedBall (0 : ℂ) r := Metric.sphere_subset_closedBall hz
    exact (hB _ (hdisk hz')).trans (le_abs_self B)
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 hr
    (hdiff.diffContOnCl_ball subset_rfl) hsphere
  have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr
    (hdiff.diffContOnCl_ball subset_rfl) hsphere
  refine ⟨?_, ?_⟩
  · simpa [φ, iteratedDeriv_one, Nat.factorial] using h1
  · have htwo : iteratedDeriv 2 φ 0 = deriv (deriv φ) 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [← htwo]
    simpa [φ, Nat.factorial] using h2

/-- The complex derivative along a real curve is the complex differential applied to the velocity. -/
private theorem poleSweep_comp_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {γ : ℝ → E} {u : ℝ} (hg : DifferentiableAt ℂ g (γ u))
    (hγ : DifferentiableAt ℝ γ u) :
    deriv (g ∘ γ) u = fderiv ℂ g (γ u) (deriv γ u) := by
  have hcomp := (hg.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hγ.hasDerivAt
  simpa [ContinuousLinearMap.coe_restrictScalars'] using hcomp.deriv

/-- Second derivative of a holomorphic function along a real curve. -/
private theorem poleSweep_comp_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {γ : ℝ → E} {u : ℝ}
    (hg : DifferentiableAt ℂ g (γ u)) (hg1 : DifferentiableAt ℂ (fderiv ℂ g) (γ u))
    (hγ : DifferentiableAt ℝ γ u) (hγ1 : DifferentiableAt ℝ (deriv γ) u)
    (hnear : deriv (g ∘ γ) =ᶠ[𝓝 u] fun t => (fderiv ℂ g (γ t)) (deriv γ t)) :
    deriv (deriv (g ∘ γ)) u =
      (fderiv ℂ (fderiv ℂ g) (γ u) (deriv γ u)) (deriv γ u) +
        (fderiv ℂ g (γ u)) (deriv (deriv γ) u) := by
  let ι := ContinuousLinearMap.restrictScalarsIsometry ℂ E ℂ ℝ ℝ
  have hmap := (hg1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hγ.hasDerivAt
  have hι :=
    (ι.toContinuousLinearMap.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hmap
  have happly := hι.clm_apply hγ1.hasDerivAt
  have hfun : (fun t => (fderiv ℂ g (γ t)) (deriv γ t)) =
      fun t => (ι (fderiv ℂ g (γ t))) (deriv γ t) := by
    funext t
    simp [ι, ContinuousLinearMap.coe_restrictScalarsIsometry,
      ContinuousLinearMap.coe_restrictScalars']
  rw [hnear.deriv_eq]
  have hfun' : deriv (fun t => (fderiv ℂ g (γ t)) (deriv γ t)) u =
      deriv (fun t => (ι (fderiv ℂ g (γ t))) (deriv γ t)) u := by
    congr 1
  rw [hfun']
  simpa [ι, ContinuousLinearMap.coe_restrictScalarsIsometry,
    ContinuousLinearMap.coe_restrictScalars'] using happly.deriv

/-- A holomorphic differential applied to a bounded vector is bounded by the affine-slice Cauchy estimate. -/
private theorem poleSweep_directional_first_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {w a : E} {R B : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (Metric.ball w (2 * R)))
    (hB : ∀ z ∈ Metric.ball w (2 * R), ‖g z‖ ≤ B) {M : ℝ} (ha : ‖a‖ ≤ |M|) :
    ‖(fderiv ℂ g w) a‖ ≤ |B| / (R / (|M| + 1)) := by
  have hslice := (poleSweep_affine_slice_le hR hg hB ha).1
  have hα : DifferentiableAt ℂ (fun z : ℂ => w + z • a) 0 := by fun_prop
  have hα' : deriv (fun z : ℂ => w + z • a) 0 = a := by
    rw [deriv_const_add, deriv_smul_const differentiableAt_id]
    simp
  have hg0 : DifferentiableAt ℂ g w := (hg w (Metric.mem_ball_self (by linarith))).differentiableAt
  have hzero : w + (0 : ℂ) • a = w := by simp [zero_smul]
  have hcomp := fderiv_comp_deriv_of_eq (x := (0 : ℂ)) (y := w) hg0 hα hzero.symm
  rw [hα', hzero] at hcomp
  rw [← hcomp]
  simpa [Function.comp_def] using hslice

/-- The second complex derivative in a bounded direction is the second derivative of the affine slice. -/
private theorem poleSweep_directional_second_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {w v : E} {R B : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (Metric.ball w (2 * R)))
    (hB : ∀ z ∈ Metric.ball w (2 * R), ‖g z‖ ≤ B) {M : ℝ} (hv : ‖v‖ ≤ |M|) :
    ‖(fderiv ℂ (fderiv ℂ g) w v) v‖ ≤ 2 * |B| / (R / (|M| + 1)) ^ 2 := by
  let β : ℂ → E := fun z => w + z • v
  let φ : ℂ → ℂ := g ∘ β
  have hβderiv : deriv β = fun _ => v := by
    funext z
    have hpt : deriv (fun t : ℂ => w + t • v) z = v := by
      rw [deriv_const_add, deriv_smul_const differentiableAt_id]
      simp
    simpa [β] using hpt
  have hβ0 : β 0 = w := by simp [β, zero_smul]
  have hslice := (poleSweep_affine_slice_le hR hg hB hv).2
  have hnear : deriv φ =ᶠ[𝓝 (0 : ℂ)] fun z => (fderiv ℂ g (β z)) (deriv β z) := by
    have hcont : ContinuousAt β 0 := by unfold β; fun_prop
    have hw : β 0 ∈ Metric.ball w (2 * R) := by rw [hβ0]; exact Metric.mem_ball_self (by positivity)
    filter_upwards [hcont.eventually_mem (Metric.isOpen_ball.mem_nhds hw)] with z hmem
    have hβz : DifferentiableAt ℂ β z := by
      simp only [β]
      fun_prop
    exact fderiv_comp_deriv z ((hg _ hmem).differentiableAt) hβz
  have hg1 : DifferentiableAt ℂ (fderiv ℂ g) w := by
    have hmem : w ∈ Metric.ball w (2 * R) := Metric.mem_ball_self (by linarith)
    have hcd : ContDiffAt ℂ 2 g w := (hg _ hmem).contDiffAt
    exact (hcd.fderiv_right_succ).differentiableAt one_ne_zero
  have hβdiff : DifferentiableAt ℂ β 0 := by
    simp only [β]
    fun_prop
  have hL :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hg1.hasFDerivAt hβdiff.hasDerivAt hβ0.symm
  have happly := hL.clm_apply (hasDerivAt_const (0 : ℂ) (deriv β 0))
  have hfun : (fun z => (fderiv ℂ g (β z)) (deriv β z)) =
      fun z => (fderiv ℂ g (β z)) (deriv β 0) := by
    funext z
    rw [hβderiv]
  have hval : deriv (deriv φ) 0 = (fderiv ℂ (fderiv ℂ g) w v) v := by
    rw [hnear.deriv_eq, hfun]
    have hderivApply := happly.deriv
    rw [hβderiv] at hderivApply ⊢
    simp only [Function.comp_apply, hβ0, ContinuousLinearMap.map_zero, add_zero] at hderivApply ⊢
    exact hderivApply
  have hφfun : φ = fun t => g (w + t • v) := by
    funext t
    rfl
  rw [← hval, hφfun]
  exact hslice

/-- A holomorphic function along a real curve of speed and acceleration at most `|M|` has a second
derivative bounded by the Cauchy constants of its values. -/
private theorem poleSweep_curve_second_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {γ : ℝ → E} {u : ℝ} {R B : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (Metric.ball (γ u) (2 * R)))
    (hB : ∀ z ∈ Metric.ball (γ u) (2 * R), ‖g z‖ ≤ B)
    (hγ : DifferentiableAt ℝ γ u) (hγ1 : DifferentiableAt ℝ (deriv γ) u)
    (hnear : deriv (g ∘ γ) =ᶠ[𝓝 u] fun t => (fderiv ℂ g (γ t)) (deriv γ t))
    (hg1 : DifferentiableAt ℂ (fderiv ℂ g) (γ u))
    {M : ℝ} (hspeed : ‖deriv γ u‖ ≤ |M|) (hacc : ‖deriv (deriv γ) u‖ ≤ |M|) :
    ‖deriv (deriv (g ∘ γ)) u‖ ≤ 2 * |B| / (R / (|M| + 1)) ^ 2 + |B| / (R / (|M| + 1)) := by
  have hsec := poleSweep_comp_second
    ((hg _ (Metric.mem_ball_self (by linarith))).differentiableAt) hg1 hγ hγ1 hnear
  have hdir := poleSweep_directional_second_le hR hg hB hspeed
  have hlin := poleSweep_directional_first_le hR hg hB hacc
  rw [hsec]
  exact (norm_add_le _ _).trans (add_le_add hdir hlin)

/-- The ordinary velocity and acceleration along the real column are at most `|M|` in sup norm. -/
private theorem poleSweep_ordinary_speed_le {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W} (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) :
    ‖deriv (fun v : ℝ => T.ordinary.value (v : ℂ)) u‖ ≤ |M| ∧
      ‖deriv (deriv (fun v : ℝ => T.ordinary.value (v : ℂ))) u‖ ≤ |M| := by
  have hdom : ∀ v, T.geometry.commonStart < v → (v : ℂ) ∈ T.ordinary.domain :=
    fun v hv => (chartControlledTest_realColumn hT hm hv).1
  have hdiff (v : ℝ) (hv : T.geometry.commonStart < v) (i : Fin n) :
      DifferentiableAt ℝ (fun w : ℝ => T.ordinary.value (w : ℂ) i) v := by
    have hval : AnalyticAt ℂ T.ordinary.value (v : ℂ) :=
      T.ordinary.holomorphic _ (hdom v hv)
    have hcoord : AnalyticAt ℂ (fun z => T.ordinary.value z i) (v : ℂ) := by
      simpa [Function.comp_def] using
        ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt _).comp hval
    have hreal : AnalyticAt ℝ (fun w : ℝ => T.ordinary.value (w : ℂ) i) v := by
      simpa [Function.comp_def] using
        (hcoord.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt v)
    exact hreal.differentiableAt
  have hfirst : deriv (fun v : ℝ => T.ordinary.value (v : ℂ)) u =
      fun i => deriv (fun w : ℝ => T.ordinary.value (w : ℂ) i) u := by
    rw [deriv_pi (fun i => hdiff u hu i)]
  have hfirstFun : deriv (fun v : ℝ => T.ordinary.value (v : ℂ)) =ᶠ[𝓝 u]
      fun v => fun i => deriv (fun w : ℝ => T.ordinary.value (w : ℂ) i) v := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [deriv_pi (fun i => hdiff v hv i)]
  refine ⟨?_, ?_⟩
  · rw [hfirst, pi_norm_le_iff_of_nonneg (abs_nonneg M)]
    intro i
    exact (poleSweep_ordinary_coord_jet_le hT hm hu i).1
  · have hderDiff (v : ℝ) (hv : T.geometry.commonStart < v) (i : Fin n) :
        DifferentiableAt ℝ (deriv (fun w : ℝ => T.ordinary.value (w : ℂ) i)) v := by
      have hval : AnalyticAt ℂ T.ordinary.value (v : ℂ) :=
        T.ordinary.holomorphic _ (hdom v hv)
      have hcoord : AnalyticAt ℂ (fun z => T.ordinary.value z i) (v : ℂ) := by
        simpa [Function.comp_def] using
          ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt _).comp hval
      have hreal : AnalyticAt ℝ (fun w : ℝ => T.ordinary.value (w : ℂ) i) v := by
        simpa [Function.comp_def] using
          (hcoord.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt v)
      exact hreal.deriv.differentiableAt
    rw [hfirstFun.deriv_eq, deriv_pi (fun i => hderDiff u hu i)]
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg M)]
    intro i
    exact (poleSweep_ordinary_coord_jet_le hT hm hu i).2

/-- Each ordinary coordinate is real-analytic along the real column after the common start. -/
private theorem poleSweep_ordinary_coord_analytic {E : FlagChartExtension D}
    {box : Set (ComplexSpace n)} {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ}
    {εm : VanishingModulus} {T : PacketTest F n b W}
    (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {v : ℝ}
    (hv : T.geometry.commonStart < v) (i : Fin n) :
    AnalyticAt ℝ (fun w : ℝ => T.ordinary.value (w : ℂ) i) v := by
  have hdom : (v : ℂ) ∈ T.ordinary.domain := (chartControlledTest_realColumn hT hm hv).1
  have hval : AnalyticAt ℂ T.ordinary.value (v : ℂ) := T.ordinary.holomorphic _ hdom
  have hcoord : AnalyticAt ℂ (fun z => T.ordinary.value z i) (v : ℂ) := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt _).comp hval
  simpa [Function.comp_def] using
    (hcoord.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt v)

/-- A box point on the real column keeps a ball of radius `κ.radius / 2` inside the restricted chart,
where every background is bounded by `|κ.backgroundBound|`. -/
private theorem poleSweep_column_margin {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g TC)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) :
    Metric.ball (T.ordinary.value (u : ℂ)) (κ.radius / 2) ⊆
        ((fastExtension D).restrict κ.radius κ.radius_pos).domain ∧
      ∀ z ∈ Metric.ball (T.ordinary.value (u : ℂ)) (κ.radius / 2), ∀ l : Fin m,
        ‖(fastExtension D).background z l‖ ≤ |κ.backgroundBound| := by
  set w : ComplexSpace n := T.ordinary.value (u : ℂ)
  have hw : w ∈ Metric.ball (fun j => (b j : ℂ)) (κ.radius / 2) :=
    κ.box_inner (chartControlledTest_realColumn hT hm hu).2.1
  refine ⟨?_, ?_⟩
  · intro z hz
    have hzw : dist z w < κ.radius / 2 := Metric.mem_ball.mp hz
    have hwc : dist w (fun j => (b j : ℂ)) < κ.radius / 2 := Metric.mem_ball.mp hw
    have hdist : dist z (fun j => (b j : ℂ)) < κ.radius := by
      have hsum : dist z w + dist w (fun j => (b j : ℂ)) < κ.radius / 2 + κ.radius / 2 :=
        add_lt_add hzw hwc
      have htri := dist_triangle z w (fun j => (b j : ℂ))
      have : κ.radius / 2 + κ.radius / 2 = κ.radius := by ring
      exact lt_of_le_of_lt htri (by simpa [this] using hsum)
    have hwide : z ∈ Metric.ball (fun j => (b j : ℂ)) (4 * κ.radius) := by
      rw [Metric.mem_ball]
      exact lt_trans hdist (by linarith [κ.radius_pos])
    refine ⟨(κ.ball_inside hwide).1.1.1, ?_⟩
    rw [Metric.mem_ball]
    simpa [show complexify b = fun j => (b j : ℂ) from by funext j; rfl] using hdist
  · intro z hz l
    have hzw : dist z w < κ.radius / 2 := Metric.mem_ball.mp hz
    have hwc : dist w (fun j => (b j : ℂ)) < κ.radius / 2 := Metric.mem_ball.mp hw
    have hdist : dist z (fun j => (b j : ℂ)) < κ.radius := by
      have hsum : dist z w + dist w (fun j => (b j : ℂ)) < κ.radius / 2 + κ.radius / 2 :=
        add_lt_add hzw hwc
      have htri := dist_triangle z w (fun j => (b j : ℂ))
      have : κ.radius / 2 + κ.radius / 2 = κ.radius := by ring
      exact lt_of_le_of_lt htri (by simpa [this] using hsum)
    have hclosed : z ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius) := by
      rw [Metric.mem_closedBall]
      exact le_of_lt (lt_of_lt_of_le hdist (by linarith [κ.radius_pos]))
    exact (κ.ball_background z hclosed l).trans (le_abs_self _)

/-- With bounded ordinary velocity and acceleration, a chart background along the real column has a second
derivative bounded by Cauchy's estimate on the inner chart ball. -/
private theorem poleSweep_background_second_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g TC)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (hε : εm.value u ≤ 1) (l : Fin m) :
    DifferentiableAt ℝ (deriv (fun v => T.path.referenceBackground v l)) u ∧
      |deriv (deriv (fun v => T.path.referenceBackground v l)) u| ≤
        2 * |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) ^ 2 + |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) := by
  let R : ℝ := κ.radius / 4
  have hR : 0 < R := by
    dsimp [R]
    exact div_pos κ.radius_pos (by norm_num)
  let γ : ℝ → ComplexSpace n := fun v => T.ordinary.value (v : ℂ)
  let gC : ComplexSpace n → ℂ := fun w => (fastExtension D).background w l
  let B : ℝ → ℝ := fun v => T.path.referenceBackground v l
  have htwo : 2 * R = κ.radius / 2 := by
    dsimp [R]
    ring
  have hmargin := poleSweep_column_margin g TC κ hT hm hu
  have hsub : Metric.ball (γ u) (2 * R) ⊆
      ((fastExtension D).restrict κ.radius κ.radius_pos).domain := by
    rw [htwo, show γ u = T.ordinary.value (u : ℂ) from rfl]
    exact hmargin.1
  have hg : AnalyticOnNhd ℂ gC (Metric.ball (γ u) (2 * R)) := by
    have hmono :=
      (((fastExtension D).restrict κ.radius κ.radius_pos).background_analytic l).mono hsub
    simpa [gC, FlagChartExtension.restrict] using hmono
  have hBnd : ∀ z ∈ Metric.ball (γ u) (2 * R), ‖gC z‖ ≤ |κ.backgroundBound| := by
    intro z hz
    have hz' : z ∈ Metric.ball (T.ordinary.value (u : ℂ)) (κ.radius / 2) := by
      rw [htwo, show γ u = T.ordinary.value (u : ℂ) from rfl] at hz
      exact hz
    simpa [gC] using hmargin.2 z hz' l
  have hcoord (v : ℝ) (hv : T.geometry.commonStart < v) (i : Fin n) :
      AnalyticAt ℝ (fun w : ℝ => T.ordinary.value (w : ℂ) i) v :=
    poleSweep_ordinary_coord_analytic hT hm hv i
  have hγ : DifferentiableAt ℝ γ u := by
    rw [differentiableAt_pi]
    intro i
    simpa [γ] using (hcoord u hu i).differentiableAt
  have hγderiv : deriv γ =ᶠ[𝓝 u]
      fun v => fun i => deriv (fun w : ℝ => T.ordinary.value (w : ℂ) i) v := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    have hpi : deriv (fun w : ℝ => T.ordinary.value (w : ℂ)) v =
        fun i => deriv (fun w : ℝ => T.ordinary.value (w : ℂ) i) v := by
      rw [deriv_pi (fun i => (hcoord v hv i).differentiableAt)]
    simpa [γ] using hpi
  have hγ1 : DifferentiableAt ℝ (deriv γ) u := by
    rw [hγderiv.differentiableAt_iff]
    exact differentiableAt_pi.mpr fun i => (hcoord u hu i).deriv.differentiableAt
  have hspeed := poleSweep_ordinary_speed_le hT hm hu
  have hvel : ‖deriv γ u‖ ≤ |M| := by simpa [γ] using hspeed.1
  have hacc : ‖deriv (deriv γ) u‖ ≤ |M| := by simpa [γ] using hspeed.2
  have hnear : deriv (gC ∘ γ) =ᶠ[𝓝 u]
      fun t => (fderiv ℂ gC (γ t)) (deriv γ t) := by
    filter_upwards [Ioi_mem_nhds hu,
      hγ.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (γ u) (mul_pos (by norm_num : (0 : ℝ) < 2) hR))]
      with t ht htin
    have hγt : DifferentiableAt ℝ γ t := by
      rw [differentiableAt_pi]
      intro i
      simpa [γ] using (hcoord t ht i).differentiableAt
    exact poleSweep_comp_deriv ((hg _ htin).differentiableAt) hγt
  have hg1 : DifferentiableAt ℂ (fderiv ℂ gC) (γ u) := by
    have hcd : ContDiffAt ℂ 2 gC (γ u) :=
      (hg _ (Metric.mem_ball_self (mul_pos (by norm_num : (0 : ℝ) < 2) hR))).contDiffAt
    exact (hcd.fderiv_right_succ).differentiableAt one_ne_zero
  have hcurve := poleSweep_curve_second_le hR hg hBnd hγ hγ1 hnear hg1 hvel hacc
  have hopenBall : Metric.ball (γ u) (2 * R) ∈ 𝓝 (γ u) :=
    Metric.ball_mem_nhds _ (mul_pos (by norm_num : (0 : ℝ) < 2) hR)
  have hlocal : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ B v ∧
      deriv (fun t : ℝ => (B t : ℂ)) v = Complex.ofReal (deriv B v) := by
    filter_upwards [Ioi_mem_nhds hu, hγ.continuousAt.preimage_mem_nhds hopenBall] with v hv hvball
    have hγv : DifferentiableAt ℝ γ v := by
      rw [differentiableAt_pi]
      intro i
      simpa [γ] using (hcoord v hv i).differentiableAt
    have hgv : DifferentiableAt ℝ (gC ∘ γ) v := by
      have hgR : DifferentiableAt ℝ gC (γ v) :=
        ((hg _ hvball).differentiableAt).restrictScalars ℝ
      have hfun : DifferentiableAt ℝ (fun t => gC (γ t)) v :=
        DifferentiableAt.fun_comp' (x := v) hgR hγv
      simpa [Function.comp_def] using hfun
    have hBeq : (fun t => (B t : ℂ)) =ᶠ[𝓝 v] gC ∘ γ := by
      filter_upwards [Ioi_mem_nhds hv] with t ht
      symm
      simpa [gC, γ, B] using poleSweep_background_ofReal g TC κ hT hm ht l
    have hBC : DifferentiableAt ℝ (fun t => (B t : ℂ)) v :=
      (hBeq.differentiableAt_iff).mpr hgv
    have hBdiff : DifferentiableAt ℝ B v := by
      have hre := Complex.differentiable_re.differentiableAt.comp v hBC
      simpa [B, Function.comp_def, Complex.ofReal_re] using hre
    exact ⟨hBdiff, hBdiff.hasDerivAt.ofReal_comp.deriv⟩
  have hderivCast : deriv (fun t : ℝ => (B t : ℂ)) =ᶠ[𝓝 u] fun v => Complex.ofReal (deriv B v) := by
    filter_upwards [hlocal] with v hv
    exact hv.2
  have hfirst : deriv (gC ∘ γ) =ᶠ[𝓝 u] fun v => Complex.ofReal (deriv B v) := by
    have hderivFun : deriv (gC ∘ γ) =ᶠ[𝓝 u] deriv (fun t : ℝ => (B t : ℂ)) := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      have hevv : gC ∘ γ =ᶠ[𝓝 v] fun t => (B t : ℂ) := by
        filter_upwards [Ioi_mem_nhds hv] with t ht
        simpa [gC, γ, B] using poleSweep_background_ofReal g TC κ hT hm ht l
      exact hevv.deriv_eq
    exact hderivFun.trans hderivCast
  have hγan : AnalyticAt ℝ γ u := by
    refine AnalyticAt.pi ?_
    intro i
    simpa [γ] using hcoord u hu i
  have hgCan : AnalyticAt ℝ gC (γ u) :=
    (hg _ (Metric.mem_ball_self (mul_pos (by norm_num : (0 : ℝ) < 2) hR))).restrictScalars (𝕜 := ℝ)
  have hcompAn : AnalyticAt ℝ (gC ∘ γ) u := hgCan.comp hγan
  have hderivDiff : DifferentiableAt ℝ (deriv (gC ∘ γ)) u :=
    hcompAn.deriv.differentiableAt
  have hB1C : DifferentiableAt ℝ (fun v => Complex.ofReal (deriv B v)) u :=
    (hfirst.symm.differentiableAt_iff).mpr hderivDiff
  have hB1 : DifferentiableAt ℝ (deriv B) u := by
    have hre := Complex.differentiable_re.differentiableAt.comp u hB1C
    simpa [Function.comp_def, Complex.ofReal_re] using hre
  have hcomplex : deriv (deriv (gC ∘ γ)) u = Complex.ofReal (deriv (deriv B) u) := by
    exact hfirst.deriv_eq.trans hB1.hasDerivAt.ofReal_comp.deriv
  have hnorm : ‖Complex.ofReal (deriv (deriv B) u)‖ ≤
      2 * |κ.backgroundBound| / (R / (|M| + 1)) ^ 2 + |κ.backgroundBound| / (R / (|M| + 1)) := by
    rw [← hcomplex]
    simpa [abs_abs] using hcurve
  rw [Complex.norm_real] at hnorm
  refine ⟨?_, ?_⟩
  · simpa [B] using hB1
  · simpa [B, R] using hnorm

/-- A reference background is differentiable along the real column, and its derivative is the real
derivative of the chart background. -/
private theorem poleSweep_referenceBackground_diff {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g TC)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (l : Fin m) :
    DifferentiableAt ℝ (fun v => T.path.referenceBackground v l) u ∧
      deriv (fun v : ℝ => (T.path.referenceBackground v l : ℂ)) u =
        Complex.ofReal (deriv (fun v => T.path.referenceBackground v l) u) := by
  let γ : ℝ → ComplexSpace n := fun v => T.ordinary.value (v : ℂ)
  let gC : ComplexSpace n → ℂ := fun w => (fastExtension D).background w l
  let B : ℝ → ℝ := fun v => T.path.referenceBackground v l
  have hmargin := poleSweep_column_margin g TC κ hT hm hu
  have hmem : γ u ∈ Metric.ball (T.ordinary.value (u : ℂ)) (κ.radius / 2) := by
    have hpos : (0 : ℝ) < κ.radius / 2 := div_pos κ.radius_pos (by norm_num)
    have : γ u ∈ Metric.ball (γ u) (κ.radius / 2) := Metric.mem_ball_self hpos
    simpa [γ] using this
  have hg : AnalyticAt ℂ gC (γ u) := by
    have han :=
      (((fastExtension D).restrict κ.radius κ.radius_pos).background_analytic l)
        (γ u) (hmargin.1 (by simpa [γ] using hmem))
    simpa [gC, γ, FlagChartExtension.restrict] using han
  have hγan : AnalyticAt ℝ γ u := by
    refine AnalyticAt.pi ?_
    intro i
    simpa [γ] using poleSweep_ordinary_coord_analytic hT hm hu i
  have hcomp : AnalyticAt ℝ (gC ∘ γ) u := (hg.restrictScalars (𝕜 := ℝ)).comp hγan
  have hBeq : (fun v : ℝ => (B v : ℂ)) =ᶠ[𝓝 u] gC ∘ γ := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    symm
    simpa [gC, γ, B] using poleSweep_background_ofReal g TC κ hT hm hv l
  have hBC : DifferentiableAt ℝ (fun v : ℝ => (B v : ℂ)) u :=
    (hBeq.differentiableAt_iff).mpr hcomp.differentiableAt
  have hB : DifferentiableAt ℝ B u := by
    have hre := Complex.differentiable_re.differentiableAt.comp u hBC
    simpa [B, Function.comp_def, Complex.ofReal_re] using hre
  refine ⟨?_, ?_⟩
  · simpa [B] using hB
  · simpa [B] using hB.hasDerivAt.ofReal_comp.deriv

/-- The logarithm of the ratio unit, along the real column, is the reference-background phase
`B_lead(1) - B_lead(0) - B_ratio`. Its first derivative is at most `3M`, and its second derivative
is at most three Cauchy constants for bounded ordinary velocity and acceleration. -/
private theorem poleSweep_unitPhase_jet_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g TC)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (hε : εm.value u ≤ 1) :
    let φ : ℝ → ℝ := fun v =>
      T.path.referenceBackground v (g.leadingNode 0) -
        T.path.referenceBackground v (g.leadingNode 1) -
        T.path.referenceBackground v g.ratioNode
    |deriv φ u| ≤ 3 * M ∧
      |deriv (deriv φ) u| ≤
        3 * (2 * |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) ^ 2 + |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1))) := by
  intro φ
  let A : ℝ → ℝ := fun v => T.path.referenceBackground v (g.leadingNode 0)
  let B0 : ℝ → ℝ := fun v => T.path.referenceBackground v (g.leadingNode 1)
  let Br : ℝ → ℝ := fun v => T.path.referenceBackground v g.ratioNode
  have hφfun : φ = fun v => A v - B0 v - Br v := by
    funext v
    rfl
  have hnear : deriv φ =ᶠ[𝓝 u] fun v => deriv A v - deriv B0 v - deriv Br v := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    have hA := (poleSweep_referenceBackground_diff g TC κ hT hm hv (g.leadingNode 0)).1
    have hB := (poleSweep_referenceBackground_diff g TC κ hT hm hv (g.leadingNode 1)).1
    have hR := (poleSweep_referenceBackground_diff g TC κ hT hm hv g.ratioNode).1
    have hderiv := ((hA.hasDerivAt.sub hB.hasDerivAt).sub hR.hasDerivAt).deriv
    have hfun : (fun t => A t - B0 t - Br t) = (A - B0) - Br := by
      funext t
      rfl
    rw [hφfun, hfun]
    simpa [A, B0, Br] using hderiv
  have hA' := hT.2.2.2.2.1 (g.leadingNode 0) u hu
  have hB' := hT.2.2.2.2.1 (g.leadingNode 1) u hu
  have hR' := hT.2.2.2.2.1 g.ratioNode u hu
  have hM : 0 ≤ M := (abs_nonneg _).trans hA'
  have hfirst : |deriv φ u| ≤ 3 * M := by
    have hident : deriv φ u = deriv A u - deriv B0 u - deriv Br u := by
      have hval := hnear.self_of_nhds
      simpa using hval
    rw [hident]
    have habs : |deriv A u - deriv B0 u - deriv Br u| ≤
        |deriv A u| + |deriv B0 u| + |deriv Br u| := by
      calc |deriv A u - deriv B0 u - deriv Br u|
          ≤ |deriv A u - deriv B0 u| + |deriv Br u| := abs_sub _ _
        _ ≤ |deriv A u| + |deriv B0 u| + |deriv Br u| := by
            gcongr
            exact abs_sub _ _
    have hA0 : |deriv A u| ≤ M := by simpa [A] using hA'
    have hB0b : |deriv B0 u| ≤ M := by simpa [B0] using hB'
    have hRb : |deriv Br u| ≤ M := by simpa [Br] using hR'
    linarith
  have hA2 := poleSweep_background_second_le g TC κ hT hm hu hε (g.leadingNode 0)
  have hB2 := poleSweep_background_second_le g TC κ hT hm hu hε (g.leadingNode 1)
  have hR2 := poleSweep_background_second_le g TC κ hT hm hu hε g.ratioNode
  have hsecond : |deriv (deriv φ) u| ≤
      3 * (2 * |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) ^ 2 + |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1))) := by
    have hident : deriv (deriv φ) u =
        deriv (deriv A) u - deriv (deriv B0) u - deriv (deriv Br) u := by
      have hstep := hnear.deriv_eq
      have hsub :=
        ((hA2.1.hasDerivAt.sub hB2.1.hasDerivAt).sub hR2.1.hasDerivAt).deriv
      rw [hφfun] at hstep
      have hfun : (fun v => deriv A v - deriv B0 v - deriv Br v) =
          (deriv A - deriv B0) - deriv Br := by
        funext v
        rfl
      have hsub' : deriv (fun v => deriv A v - deriv B0 v - deriv Br v) u =
          deriv (deriv A) u - deriv (deriv B0) u - deriv (deriv Br) u := by
        rw [hfun]
        simpa [A, B0, Br] using hsub
      exact hstep.trans hsub'
    rw [hident]
    have habs : |deriv (deriv A) u - deriv (deriv B0) u - deriv (deriv Br) u| ≤
        |deriv (deriv A) u| + |deriv (deriv B0) u| + |deriv (deriv Br) u| := by
      calc |deriv (deriv A) u - deriv (deriv B0) u - deriv (deriv Br) u|
          ≤ |deriv (deriv A) u - deriv (deriv B0) u| + |deriv (deriv Br) u| := abs_sub _ _
        _ ≤ |deriv (deriv A) u| + |deriv (deriv B0) u| + |deriv (deriv Br) u| := by
            gcongr
            exact abs_sub _ _
    have hA0 : |deriv (deriv A) u| ≤
        2 * |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) ^ 2 + |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) := by
      simpa [A] using hA2.2
    have hB0b : |deriv (deriv B0) u| ≤
        2 * |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) ^ 2 + |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) := by
      simpa [B0] using hB2.2
    have hRb : |deriv (deriv Br) u| ≤
        2 * |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) ^ 2 + |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) := by
      simpa [Br] using hR2.2
    linarith
  exact ⟨hfirst, hsecond⟩

/-- On the real column the ratio unit is the positive real `c exp(B_lead(1) - B_lead(0) - B_ratio)`. -/
private theorem poleSweep_unit_re_eq {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g TC)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) :
    (g.ratioUnit (fastExtension D) (T.ordinary.value (u : ℂ))).re =
      (g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp
        (T.path.referenceBackground u (g.leadingNode 0) -
          T.path.referenceBackground u (g.leadingNode 1) -
          T.path.referenceBackground u g.ratioNode) := by
  set c : ℝ := g.leadingCoeff 0 / g.leadingCoeff 1
  have hB (l : Fin m) := poleSweep_background_ofReal g TC κ hT hm hu l
  unfold MixedUnbalancedGeometry.ratioUnit
  rw [show otherMixedClock (0 : Fin 2) = 1 by simp [otherMixedClock]]
  rw [hB (g.leadingNode 0), hB (g.leadingNode 1), hB g.ratioNode]
  have hdiff : ((T.path.referenceBackground u (g.leadingNode 0) -
      T.path.referenceBackground u (g.leadingNode 1) -
      T.path.referenceBackground u g.ratioNode : ℝ) : ℂ) =
      (T.path.referenceBackground u (g.leadingNode 0) : ℂ) -
      (T.path.referenceBackground u (g.leadingNode 1) : ℂ) -
      (T.path.referenceBackground u g.ratioNode : ℂ) := by
    simp [Complex.ofReal_sub]
  rw [← hdiff, ← Complex.ofReal_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, c]

/-- A real shift is at most the exponential of the negative of any lower bound of its exponent sum. -/
private theorem poleSweep_shift_norm_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g TC)
    (ν : ℝ) (hν : 0 ≤ ν) {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (νrow : Space m) {σ : ℝ}
    (hsum : σ ≤ ∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l u)) :
    ‖flagShiftFrom (fastExtension D) 0 νrow (T.input (u : ℂ))‖ ≤ Real.exp (-σ) := by
  rw [poleSweep_shift_ofReal g TC κ ν hν hT hm hu νrow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (neg_le_neg hsum)

/-- After a uniform gap past its first index, a positive lex shift is at most the exponential of
half its leading term. -/
private theorem poleSweep_lexShift_norm_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g TC)
    (ν : ℝ) (hν : 0 ≤ ν) {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (νrow : Space m)
    (hpos : 0 < exponentOfCoordinates m νrow) {G : ℝ}
    (hgap : ∀ l : Fin m, flagFirstIndex νrow < l.val →
      G ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u -
        T.path.referenceLog l u)
    (htail : Real.exp (-G) * (∑ l : Fin m, if flagFirstIndex νrow < l.val then |νrow l| else 0) ≤
      νrow ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ / 2) :
    ‖flagShiftFrom (fastExtension D) 0 νrow (T.input (u : ℂ))‖ ≤
      Real.exp (-(νrow ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ / 2) *
        Real.exp (T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u)) := by
  have hf : flagFirstIndex νrow < m := flagFirstIndex_lt_of_pos hpos
  let f : Fin m := ⟨flagFirstIndex νrow, hf⟩
  have hposf : 0 < νrow f := flagFirstIndex_pos hpos
  have hzero : ∀ l : Fin m, l < f → νrow l = 0 := by
    intro l hl
    exact flagFirstIndex_zero_of_lt l.isLt (by simpa [f, Fin.lt_def] using hl)
  have hsum := poleSweep_shiftSum_lower (ν := νrow) (f := f) hposf hzero htail
    (ρ := fun l => T.path.referenceLog l u)
    (fun l hl => hgap l (by simpa [f, Fin.lt_def] using hl))
  simpa [f, neg_mul] using poleSweep_shift_norm_le g TC κ ν hν hT hm hu νrow hsum

/-- A reference rate is at most the logarithmic majorant of any larger logarithm. -/
private theorem poleSweep_rate_by_larger_log {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W} (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) (i : Fin m) {ρ : ℝ}
    (hρ : T.path.referenceLog i u ≤ ρ) (h1 : 1 < T.path.referenceLog i u) :
    T.path.rate i u ≤ M * ρ * (1 + Real.log ρ) ^ pw := by
  obtain ⟨_, hrate⟩ := poleSweep_rate_le hT hm hu i
  have hconst : T.geometry.constant ≤ M := hT.2.2.2.2.2.2.2.1
  have hpoly : T.geometry.polylogPower ≤ pw := hT.2.2.2.2.2.2.2.2.2.1
  have hρi : 0 < T.path.referenceLog i u := by linarith
  have hρbig : 1 < ρ := lt_of_lt_of_le h1 hρ
  have hlogle : Real.log (T.path.referenceLog i u) ≤ Real.log ρ := Real.log_le_log hρi hρ
  have hbase0 : 0 ≤ 1 + Real.log (T.path.referenceLog i u) := by
    have hlog : 0 < Real.log (T.path.referenceLog i u) := Real.log_pos h1
    linarith
  have hbase1 : 1 ≤ 1 + Real.log ρ := by
    have hlog : 0 < Real.log ρ := Real.log_pos hρbig
    linarith
  have hpow : (1 + Real.log (T.path.referenceLog i u)) ^ T.geometry.polylogPower ≤
      (1 + Real.log ρ) ^ pw := by
    have hleft : (1 + Real.log (T.path.referenceLog i u)) ^ T.geometry.polylogPower ≤
        (1 + Real.log ρ) ^ T.geometry.polylogPower :=
      pow_le_pow_left₀ hbase0 (by linarith) _
    have hright : (1 + Real.log ρ) ^ T.geometry.polylogPower ≤ (1 + Real.log ρ) ^ pw :=
      pow_le_pow_right₀ hbase1 hpoly
    exact hleft.trans hright
  have hM0 : 0 ≤ M := (lt_of_lt_of_le T.geometry.constant_positive hconst).le
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρbig.le
  have hpow0 : 0 ≤ (1 + Real.log (T.path.referenceLog i u)) ^ T.geometry.polylogPower :=
    pow_nonneg hbase0 _
  have hstep1 : T.geometry.constant * T.path.referenceLog i u *
      (1 + Real.log (T.path.referenceLog i u)) ^ T.geometry.polylogPower ≤
      M * T.path.referenceLog i u *
        (1 + Real.log (T.path.referenceLog i u)) ^ T.geometry.polylogPower := by
    have hmul : T.geometry.constant * T.path.referenceLog i u ≤ M * T.path.referenceLog i u :=
      mul_le_mul_of_nonneg_right hconst hρi.le
    exact mul_le_mul_of_nonneg_right hmul hpow0
  have hstep2 : M * T.path.referenceLog i u *
      (1 + Real.log (T.path.referenceLog i u)) ^ T.geometry.polylogPower ≤
      M * ρ * (1 + Real.log (T.path.referenceLog i u)) ^ T.geometry.polylogPower := by
    have hmul : M * T.path.referenceLog i u ≤ M * ρ := mul_le_mul_of_nonneg_left hρ hM0
    exact mul_le_mul_of_nonneg_right hmul hpow0
  have hstep3 : M * ρ * (1 + Real.log (T.path.referenceLog i u)) ^ T.geometry.polylogPower ≤
      M * ρ * (1 + Real.log ρ) ^ pw :=
    mul_le_mul_of_nonneg_left hpow (mul_nonneg hM0 hρ0)
  exact hrate.trans (hstep1.trans (hstep2.trans hstep3))

/-- Once the vanishing modulus is at most one, `|Λ' + Λ²| ≤ 2 Λ²`. -/
private theorem poleSweep_rate_accel_le {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W} (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) (i : Fin m) (hε : εm.value u ≤ 1) :
    |deriv (T.path.rate i) u + (T.path.rate i u) ^ 2| ≤ 2 * (T.path.rate i u) ^ 2 := by
  have hsecond := poleSweep_rate_second_le hT hm hu i
  have hsq : 0 ≤ (T.path.rate i u) ^ 2 := sq_nonneg _
  have habs : |deriv (T.path.rate i) u| ≤ (T.path.rate i u) ^ 2 := by
    calc |deriv (T.path.rate i) u|
        ≤ εm.value u * (T.path.rate i u) ^ 2 := hsecond
      _ ≤ 1 * (T.path.rate i u) ^ 2 := mul_le_mul_of_nonneg_right hε hsq
      _ = (T.path.rate i u) ^ 2 := by ring
  calc |deriv (T.path.rate i) u + (T.path.rate i u) ^ 2|
      ≤ |deriv (T.path.rate i) u| + |(T.path.rate i u) ^ 2| := abs_add_le _ _
    _ = |deriv (T.path.rate i) u| + (T.path.rate i u) ^ 2 := by rw [abs_of_nonneg hsq]
    _ ≤ (T.path.rate i u) ^ 2 + (T.path.rate i u) ^ 2 := add_le_add habs le_rfl
    _ = 2 * (T.path.rate i u) ^ 2 := by ring

/-- One shift-summand's speed is at most the leading logarithm's rate majorant. -/
private theorem poleSweep_speed_term_le {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W} (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) (νrow : Space m) {f : Fin m}
    (hzero : ∀ l : Fin m, l < f → νrow l = 0) {G : ℝ} (hG : 0 ≤ G)
    (hgap : ∀ l : Fin m, f < l →
      G ≤ T.path.referenceLog f u - T.path.referenceLog l u) (l : Fin m) :
    |νrow l * T.path.rate l u * Real.exp (T.path.referenceLog l u)| ≤
      |νrow l| * (M * T.path.referenceLog f u *
        (1 + Real.log (T.path.referenceLog f u)) ^ pw) *
        Real.exp (T.path.referenceLog f u) := by
  by_cases hlt : l < f
  · have h0 : νrow l = 0 := hzero l hlt
    simp [h0]
  · have hle : f ≤ l := le_of_not_gt hlt
    have hroom : (T.geometry.room true ⟨0, hm⟩).start < u := by
      rw [T.geometry.common_start]
      exact hu
    have h1l : 1 < T.path.referenceLog l u :=
      T.geometry.reference_positive true ⟨0, hm⟩ l u hroom
    have hρle : T.path.referenceLog l u ≤ T.path.referenceLog f u := by
      rcases lt_or_eq_of_le hle with hgt | heq
      · have hgapl : G ≤ T.path.referenceLog f u - T.path.referenceLog l u := hgap l hgt
        linarith
      · rw [heq.symm]
    have hrate := poleSweep_rate_by_larger_log hT hm hu l hρle h1l
    have hsplit : |νrow l * T.path.rate l u * Real.exp (T.path.referenceLog l u)| =
        |νrow l| * (T.path.rate l u * Real.exp (T.path.referenceLog l u)) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
        abs_of_pos (poleSweep_rate_le hT hm hu l).1]
      ring
    have hexpl : Real.exp (T.path.referenceLog l u) ≤ Real.exp (T.path.referenceLog f u) :=
      Real.exp_le_exp.mpr hρle
    have hconst : T.geometry.constant ≤ M := hT.2.2.2.2.2.2.2.1
    have hM0 : 0 ≤ M := (lt_of_lt_of_le T.geometry.constant_positive hconst).le
    have hρf : 1 < T.path.referenceLog f u := lt_of_lt_of_le h1l hρle
    have hK0 : 0 ≤ M * T.path.referenceLog f u *
        (1 + Real.log (T.path.referenceLog f u)) ^ pw := by
      have hlog0 : 0 ≤ 1 + Real.log (T.path.referenceLog f u) := by
        have hlog : 0 < Real.log (T.path.referenceLog f u) := Real.log_pos hρf
        linarith
      exact mul_nonneg (mul_nonneg hM0 (zero_le_one.trans hρf.le)) (pow_nonneg hlog0 _)
    have hprod : T.path.rate l u * Real.exp (T.path.referenceLog l u) ≤
        (M * T.path.referenceLog f u * (1 + Real.log (T.path.referenceLog f u)) ^ pw) *
          Real.exp (T.path.referenceLog f u) := by
      have hleft :=
        mul_le_mul_of_nonneg_right hrate (Real.exp_pos (T.path.referenceLog l u)).le
      have hright := mul_le_mul_of_nonneg_left hexpl hK0
      exact hleft.trans hright
    calc |νrow l * T.path.rate l u * Real.exp (T.path.referenceLog l u)|
        = |νrow l| * (T.path.rate l u * Real.exp (T.path.referenceLog l u)) := hsplit
      _ ≤ |νrow l| * ((M * T.path.referenceLog f u *
            (1 + Real.log (T.path.referenceLog f u)) ^ pw) *
          Real.exp (T.path.referenceLog f u)) :=
          mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
      _ = |νrow l| * (M * T.path.referenceLog f u *
            (1 + Real.log (T.path.referenceLog f u)) ^ pw) *
          Real.exp (T.path.referenceLog f u) := by ring

/-- One shift-summand's second derivative is at most twice the square of the leading majorant. -/
private theorem poleSweep_accel_term_le {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W} (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) (νrow : Space m) {f : Fin m}
    (hzero : ∀ l : Fin m, l < f → νrow l = 0) {G : ℝ} (hG : 0 ≤ G)
    (hgap : ∀ l : Fin m, f < l →
      G ≤ T.path.referenceLog f u - T.path.referenceLog l u)
    (hε : εm.value u ≤ 1) (l : Fin m) :
    |νrow l * (deriv (T.path.rate l) u + (T.path.rate l u) ^ 2) *
        Real.exp (T.path.referenceLog l u)| ≤
      |νrow l| * (2 * (M * T.path.referenceLog f u *
        (1 + Real.log (T.path.referenceLog f u)) ^ pw) ^ 2) *
        Real.exp (T.path.referenceLog f u) := by
  by_cases hlt : l < f
  · have h0 : νrow l = 0 := hzero l hlt
    simp [h0]
  · have hle : f ≤ l := le_of_not_gt hlt
    have hroom : (T.geometry.room true ⟨0, hm⟩).start < u := by
      rw [T.geometry.common_start]
      exact hu
    have h1l : 1 < T.path.referenceLog l u :=
      T.geometry.reference_positive true ⟨0, hm⟩ l u hroom
    have hρle : T.path.referenceLog l u ≤ T.path.referenceLog f u := by
      rcases lt_or_eq_of_le hle with hgt | heq
      · have hgapl : G ≤ T.path.referenceLog f u - T.path.referenceLog l u := hgap l hgt
        linarith
      · rw [heq.symm]
    have hrate := poleSweep_rate_by_larger_log hT hm hu l hρle h1l
    have hacc := poleSweep_rate_accel_le hT hm hu l hε
    have hsq : (T.path.rate l u) ^ 2 ≤
        (M * T.path.referenceLog f u * (1 + Real.log (T.path.referenceLog f u)) ^ pw) ^ 2 := by
      simpa [pow_two] using
        mul_self_le_mul_self (poleSweep_rate_le hT hm hu l).1.le hrate
    have hsplit : |νrow l * (deriv (T.path.rate l) u + (T.path.rate l u) ^ 2) *
        Real.exp (T.path.referenceLog l u)| =
        |νrow l| * |deriv (T.path.rate l) u + (T.path.rate l u) ^ 2| *
          Real.exp (T.path.referenceLog l u) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
    have hexpl : Real.exp (T.path.referenceLog l u) ≤ Real.exp (T.path.referenceLog f u) :=
      Real.exp_le_exp.mpr hρle
    have h2sq : 2 * (T.path.rate l u) ^ 2 ≤
        2 * (M * T.path.referenceLog f u *
          (1 + Real.log (T.path.referenceLog f u)) ^ pw) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by norm_num)
    have hstep1 : |νrow l| * |deriv (T.path.rate l) u + (T.path.rate l u) ^ 2| *
        Real.exp (T.path.referenceLog l u) ≤
        |νrow l| * (2 * (T.path.rate l u) ^ 2) * Real.exp (T.path.referenceLog l u) := by
      have hinner : |νrow l| * |deriv (T.path.rate l) u + (T.path.rate l u) ^ 2| ≤
          |νrow l| * (2 * (T.path.rate l u) ^ 2) :=
        mul_le_mul_of_nonneg_left hacc (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right hinner (Real.exp_pos _).le
    have hstep2 : |νrow l| * (2 * (T.path.rate l u) ^ 2) * Real.exp (T.path.referenceLog l u) ≤
        |νrow l| * (2 * (M * T.path.referenceLog f u *
          (1 + Real.log (T.path.referenceLog f u)) ^ pw) ^ 2) *
          Real.exp (T.path.referenceLog l u) := by
      have hinner : |νrow l| * (2 * (T.path.rate l u) ^ 2) ≤
          |νrow l| * (2 * (M * T.path.referenceLog f u *
            (1 + Real.log (T.path.referenceLog f u)) ^ pw) ^ 2) :=
        mul_le_mul_of_nonneg_left h2sq (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right hinner (Real.exp_pos _).le
    have hstep3 : |νrow l| * (2 * (M * T.path.referenceLog f u *
          (1 + Real.log (T.path.referenceLog f u)) ^ pw) ^ 2) *
        Real.exp (T.path.referenceLog l u) ≤
        |νrow l| * (2 * (M * T.path.referenceLog f u *
          (1 + Real.log (T.path.referenceLog f u)) ^ pw) ^ 2) *
          Real.exp (T.path.referenceLog f u) :=
      mul_le_mul_of_nonneg_left hexpl (mul_nonneg (abs_nonneg _)
        (mul_nonneg (by norm_num) (sq_nonneg _)))
    exact (le_of_eq hsplit).trans (hstep1.trans (hstep2.trans hstep3))

/-- A nonnegative multiple of an exponential decay absorbs an absolute sum. -/
private theorem poleSweep_abs_sum_exp_le {a ν : Fin m → ℝ} {B σ ρ c : ℝ}
    (hσ : Real.exp (-σ) ≤ Real.exp (-(c * Real.exp ρ)))
    (hterm : ∀ l : Fin m, |a l| ≤ |ν l| * B * Real.exp ρ) :
    |∑ l : Fin m, a l| * Real.exp (-σ) ≤
      (∑ l : Fin m, |ν l|) * B * Real.exp (ρ - c * Real.exp ρ) := by
  have hsumAbs : |∑ l : Fin m, a l| ≤ ∑ l : Fin m, |a l| :=
    Finset.abs_sum_le_sum_abs a Finset.univ
  have hterms : ∑ l : Fin m, |a l| ≤ ∑ l : Fin m, |ν l| * B * Real.exp ρ :=
    Finset.sum_le_sum fun l _ => hterm l
  have hfac : ∑ l : Fin m, |ν l| * B * Real.exp ρ =
      (∑ l : Fin m, |ν l|) * (B * Real.exp ρ) := by
    have hmul : ∀ l ∈ (Finset.univ : Finset (Fin m)),
        |ν l| * B * Real.exp ρ = (B * Real.exp ρ) * |ν l| := by
      intro l _
      ring
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum, mul_comm]
  have hspeed : |∑ l : Fin m, a l| ≤ (∑ l : Fin m, |ν l|) * (B * Real.exp ρ) :=
    hsumAbs.trans (hterms.trans (le_of_eq hfac))
  have hstep : |∑ l : Fin m, a l| * Real.exp (-σ) ≤
      |∑ l : Fin m, a l| * Real.exp (-(c * Real.exp ρ)) :=
    mul_le_mul_of_nonneg_left hσ (abs_nonneg _)
  have hstep2 : |∑ l : Fin m, a l| * Real.exp (-(c * Real.exp ρ)) ≤
      ((∑ l : Fin m, |ν l|) * (B * Real.exp ρ)) * Real.exp (-(c * Real.exp ρ)) :=
    mul_le_mul_of_nonneg_right hspeed (Real.exp_nonneg _)
  have hcomb : Real.exp ρ * Real.exp (-(c * Real.exp ρ)) =
      Real.exp (ρ - c * Real.exp ρ) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  calc |∑ l : Fin m, a l| * Real.exp (-σ)
      ≤ ((∑ l : Fin m, |ν l|) * (B * Real.exp ρ)) * Real.exp (-(c * Real.exp ρ)) :=
        hstep.trans hstep2
    _ = (∑ l : Fin m, |ν l|) * (B * (Real.exp ρ * Real.exp (-(c * Real.exp ρ)))) := by ring
    _ = (∑ l : Fin m, |ν l|) * (B * Real.exp (ρ - c * Real.exp ρ)) := by rw [hcomb]
    _ = (∑ l : Fin m, |ν l|) * B * Real.exp (ρ - c * Real.exp ρ) := by ring

/-- After the leading gap, the shift weight is at most the exponential of half the leading term. -/
private theorem poleSweep_sigma_exp_le {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (νrow : Space m) (hpos : 0 < exponentOfCoordinates m νrow) {G u : ℝ}
    (hgap : ∀ l : Fin m, flagFirstIndex νrow < l.val →
      G ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u -
        T.path.referenceLog l u)
    (htail : Real.exp (-G) * (∑ l : Fin m, if flagFirstIndex νrow < l.val then |νrow l| else 0) ≤
      νrow ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ / 2) :
    Real.exp (-(∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l u))) ≤
      Real.exp (-((νrow ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ / 2) *
        Real.exp (T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u))) := by
  have hf : flagFirstIndex νrow < m := flagFirstIndex_lt_of_pos hpos
  let f : Fin m := ⟨flagFirstIndex νrow, hf⟩
  have hposf : 0 < νrow f := flagFirstIndex_pos hpos
  have hzero : ∀ l : Fin m, l < f → νrow l = 0 := by
    intro l hl
    exact flagFirstIndex_zero_of_lt l.isLt (by simpa [f, Fin.lt_def] using hl)
  have hsum := poleSweep_shiftSum_lower (ν := νrow) (f := f) hposf hzero htail
    (ρ := fun l => T.path.referenceLog l u)
    (fun l hl => hgap l (by simpa [f, Fin.lt_def] using hl))
  have hlower : (νrow f / 2) * Real.exp (T.path.referenceLog f u) ≤
      ∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l u) := by
    simpa [f] using hsum
  exact Real.exp_le_exp.mpr (neg_le_neg hlower)

/-- The weighted speed of a positive lex shift decays like the leading exponential. -/
private theorem poleSweep_sigma_speed_majorant {E : FlagChartExtension D}
    {box : Set (ComplexSpace n)} {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ}
    {εm : VanishingModulus} {T : PacketTest F n b W}
    (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) (νrow : Space m)
    (hpos : 0 < exponentOfCoordinates m νrow) {G : ℝ} (hG : 0 ≤ G)
    (hgap : ∀ l : Fin m, flagFirstIndex νrow < l.val →
      G ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u -
        T.path.referenceLog l u)
    (htail : Real.exp (-G) * (∑ l : Fin m, if flagFirstIndex νrow < l.val then |νrow l| else 0) ≤
      νrow ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ / 2) :
    |∑ l : Fin m, νrow l * T.path.rate l u * Real.exp (T.path.referenceLog l u)| *
        Real.exp (-(∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l u))) ≤
      (∑ l : Fin m, |νrow l|) *
        (M * T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u *
          (1 + Real.log
            (T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u)) ^ pw) *
        Real.exp (T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u -
          (νrow ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ / 2) *
            Real.exp (T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u)) := by
  have hf : flagFirstIndex νrow < m := flagFirstIndex_lt_of_pos hpos
  let f : Fin m := ⟨flagFirstIndex νrow, hf⟩
  have hzero : ∀ l : Fin m, l < f → νrow l = 0 := by
    intro l hl
    exact flagFirstIndex_zero_of_lt l.isLt (by simpa [f, Fin.lt_def] using hl)
  have hgapF : ∀ l : Fin m, f < l →
      G ≤ T.path.referenceLog f u - T.path.referenceLog l u :=
    fun l hl => hgap l (by simpa [f, Fin.lt_def] using hl)
  have hσ := poleSweep_sigma_exp_le νrow hpos hgap htail (u := u)
  simpa [f] using poleSweep_abs_sum_exp_le (a := fun l =>
      νrow l * T.path.rate l u * Real.exp (T.path.referenceLog l u))
    (ν := νrow)
    (B := M * T.path.referenceLog f u * (1 + Real.log (T.path.referenceLog f u)) ^ pw)
    (σ := ∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l u))
    (ρ := T.path.referenceLog f u) (c := νrow f / 2) hσ
    (fun l => poleSweep_speed_term_le hT hm hu νrow hzero hG hgapF l)

/-- The weighted acceleration of a positive lex shift decays like the leading exponential. -/
private theorem poleSweep_sigma_accel_majorant {E : FlagChartExtension D}
    {box : Set (ComplexSpace n)} {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ}
    {εm : VanishingModulus} {T : PacketTest F n b W}
    (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) (νrow : Space m)
    (hpos : 0 < exponentOfCoordinates m νrow) {G : ℝ} (hG : 0 ≤ G)
    (hgap : ∀ l : Fin m, flagFirstIndex νrow < l.val →
      G ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u -
        T.path.referenceLog l u)
    (htail : Real.exp (-G) * (∑ l : Fin m, if flagFirstIndex νrow < l.val then |νrow l| else 0) ≤
      νrow ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ / 2)
    (hε : εm.value u ≤ 1) :
    |∑ l : Fin m, νrow l * (deriv (T.path.rate l) u + (T.path.rate l u) ^ 2) *
        Real.exp (T.path.referenceLog l u)| *
        Real.exp (-(∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l u))) ≤
      (∑ l : Fin m, |νrow l|) *
        (2 * (M * T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u *
          (1 + Real.log
            (T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u)) ^ pw) ^ 2) *
        Real.exp (T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u -
          (νrow ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ / 2) *
            Real.exp (T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u)) := by
  have hf : flagFirstIndex νrow < m := flagFirstIndex_lt_of_pos hpos
  let f : Fin m := ⟨flagFirstIndex νrow, hf⟩
  have hzero : ∀ l : Fin m, l < f → νrow l = 0 := by
    intro l hl
    exact flagFirstIndex_zero_of_lt l.isLt (by simpa [f, Fin.lt_def] using hl)
  have hgapF : ∀ l : Fin m, f < l →
      G ≤ T.path.referenceLog f u - T.path.referenceLog l u :=
    fun l hl => hgap l (by simpa [f, Fin.lt_def] using hl)
  have hσ := poleSweep_sigma_exp_le νrow hpos hgap htail (u := u)
  simpa [f] using poleSweep_abs_sum_exp_le (a := fun l =>
      νrow l * (deriv (T.path.rate l) u + (T.path.rate l u) ^ 2) *
        Real.exp (T.path.referenceLog l u))
    (ν := νrow)
    (B := 2 * (M * T.path.referenceLog f u *
      (1 + Real.log (T.path.referenceLog f u)) ^ pw) ^ 2)
    (σ := ∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l u))
    (ρ := T.path.referenceLog f u) (c := νrow f / 2) hσ
    (fun l => poleSweep_accel_term_le hT hm hu νrow hzero hG hgapF hε l)

/-- An absolute sum is at most the leading exponential times a constant multiple of the coefficients. -/
private theorem poleSweep_abs_sum_le {a ν : Fin m → ℝ} {B ρ : ℝ}
    (hterm : ∀ l : Fin m, |a l| ≤ |ν l| * B * Real.exp ρ) :
    |∑ l : Fin m, a l| ≤ (∑ l : Fin m, |ν l|) * B * Real.exp ρ := by
  have hsumAbs : |∑ l : Fin m, a l| ≤ ∑ l : Fin m, |a l| :=
    Finset.abs_sum_le_sum_abs a Finset.univ
  have hterms : ∑ l : Fin m, |a l| ≤ ∑ l : Fin m, |ν l| * B * Real.exp ρ :=
    Finset.sum_le_sum fun l _ => hterm l
  have hfac : ∑ l : Fin m, |ν l| * B * Real.exp ρ =
      (∑ l : Fin m, |ν l|) * B * Real.exp ρ := by
    have hmul : ∀ l ∈ (Finset.univ : Finset (Fin m)),
        |ν l| * B * Real.exp ρ = (B * Real.exp ρ) * |ν l| := by
      intro l _
      ring
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum, mul_comm]
    ring
  exact hsumAbs.trans (hterms.trans (le_of_eq hfac))

/-- The weighted speed is at most the leading logarithmic majorant times the leading exponential. -/
private theorem poleSweep_sigma_speed_size {E : FlagChartExtension D}
    {box : Set (ComplexSpace n)} {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ}
    {εm : VanishingModulus} {T : PacketTest F n b W}
    (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) (νrow : Space m)
    (hpos : 0 < exponentOfCoordinates m νrow) {G : ℝ} (hG : 0 ≤ G)
    (hgap : ∀ l : Fin m, flagFirstIndex νrow < l.val →
      G ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u -
        T.path.referenceLog l u) :
    |∑ l : Fin m, νrow l * T.path.rate l u * Real.exp (T.path.referenceLog l u)| ≤
      (∑ l : Fin m, |νrow l|) *
        (M * T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u *
          (1 + Real.log
            (T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u)) ^ pw) *
        Real.exp (T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u) := by
  have hf : flagFirstIndex νrow < m := flagFirstIndex_lt_of_pos hpos
  let f : Fin m := ⟨flagFirstIndex νrow, hf⟩
  have hzero : ∀ l : Fin m, l < f → νrow l = 0 := by
    intro l hl
    exact flagFirstIndex_zero_of_lt l.isLt (by simpa [f, Fin.lt_def] using hl)
  have hgapF : ∀ l : Fin m, f < l →
      G ≤ T.path.referenceLog f u - T.path.referenceLog l u :=
    fun l hl => hgap l (by simpa [f, Fin.lt_def] using hl)
  simpa [f] using poleSweep_abs_sum_le (a := fun l =>
      νrow l * T.path.rate l u * Real.exp (T.path.referenceLog l u))
    (ν := νrow)
    (B := M * T.path.referenceLog f u * (1 + Real.log (T.path.referenceLog f u)) ^ pw)
    (ρ := T.path.referenceLog f u)
    (fun l => poleSweep_speed_term_le hT hm hu νrow hzero hG hgapF l)

/-- A constant multiple of `t^k (1 + log t)^n exp(t - c exp t)` is eventually small. -/
private theorem poleSweep_scaled_exp_decay {c δ A : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hA : 0 ≤ A)
    (k n : ℕ) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      A * (t ^ k * (1 + Real.log t) ^ n * Real.exp (t - c * Real.exp t)) ≤ δ := by
  by_cases h0 : A = 0
  · exact ⟨0, fun _ _ => by simpa [h0] using hδ.le⟩
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm h0)
    obtain ⟨T, hT⟩ := poleSweep_exp_decay hc (div_pos hδ hApos) k n
    refine ⟨T, ?_⟩
    intro t ht
    calc A * (t ^ k * (1 + Real.log t) ^ n * Real.exp (t - c * Real.exp t))
        ≤ A * (δ / A) := mul_le_mul_of_nonneg_left (hT t ht) hA
      _ = δ := by rw [mul_div_cancel₀ _ hApos.ne']

/-- The squared leading majorant is a pure power `t^2 (1 + log t)^{2p}`. -/
private theorem poleSweep_accel_shape {S M t c : ℝ} {pw : ℕ} :
    S * (2 * (M * t * (1 + Real.log t) ^ pw) ^ 2) * Real.exp (t - c * Real.exp t) =
      (2 * S * M ^ 2) * (t ^ 2 * (1 + Real.log t) ^ (2 * pw) *
        Real.exp (t - c * Real.exp t)) := by
  have hpow : ((1 + Real.log t) ^ pw) ^ 2 = (1 + Real.log t) ^ (2 * pw) := by
    rw [← pow_mul, Nat.mul_comm]
  have hsq : (M * t * (1 + Real.log t) ^ pw) ^ 2 =
      M ^ 2 * t ^ 2 * ((1 + Real.log t) ^ pw) ^ 2 := by ring
  rw [hsq, hpow]
  ring

/-- The speed majorant is a constant times `t (1 + log t)^p exp(t - c exp t)`. -/
private theorem poleSweep_speed_shape {S M t c : ℝ} {pw : ℕ} :
    S * (M * t * (1 + Real.log t) ^ pw) * Real.exp (t - c * Real.exp t) =
      (S * M) * (t ^ 1 * (1 + Real.log t) ^ pw * Real.exp (t - c * Real.exp t)) := by
  rw [pow_one]
  ring

/-- Once the leading logarithm is large, the shift weight and its first two derivatives are small. -/
private theorem poleSweep_shift_jet_eventually {E : FlagChartExtension D}
    {box : Set (ComplexSpace n)} {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ}
    {εm : VanishingModulus} {T : PacketTest F n b W}
    (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) (νrow : Space m)
    (hpos : 0 < exponentOfCoordinates m νrow) {G : ℝ} (hG : 0 ≤ G)
    (htail : Real.exp (-G) * (∑ l : Fin m, if flagFirstIndex νrow < l.val then |νrow l| else 0) ≤
      νrow ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ / 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ {u : ℝ}, T.geometry.commonStart < u → εm.value u ≤ 1 →
      R ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u →
      (∀ l : Fin m, flagFirstIndex νrow < l.val →
        G ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u -
          T.path.referenceLog l u) →
      |∑ l : Fin m, νrow l * T.path.rate l u * Real.exp (T.path.referenceLog l u)| *
          Real.exp (-(∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l u))) ≤ δ ∧
      |∑ l : Fin m, νrow l * (deriv (T.path.rate l) u + (T.path.rate l u) ^ 2) *
          Real.exp (T.path.referenceLog l u)| *
          Real.exp (-(∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l u))) ≤ δ ∧
      |∑ l : Fin m, νrow l * T.path.rate l u * Real.exp (T.path.referenceLog l u)| ^ 2 *
          Real.exp (-(∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l u))) ≤ δ := by
  have hf : flagFirstIndex νrow < m := flagFirstIndex_lt_of_pos hpos
  let f : Fin m := ⟨flagFirstIndex νrow, hf⟩
  have hposf : 0 < νrow f := flagFirstIndex_pos hpos
  have hc : 0 < νrow f / 2 := half_pos hposf
  set c : ℝ := νrow f / 2
  set S : ℝ := ∑ l : Fin m, |νrow l|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hconst : T.geometry.constant ≤ M := hT.2.2.2.2.2.2.2.1
  have hM0 : 0 ≤ M := (lt_of_lt_of_le T.geometry.constant_positive hconst).le
  have hA1 : 0 ≤ S * M := mul_nonneg hS0 hM0
  have hA2 : 0 ≤ 2 * S * M ^ 2 := by
    have h2S : 0 ≤ 2 * S := mul_nonneg (by norm_num) hS0
    exact mul_nonneg h2S (sq_nonneg _)
  obtain ⟨R1, hR1⟩ := poleSweep_scaled_exp_decay hc hδ hA1 1 pw
  obtain ⟨R2, hR2⟩ := poleSweep_scaled_exp_decay hc hδ hA2 2 (2 * pw)
  obtain ⟨R3, hR3⟩ := poleSweep_scaled_exp_decay (half_pos hc) (Real.sqrt_pos.mpr hδ) hA1 1 pw
  refine ⟨max (max R1 R2) R3, ?_⟩
  intro u hu hε hR hgap
  have hspeed := poleSweep_sigma_speed_majorant hT hm hu νrow hpos hG hgap htail
  have haccel := poleSweep_sigma_accel_majorant hT hm hu νrow hpos hG hgap htail hε
  have hsize := poleSweep_sigma_speed_size hT hm hu νrow hpos hG hgap
  have hσ := poleSweep_sigma_exp_le νrow hpos hgap htail (u := u)
  set ρ : ℝ := T.path.referenceLog f u
  set σ : ℝ := ∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l u)
  set speed : ℝ := ∑ l : Fin m, νrow l * T.path.rate l u * Real.exp (T.path.referenceLog l u)
  have hρ1 : R1 ≤ ρ := by
    have hmax : R1 ≤ max (max R1 R2) R3 :=
      le_trans (le_max_left R1 R2) (le_max_left (max R1 R2) R3)
    exact hmax.trans (by simpa [ρ, f] using hR)
  have hρ2 : R2 ≤ ρ := by
    have hmax : R2 ≤ max (max R1 R2) R3 :=
      le_trans (le_max_right R1 R2) (le_max_left (max R1 R2) R3)
    exact hmax.trans (by simpa [ρ, f] using hR)
  have hρ3 : R3 ≤ ρ := le_trans (le_max_right (max R1 R2) R3) (by simpa [ρ, f] using hR)
  have hspeedLe : |speed| * Real.exp (-σ) ≤ δ := by
    have hbound : |speed| * Real.exp (-σ) ≤
        S * (M * ρ * (1 + Real.log ρ) ^ pw) * Real.exp (ρ - c * Real.exp ρ) := by
      simpa [speed, σ, ρ, S, c, f] using hspeed
    have hshape := poleSweep_speed_shape (S := S) (M := M) (t := ρ) (c := c) (pw := pw)
    have hdec := hR1 ρ hρ1
    exact hbound.trans ((le_of_eq hshape).trans hdec)
  have haccelLe : |∑ l : Fin m, νrow l * (deriv (T.path.rate l) u + (T.path.rate l u) ^ 2) *
      Real.exp (T.path.referenceLog l u)| * Real.exp (-σ) ≤ δ := by
    have hbound : |∑ l : Fin m, νrow l * (deriv (T.path.rate l) u + (T.path.rate l u) ^ 2) *
        Real.exp (T.path.referenceLog l u)| * Real.exp (-σ) ≤
        S * (2 * (M * ρ * (1 + Real.log ρ) ^ pw) ^ 2) * Real.exp (ρ - c * Real.exp ρ) := by
      simpa [σ, ρ, S, c, f] using haccel
    have hshape := poleSweep_accel_shape (S := S) (M := M) (t := ρ) (c := c) (pw := pw)
    have hdec := hR2 ρ hρ2
    exact hbound.trans ((le_of_eq hshape).trans hdec)
  have hsqLe : |speed| ^ 2 * Real.exp (-σ) ≤ δ := by
    have hhalf : Real.exp (-σ / 2) ≤ Real.exp (-((c / 2) * Real.exp ρ)) := by
      have hge : c * Real.exp ρ ≤ σ := by
        have hle : -σ ≤ -(c * Real.exp ρ) := by simpa [σ, ρ, c, f] using (Real.exp_le_exp).mp hσ
        linarith
      have hge2 : (c / 2) * Real.exp ρ ≤ σ / 2 := by linarith
      exact Real.exp_le_exp.mpr (by linarith)
    have hsizeLe : |speed| ≤ S * (M * ρ * (1 + Real.log ρ) ^ pw) * Real.exp ρ := by
      simpa [speed, ρ, S, f] using hsize
    have hprod0 : 0 ≤ S * (M * ρ * (1 + Real.log ρ) ^ pw) * Real.exp ρ := by
      have h1ρ : 1 < ρ := by
        have hroom : (T.geometry.room true ⟨0, hm⟩).start < u := by
          rw [T.geometry.common_start]
          exact hu
        simpa [ρ, f] using T.geometry.reference_positive true ⟨0, hm⟩ f u hroom
      have hlog : 0 ≤ 1 + Real.log ρ := by linarith [Real.log_pos h1ρ]
      have hmid : 0 ≤ M * ρ * (1 + Real.log ρ) ^ pw :=
        mul_nonneg (mul_nonneg hM0 (zero_le_one.trans h1ρ.le)) (pow_nonneg hlog _)
      exact mul_nonneg (mul_nonneg hS0 hmid) (Real.exp_nonneg _)
    have hsmall0 : |speed| * Real.exp (-σ / 2) ≤
        (S * (M * ρ * (1 + Real.log ρ) ^ pw) * Real.exp ρ) *
          Real.exp (-((c / 2) * Real.exp ρ)) :=
      mul_le_mul hsizeLe hhalf (Real.exp_nonneg _) hprod0
    have hjoin : (S * (M * ρ * (1 + Real.log ρ) ^ pw) * Real.exp ρ) *
        Real.exp (-((c / 2) * Real.exp ρ)) =
        (S * M) * (ρ ^ 1 * (1 + Real.log ρ) ^ pw *
          Real.exp (ρ - (c / 2) * Real.exp ρ)) := by
      have hsumexp : Real.exp ρ * Real.exp (-((c / 2) * Real.exp ρ)) =
          Real.exp (ρ - (c / 2) * Real.exp ρ) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      calc (S * (M * ρ * (1 + Real.log ρ) ^ pw) * Real.exp ρ) *
            Real.exp (-((c / 2) * Real.exp ρ))
          = (S * M) * (ρ ^ 1 * (1 + Real.log ρ) ^ pw) *
              (Real.exp ρ * Real.exp (-((c / 2) * Real.exp ρ))) := by
            rw [pow_one]
            ring
        _ = (S * M) * (ρ ^ 1 * (1 + Real.log ρ) ^ pw) *
              Real.exp (ρ - (c / 2) * Real.exp ρ) := by rw [hsumexp]
        _ = (S * M) * (ρ ^ 1 * (1 + Real.log ρ) ^ pw *
              Real.exp (ρ - (c / 2) * Real.exp ρ)) := by ring
    have hsmall : |speed| * Real.exp (-σ / 2) ≤ Real.sqrt δ :=
      hsmall0.trans ((le_of_eq hjoin).trans (hR3 ρ hρ3))
    have hsqmul : (|speed| * Real.exp (-σ / 2)) * (|speed| * Real.exp (-σ / 2)) ≤
        Real.sqrt δ * Real.sqrt δ :=
      mul_self_le_mul_self (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) hsmall
    have hexp : (Real.exp (-σ / 2)) ^ 2 = Real.exp (-σ) := by
      rw [pow_two, ← Real.exp_add]
      ring_nf
    have hleft : (|speed| * Real.exp (-σ / 2)) ^ 2 = |speed| ^ 2 * Real.exp (-σ) := by
      rw [mul_pow, hexp]
    have hright : Real.sqrt δ * Real.sqrt δ = δ := by
      rw [← pow_two, Real.sq_sqrt hδ.le]
    calc |speed| ^ 2 * Real.exp (-σ)
        = (|speed| * Real.exp (-σ / 2)) ^ 2 := by rw [hleft]
      _ = (|speed| * Real.exp (-σ / 2)) * (|speed| * Real.exp (-σ / 2)) := by rw [pow_two]
      _ ≤ Real.sqrt δ * Real.sqrt δ := hsqmul
      _ = δ := hright
  exact ⟨by simpa [speed, σ] using hspeedLe, haccelLe, by simpa [speed, σ] using hsqLe⟩

/-- Once the leading logarithm is large, the shift weight itself is small. -/
private theorem poleSweep_shift_weight_eventually {W : PacketRequest m n k b}
    {T : PacketTest F n b W} (νrow : Space m) (hpos : 0 < exponentOfCoordinates m νrow) {G : ℝ}
    (htail : Real.exp (-G) * (∑ l : Fin m, if flagFirstIndex νrow < l.val then |νrow l| else 0) ≤
      νrow ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ / 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ {u : ℝ},
      R ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u →
      (∀ l : Fin m, flagFirstIndex νrow < l.val →
        G ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u -
          T.path.referenceLog l u) →
      Real.exp (-(∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l u))) ≤ δ := by
  have hf : flagFirstIndex νrow < m := flagFirstIndex_lt_of_pos hpos
  let f : Fin m := ⟨flagFirstIndex νrow, hf⟩
  have hc : 0 < νrow f / 2 := half_pos (flagFirstIndex_pos hpos)
  set c : ℝ := νrow f / 2
  obtain ⟨R0, hR0⟩ := poleSweep_scaled_exp_decay hc hδ (by norm_num : (0 : ℝ) ≤ 1) 0 0
  refine ⟨max R0 0, ?_⟩
  intro u hR hgap
  have hσ := poleSweep_sigma_exp_le νrow hpos hgap htail (u := u)
  set ρ : ℝ := T.path.referenceLog f u
  set σ : ℝ := ∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l u)
  have hρ0 : R0 ≤ ρ := le_trans (le_max_left R0 0) (by simpa [ρ, f] using hR)
  have hρpos : 0 ≤ ρ := le_trans (le_max_right R0 0) (by simpa [ρ, f] using hR)
  have hle : Real.exp (-σ) ≤ Real.exp (-(c * Real.exp ρ)) := by
    simpa [σ, ρ, c, f] using hσ
  have hsplit : Real.exp (-(c * Real.exp ρ)) =
      Real.exp (ρ - c * Real.exp ρ) * Real.exp (-ρ) := by
    rw [← Real.exp_add]
    ring_nf
  have hexpρ : Real.exp (-ρ) ≤ 1 := by
    have hneg : -ρ ≤ 0 := neg_nonpos.mpr hρpos
    exact (Real.exp_le_exp.mpr hneg).trans (by simp)
  have hdec := hR0 ρ hρ0
  have hshape : Real.exp (ρ - c * Real.exp ρ) =
      1 * (ρ ^ 0 * (1 + Real.log ρ) ^ 0 * Real.exp (ρ - c * Real.exp ρ)) := by
    simp [pow_zero]
  calc Real.exp (-σ)
      ≤ Real.exp (ρ - c * Real.exp ρ) * Real.exp (-ρ) := by rw [← hsplit]; exact hle
    _ ≤ Real.exp (ρ - c * Real.exp ρ) * 1 :=
        mul_le_mul_of_nonneg_left hexpρ (Real.exp_nonneg _)
    _ = 1 * (ρ ^ 0 * (1 + Real.log ρ) ^ 0 * Real.exp (ρ - c * Real.exp ρ)) := by
        rw [hshape]
        ring
    _ ≤ δ := hdec

/-- The first two derivatives of the shift weight `exp(-σ)`. -/
private theorem poleSweep_exp_neg_sigma_deriv (P : FreePath F) (νrow : Space m) (u : ℝ) :
    let σ := fun v => ∑ l : Fin m, νrow l * Real.exp (P.referenceLog l v)
    let speed := fun v => ∑ l : Fin m, νrow l * P.rate l v * Real.exp (P.referenceLog l v)
    let r := fun v => Real.exp (-σ v)
    HasDerivAt r (-speed u * r u) u ∧
      HasDerivAt (fun v => -speed v * r v)
        ((speed u ^ 2 - ∑ l : Fin m, νrow l *
            (deriv (P.rate l) u + (P.rate l u) ^ 2) * Real.exp (P.referenceLog l u)) * r u) u := by
  intro σ speed r
  have hpair := poleSweep_sigma_deriv P νrow u
  have hexp := hpair.1.neg.exp
  have hfeq : r = fun x =>
      Real.exp ((-fun v => ∑ l : Fin m, νrow l * Real.exp (P.referenceLog l v)) x) := by
    funext x
    simp [r, σ, Pi.neg_apply]
  have hder : Real.exp ((-fun v => ∑ l : Fin m, νrow l * Real.exp (P.referenceLog l v)) u) *
      -∑ l : Fin m, νrow l * P.rate l u * Real.exp (P.referenceLog l u) = -speed u * r u := by
    simp [r, σ, speed, Pi.neg_apply]
    ring_nf
  refine ⟨(hexp.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfeq)).congr_deriv hder, ?_⟩
  have hmul := (hpair.2.neg).mul hexp
  have hfeq2 : (fun v => -speed v * r v) =
      (-fun v => ∑ l : Fin m, νrow l * P.rate l v * Real.exp (P.referenceLog l v)) *
        fun x => Real.exp ((-fun v => ∑ l : Fin m, νrow l * Real.exp (P.referenceLog l v)) x) := by
    funext v
    simp [speed, r, σ, Pi.neg_apply, Pi.mul_apply]
  have hder2 : (-∑ l : Fin m, νrow l * (deriv (P.rate l) u + (P.rate l u) ^ 2) *
        Real.exp (P.referenceLog l u)) *
      Real.exp ((-fun v => ∑ l : Fin m, νrow l * Real.exp (P.referenceLog l v)) u) +
      (-fun v => ∑ l : Fin m, νrow l * P.rate l v * Real.exp (P.referenceLog l v)) u *
        (Real.exp ((-fun v => ∑ l : Fin m, νrow l * Real.exp (P.referenceLog l v)) u) *
          -∑ l : Fin m, νrow l * P.rate l u * Real.exp (P.referenceLog l u)) =
      (speed u ^ 2 - ∑ l : Fin m, νrow l * (deriv (P.rate l) u + (P.rate l u) ^ 2) *
        Real.exp (P.referenceLog l u)) * r u := by
    simp [r, σ, speed, Pi.neg_apply]
    ring_nf
  exact (hmul.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfeq2)).congr_deriv hder2

/-- A large leading logarithm makes the shift weight and its first two derivatives small. -/
private theorem poleSweep_exp_neg_sigma_small {E : FlagChartExtension D}
    {box : Set (ComplexSpace n)} {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ}
    {εm : VanishingModulus} {T : PacketTest F n b W}
    (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) (νrow : Space m)
    (hpos : 0 < exponentOfCoordinates m νrow) {G : ℝ} (hG : 0 ≤ G)
    (htail : Real.exp (-G) * (∑ l : Fin m, if flagFirstIndex νrow < l.val then |νrow l| else 0) ≤
      νrow ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ / 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ {u : ℝ}, T.geometry.commonStart < u → εm.value u ≤ 1 →
      R ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u →
      (∀ l : Fin m, flagFirstIndex νrow < l.val →
        G ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u -
          T.path.referenceLog l u) →
      |Real.exp (-(∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l u)))| ≤ δ ∧
        |deriv (fun v => Real.exp (-(∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l v)))) u| ≤
          δ ∧
        |deriv (deriv (fun v => Real.exp
          (-(∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l v))))) u| ≤ 2 * δ := by
  obtain ⟨Rj, hRj⟩ := poleSweep_shift_jet_eventually hT hm νrow hpos hG htail hδ
  obtain ⟨Rw, hRw⟩ := poleSweep_shift_weight_eventually (T := T) νrow hpos htail hδ
  refine ⟨max Rj Rw, ?_⟩
  intro u hu hε hR hgap
  set r : ℝ → ℝ := fun v => Real.exp (-(∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l v)))
  set speed : ℝ := ∑ l : Fin m, νrow l * T.path.rate l u * Real.exp (T.path.referenceLog l u)
  set accel : ℝ := ∑ l : Fin m, νrow l * (deriv (T.path.rate l) u + (T.path.rate l u) ^ 2) *
    Real.exp (T.path.referenceLog l u)
  have hjet := hRj (u := u) hu hε (le_trans (le_max_left Rj Rw) hR) hgap
  have hweight := hRw (u := u) (le_trans (le_max_right Rj Rw) hR) hgap
  have hd := poleSweep_exp_neg_sigma_deriv T.path νrow u
  have hident : deriv r = fun v =>
      -(∑ l : Fin m, νrow l * T.path.rate l v * Real.exp (T.path.referenceLog l v)) * r v := by
    funext v
    simpa [r] using (poleSweep_exp_neg_sigma_deriv T.path νrow v).1.deriv
  have hfirst : deriv r u = -speed * r u := by
    simpa [r, speed] using hd.1.deriv
  have hsecond : deriv (deriv r) u = (speed ^ 2 - accel) * r u := by
    rw [hident]
    simpa [r, speed, accel] using hd.2.deriv
  have hrpos : |r u| = r u := abs_of_pos (by simp [r]; exact Real.exp_pos _)
  have h0 : |r u| ≤ δ := by simpa [r, hrpos] using hweight
  have h1 : |deriv r u| ≤ δ := by
    rw [hfirst, abs_mul, abs_neg, hrpos]
    simpa [speed, r] using hjet.1
  have h2 : |deriv (deriv r) u| ≤ 2 * δ := by
    rw [hsecond, abs_mul, hrpos]
    have hsub : |speed ^ 2 - accel| ≤ speed ^ 2 + |accel| := by
      calc |speed ^ 2 - accel|
          ≤ |speed ^ 2| + |accel| := abs_sub _ _
        _ = speed ^ 2 + |accel| := by rw [abs_of_nonneg (sq_nonneg _)]
    have hmul : |speed ^ 2 - accel| * r u ≤ (speed ^ 2 + |accel|) * r u :=
      mul_le_mul_of_nonneg_right hsub (Real.exp_nonneg _)
    have hsplit : (speed ^ 2 + |accel|) * r u = speed ^ 2 * r u + |accel| * r u := by ring
    have hsq : speed ^ 2 * r u ≤ δ := by simpa [speed, r, pow_two] using hjet.2.2
    have hacc : |accel| * r u ≤ δ := by simpa [accel, r] using hjet.2.1
    have hsum : speed ^ 2 * r u + |accel| * r u ≤ δ + δ := add_le_add hsq hacc
    linarith
  simpa [r] using And.intro h0 (And.intro h1 h2)


/-- A reference logarithm is at most `M` times its own rate after the common start: the angular
constant of a controlled test is at most `M`, and the real rate bounds give `f / constant ≤ Λ`. The
speed of every reference logarithm therefore dominates its size divided by `M`.
Source: `02-flags.tex:355–364`; `08-mixed.tex:611–631`. -/
private theorem poleSweep_rate_lower {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W} (hT : ChartControlledTest E box M pw εm T) {u : ℝ}
    (hu : T.geometry.commonStart < u) (i : Fin m) :
    T.path.referenceLog i u / M ≤ T.path.rate i u := by
  have hstart : (T.geometry.room true i).start < u := by
    rw [T.geometry.common_start]
    exact hu
  have hb := T.geometry.real_rate_bounds true i i u hstart
  have hpos : 1 < T.path.referenceLog i u := T.geometry.reference_positive true i i u hstart
  have hconst : T.geometry.constant ≤ M := hT.2.2.2.2.2.2.2.1
  have hc : 0 < T.geometry.constant := T.geometry.constant_positive
  have hlog : 0 ≤ T.path.referenceLog i u := by linarith
  calc T.path.referenceLog i u / M ≤ T.path.referenceLog i u / T.geometry.constant :=
        div_le_div_of_nonneg_left hlog hc hconst
    _ ≤ T.path.rate i u := hb.1

/-- `(1 + log t)^p / t` is eventually smaller than any positive tolerance. -/
private theorem poleSweep_log_poly_small {pw : ℕ} {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∀ t : ℝ, R ≤ t → 1 < t → (1 + Real.log t) ^ pw / t ≤ η := by
  have hlog : Tendsto (fun t : ℝ => Real.log t ^ pw / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 pw one_ne_zero
  have hη2 : 0 < η / (2 : ℝ) ^ pw := by positivity
  obtain ⟨R0, hR0⟩ := (Metric.tendsto_atTop.mp hlog) (η / (2 : ℝ) ^ pw) hη2
  refine ⟨max R0 (Real.exp 1), ?_⟩
  intro t ht ht1
  have hR0t : R0 ≤ t := le_trans (le_max_left R0 _) ht
  have hEt : Real.exp 1 ≤ t := le_trans (le_max_right R0 _) ht
  have hlogGe : (1 : ℝ) ≤ Real.log t := by
    have h := Real.log_le_log (Real.exp_pos 1) hEt
    simpa using h
  have hlt : Real.log t ^ pw / t < η / (2 : ℝ) ^ pw := by
    have habs : |Real.log t ^ pw / t| < η / (2 : ℝ) ^ pw := by
      simpa only [Real.dist_eq, sub_zero] using hR0 t hR0t
    exact (abs_lt.mp habs).2
  have hcmp : 1 + Real.log t ≤ 2 * Real.log t := by linarith
  have hpowle : (1 + Real.log t) ^ pw ≤ (2 * Real.log t) ^ pw :=
    pow_le_pow_left₀ (by linarith) hcmp pw
  have htpos : 0 < t := by linarith
  have hdiv : (1 + Real.log t) ^ pw / t ≤ (2 * Real.log t) ^ pw / t :=
    (div_le_div_iff_of_pos_right htpos).mpr hpowle
  have htwo : (2 * Real.log t) ^ pw / t = (2 : ℝ) ^ pw * (Real.log t ^ pw / t) := by
    rw [mul_pow]
    ring
  have h2ne : (2 : ℝ) ^ pw ≠ 0 := by positivity
  calc (1 + Real.log t) ^ pw / t
      ≤ (2 * Real.log t) ^ pw / t := hdiv
    _ = (2 : ℝ) ^ pw * (Real.log t ^ pw / t) := htwo
    _ ≤ (2 : ℝ) ^ pw * (η / (2 : ℝ) ^ pw) :=
        mul_le_mul_of_nonneg_left hlt.le (by positivity)
    _ = η := by field_simp [h2ne]

/-- The second derivative of a reference logarithm is at most the logarithmic majorant, once the
geometry records jets through order two. -/
private theorem poleSweep_reference_second_le {E : FlagChartExtension D}
    {box : Set (ComplexSpace n)} {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ}
    {εm : VanishingModulus} {T : PacketTest F n b W}
    (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) (i : Fin m) (hjet : 2 ≤ T.geometry.jetOrder) :
    |deriv (T.path.rate i) u| ≤
      T.geometry.constant * T.path.referenceLog i u *
        (1 + Real.log (T.path.referenceLog i u)) ^ T.geometry.polylogPower := by
  have hroom : (T.geometry.room true ⟨0, hm⟩).start < u := by
    rw [T.geometry.common_start]
    exact hu
  have hbound := T.geometry.reference_jet_bounds true ⟨0, hm⟩ i 2 u (by decide) hjet hroom
  have hsmooth := T.path.referenceLog_smooth i
  have hdiff : Differentiable ℝ (T.path.referenceLog i) := hsmooth.differentiable (by simp)
  have hiter := ContDiff.iterate_deriv 1 hsmooth
  have hrateAt : DifferentiableAt ℝ (fun v => deriv (T.path.referenceLog i) v) u :=
    (hiter.differentiable (by simp)).differentiableAt
  have hrateFun : (fun v => deriv (T.path.referenceLog i) v) = T.path.rate i := by
    funext v
    rfl
  have hfirst : deriv (fun v => (T.path.referenceLog i v : ℂ)) =
      fun v => (T.path.rate i v : ℂ) := by
    funext v
    simpa [FreePath.rate] using (hdiff v).hasDerivAt.ofReal_comp.deriv
  have hsecond : deriv (deriv (fun v => (T.path.referenceLog i v : ℂ))) u =
      Complex.ofReal (deriv (T.path.rate i) u) := by
    rw [hfirst]
    have hfun : (fun v => (T.path.rate i v : ℂ)) =
        fun v => Complex.ofReal (deriv (T.path.referenceLog i) v) := by
      funext v
      rw [← hrateFun]
    rw [hfun]
    have hd := hrateAt.hasDerivAt.ofReal_comp.deriv
    have hrateDeriv :
        deriv (fun v => deriv (T.path.referenceLog i) v) u = deriv (T.path.rate i) u := by
      rw [hrateFun]
    rw [hrateDeriv] at hd
    exact hd
  have hjetEq : realJet 2 (fun v => (T.path.referenceLog i v : ℂ)) u =
      deriv (deriv (fun v => (T.path.referenceLog i v : ℂ))) u := by
    unfold realJet
    rw [Function.iterate_succ, Function.iterate_succ, Function.iterate_zero,
      Function.comp_apply, Function.comp_apply, id_eq]
  rw [hjetEq, hsecond, Complex.norm_real, Real.norm_eq_abs] at hbound
  exact hbound

/-- Beyond a reference-log threshold depending only on `M` and `pw`, `|Λ'| ≤ Λ² / 8`. The jet bound
`|Λ'| ≤ C L (1 + log L)^p` and `Λ ≥ L / M` give a ratio `M³ (1 + log L)^pw / L`. -/
private theorem poleSweep_rate_curvature_threshold {M : ℝ} {pw : ℕ} (hM : 0 < M) :
    ∃ R : ℝ, ∀ {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
      {W : PacketRequest m n k b} {εm : VanishingModulus} {T : PacketTest F n b W}
      (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
      (hu : T.geometry.commonStart < u) (i : Fin m) (hjet : 2 ≤ T.geometry.jetOrder),
      R ≤ T.path.referenceLog i u →
        |deriv (T.path.rate i) u| ≤ (1 / 8) * (T.path.rate i u) ^ 2 := by
  have hη : (0 : ℝ) < 1 / (8 * M ^ 3) := by positivity
  obtain ⟨R0, hR0⟩ :=
    poleSweep_log_poly_small (pw := pw) (η := (1 : ℝ) / (8 * M ^ 3)) hη
  refine ⟨max R0 2, ?_⟩
  intro E box W εm T hT hm u hu i hjet hRu
  set L : ℝ := T.path.referenceLog i u
  set Λ : ℝ := T.path.rate i u
  have hLge : R0 ≤ L := le_trans (le_max_left R0 2) (by simpa [L] using hRu)
  have hroom : (T.geometry.room true ⟨0, hm⟩).start < u := by
    rw [T.geometry.common_start]
    exact hu
  have h1 : 1 < L := by simpa [L] using T.geometry.reference_positive true ⟨0, hm⟩ i u hroom
  have hsec := poleSweep_reference_second_le hT hm hu i hjet
  have hconst : T.geometry.constant ≤ M := hT.2.2.2.2.2.2.2.1
  have hpoly : T.geometry.polylogPower ≤ pw := hT.2.2.2.2.2.2.2.2.2.1
  have hbase : (1 : ℝ) ≤ 1 + Real.log L := by
    have hlog : 0 < Real.log L := Real.log_pos h1
    linarith
  have hpow : (1 + Real.log L) ^ T.geometry.polylogPower ≤ (1 + Real.log L) ^ pw :=
    pow_le_pow_right₀ hbase hpoly
  have hL0 : 0 ≤ L := by linarith
  have hpow0 : 0 ≤ (1 + Real.log L) ^ T.geometry.polylogPower := pow_nonneg (by linarith) _
  have hnum : |deriv (T.path.rate i) u| ≤ M * L * (1 + Real.log L) ^ pw := by
    calc |deriv (T.path.rate i) u|
        ≤ T.geometry.constant * L * (1 + Real.log L) ^ T.geometry.polylogPower := by
            simpa [L] using hsec
      _ ≤ M * L * (1 + Real.log L) ^ T.geometry.polylogPower := by
            have hmul : T.geometry.constant * L ≤ M * L :=
              mul_le_mul_of_nonneg_right hconst hL0
            exact mul_le_mul_of_nonneg_right hmul hpow0
      _ ≤ M * L * (1 + Real.log L) ^ pw :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg hM.le hL0)
  have hΛ : L / M ≤ Λ := by simpa [L, Λ] using poleSweep_rate_lower hT hu i
  have hratio : (1 + Real.log L) ^ pw / L ≤ 1 / (8 * M ^ 3) := hR0 L hLge h1
  have hLne : L ≠ 0 := by linarith
  have hM3 : M ^ 3 ≠ 0 := pow_ne_zero 3 hM.ne'
  have hsmall : M ^ 3 * (1 + Real.log L) ^ pw / L ≤ 1 / 8 := by
    calc M ^ 3 * (1 + Real.log L) ^ pw / L
        = M ^ 3 * ((1 + Real.log L) ^ pw / L) := by ring
      _ ≤ M ^ 3 * (1 / (8 * M ^ 3)) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (M ^ 3 * 1) / (M ^ 3 * 8) := by ring
      _ = 1 / 8 := mul_div_mul_left 1 8 hM3
  have hshape : M * L * (1 + Real.log L) ^ pw =
      (M ^ 3 * (1 + Real.log L) ^ pw / L) * (L ^ 2 / M ^ 2) := by
    field_simp [hM.ne', hLne]
  have hsq : (L / M) ^ 2 ≤ Λ ^ 2 := by
    have hnonneg : 0 ≤ L / M := div_nonneg hL0 hM.le
    exact sq_le_sq' (by linarith) hΛ
  have hden : L ^ 2 / M ^ 2 ≤ Λ ^ 2 := by simpa [div_pow] using hsq
  calc |deriv (T.path.rate i) u|
      ≤ (M ^ 3 * (1 + Real.log L) ^ pw / L) * (L ^ 2 / M ^ 2) := by
          rw [← hshape]
          exact hnum
    _ ≤ (1 / 8) * (L ^ 2 / M ^ 2) := by
          exact mul_le_mul_of_nonneg_right hsmall (div_nonneg (sq_nonneg L) (sq_nonneg M))
    _ ≤ (1 / 8) * Λ ^ 2 := mul_le_mul_of_nonneg_left hden (by norm_num)

/-- A reference-log threshold and a gap, both independent of the test, make a positive lex shift and its
first two derivatives smaller than any fixed tolerance. The threshold is the same decay used for one
test, read off from `M` before the test is chosen. -/
private theorem poleSweep_shift_jets_uniform {M : ℝ} {pw : ℕ} (hM : 0 ≤ M) (νrow : Space m)
    (hpos : 0 < exponentOfCoordinates m νrow) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R G : ℝ, 0 ≤ G ∧
      ∀ {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
        {W : PacketRequest m n k b} {εm : VanishingModulus} {T : PacketTest F n b W}
        (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
        (hu : T.geometry.commonStart < u) (hε : εm.value u ≤ 1),
        R ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u →
        (∀ l : Fin m, flagFirstIndex νrow < l.val →
          G ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u -
            T.path.referenceLog l u) →
        |Real.exp (-(∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l u)))| ≤ δ ∧
          |deriv (fun v => Real.exp (-(∑ l : Fin m, νrow l *
            Real.exp (T.path.referenceLog l v)))) u| ≤ δ ∧
          |deriv (deriv (fun v => Real.exp (-(∑ l : Fin m, νrow l *
            Real.exp (T.path.referenceLog l v))))) u| ≤ 2 * δ := by
  have hf : flagFirstIndex νrow < m := flagFirstIndex_lt_of_pos hpos
  let f : Fin m := ⟨flagFirstIndex νrow, hf⟩
  have hposf : 0 < νrow f := flagFirstIndex_pos hpos
  have hc0 : 0 < νrow f / 2 := half_pos hposf
  set c : ℝ := νrow f / 2
  set tail : ℝ := ∑ l : Fin m, if flagFirstIndex νrow < l.val then |νrow l| else 0
  have htail0 : 0 ≤ tail := Finset.sum_nonneg fun l _ => by
    split_ifs <;> positivity
  set G : ℝ := Real.log (1 + 2 * tail / νrow f)
  have hGpos : 0 < 1 + 2 * tail / νrow f := by positivity
  have hG : 0 ≤ G := by
    have harg : (1 : ℝ) ≤ 1 + 2 * tail / νrow f := by
      have hnn : 0 ≤ 2 * tail / νrow f := by positivity
      linarith
    exact Real.log_nonneg harg
  have htail : Real.exp (-G) * tail ≤ νrow f / 2 := by
    by_cases ht : tail = 0
    · rw [ht, mul_zero]
      positivity
    · have htpos : 0 < tail := lt_of_le_of_ne htail0 (Ne.symm ht)
      have hexp : Real.exp G = 1 + 2 * tail / νrow f := Real.exp_log hGpos
      have hge : 2 * tail / νrow f ≤ Real.exp G := by
        rw [hexp]
        linarith
      have hinv : Real.exp (-G) ≤ (2 * tail / νrow f)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by positivity) hge
      have hmul : Real.exp (-G) * tail ≤ (2 * tail / νrow f)⁻¹ * tail :=
        mul_le_mul_of_nonneg_right hinv htpos.le
      have hcancel : (2 * tail / νrow f)⁻¹ * tail = νrow f / 2 := by
        rw [inv_div]
        field_simp [htpos.ne', hposf.ne']
      linarith
  set S : ℝ := ∑ l : Fin m, |νrow l|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA1 : 0 ≤ S * M := mul_nonneg hS0 hM
  have hA2 : 0 ≤ 2 * S * M ^ 2 := by
    have h2S : 0 ≤ 2 * S := mul_nonneg (by norm_num) hS0
    exact mul_nonneg h2S (sq_nonneg _)
  obtain ⟨R1, hR1⟩ := poleSweep_scaled_exp_decay hc0 hδ hA1 1 pw
  obtain ⟨R2, hR2⟩ := poleSweep_scaled_exp_decay hc0 hδ hA2 2 (2 * pw)
  obtain ⟨R3, hR3⟩ := poleSweep_scaled_exp_decay (half_pos hc0) (Real.sqrt_pos.mpr hδ) hA1 1 pw
  obtain ⟨Rw, hRw⟩ := poleSweep_scaled_exp_decay hc0 hδ (by norm_num : (0 : ℝ) ≤ 1) 0 0
  refine ⟨max (max (max R1 R2) R3) Rw, G, hG, ?_⟩
  intro E box W εm T hT hm u hu hε hRu hgap
  have hspeed := poleSweep_sigma_speed_majorant hT hm hu νrow hpos hG hgap htail
  have haccel := poleSweep_sigma_accel_majorant hT hm hu νrow hpos hG hgap htail hε
  have hsize := poleSweep_sigma_speed_size hT hm hu νrow hpos hG hgap
  have hσ := poleSweep_sigma_exp_le νrow hpos hgap htail (u := u)
  set ρ : ℝ := T.path.referenceLog f u
  set σ : ℝ := ∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l u)
  set speed : ℝ := ∑ l : Fin m, νrow l * T.path.rate l u * Real.exp (T.path.referenceLog l u)
  have hρR : max (max (max R1 R2) R3) Rw ≤ ρ := by simpa [ρ, f] using hRu
  have hρ1 : R1 ≤ ρ :=
    le_trans (le_trans (le_max_left R1 R2) (le_max_left (max R1 R2) R3)) (le_trans (le_max_left _ Rw) hρR)
  have hρ2 : R2 ≤ ρ :=
    le_trans (le_trans (le_max_right R1 R2) (le_max_left (max R1 R2) R3)) (le_trans (le_max_left _ Rw) hρR)
  have hρ3 : R3 ≤ ρ := le_trans (le_max_right (max R1 R2) R3) (le_trans (le_max_left _ Rw) hρR)
  have hρw : Rw ≤ ρ := le_trans (le_max_right _ Rw) hρR
  have hspeedLe : |speed| * Real.exp (-σ) ≤ δ := by
    have hbound : |speed| * Real.exp (-σ) ≤
        S * (M * ρ * (1 + Real.log ρ) ^ pw) * Real.exp (ρ - c * Real.exp ρ) := by
      simpa [speed, σ, ρ, S, c, f] using hspeed
    have hshape := poleSweep_speed_shape (S := S) (M := M) (t := ρ) (c := c) (pw := pw)
    exact hbound.trans ((le_of_eq hshape).trans (hR1 ρ hρ1))
  have haccelLe : |∑ l : Fin m, νrow l * (deriv (T.path.rate l) u + (T.path.rate l u) ^ 2) *
      Real.exp (T.path.referenceLog l u)| * Real.exp (-σ) ≤ δ := by
    have hbound : |∑ l : Fin m, νrow l * (deriv (T.path.rate l) u + (T.path.rate l u) ^ 2) *
        Real.exp (T.path.referenceLog l u)| * Real.exp (-σ) ≤
        S * (2 * (M * ρ * (1 + Real.log ρ) ^ pw) ^ 2) * Real.exp (ρ - c * Real.exp ρ) := by
      simpa [σ, ρ, S, c, f] using haccel
    have hshape := poleSweep_accel_shape (S := S) (M := M) (t := ρ) (c := c) (pw := pw)
    exact hbound.trans ((le_of_eq hshape).trans (hR2 ρ hρ2))
  have hsqLe : |speed| ^ 2 * Real.exp (-σ) ≤ δ := by
    have hhalf : Real.exp (-σ / 2) ≤ Real.exp (-((c / 2) * Real.exp ρ)) := by
      have hge : c * Real.exp ρ ≤ σ := by
        have hle : -σ ≤ -(c * Real.exp ρ) := by simpa [σ, ρ, c, f] using (Real.exp_le_exp).mp hσ
        linarith
      have hge2 : (c / 2) * Real.exp ρ ≤ σ / 2 := by linarith
      exact Real.exp_le_exp.mpr (by linarith)
    have hsizeLe : |speed| ≤ S * (M * ρ * (1 + Real.log ρ) ^ pw) * Real.exp ρ := by
      simpa [speed, ρ, S, f] using hsize
    have hprod0 : 0 ≤ S * (M * ρ * (1 + Real.log ρ) ^ pw) * Real.exp ρ := by
      have h1ρ : 1 < ρ := by
        have hroom : (T.geometry.room true ⟨0, hm⟩).start < u := by
          rw [T.geometry.common_start]
          exact hu
        simpa [ρ, f] using T.geometry.reference_positive true ⟨0, hm⟩ f u hroom
      have hlog : 0 ≤ 1 + Real.log ρ := by linarith [Real.log_pos h1ρ]
      have hmid : 0 ≤ M * ρ * (1 + Real.log ρ) ^ pw :=
        mul_nonneg (mul_nonneg hM (zero_le_one.trans h1ρ.le)) (pow_nonneg hlog _)
      exact mul_nonneg (mul_nonneg hS0 hmid) (Real.exp_nonneg _)
    have hsmall0 : |speed| * Real.exp (-σ / 2) ≤
        (S * (M * ρ * (1 + Real.log ρ) ^ pw) * Real.exp ρ) *
          Real.exp (-((c / 2) * Real.exp ρ)) :=
      mul_le_mul hsizeLe hhalf (Real.exp_nonneg _) hprod0
    have hjoin : (S * (M * ρ * (1 + Real.log ρ) ^ pw) * Real.exp ρ) *
        Real.exp (-((c / 2) * Real.exp ρ)) =
        (S * M) * (ρ ^ 1 * (1 + Real.log ρ) ^ pw *
          Real.exp (ρ - (c / 2) * Real.exp ρ)) := by
      have hsumexp : Real.exp ρ * Real.exp (-((c / 2) * Real.exp ρ)) =
          Real.exp (ρ - (c / 2) * Real.exp ρ) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      calc (S * (M * ρ * (1 + Real.log ρ) ^ pw) * Real.exp ρ) *
            Real.exp (-((c / 2) * Real.exp ρ))
          = (S * M) * (ρ ^ 1 * (1 + Real.log ρ) ^ pw) *
              (Real.exp ρ * Real.exp (-((c / 2) * Real.exp ρ))) := by
            rw [pow_one]
            ring
        _ = (S * M) * (ρ ^ 1 * (1 + Real.log ρ) ^ pw) *
              Real.exp (ρ - (c / 2) * Real.exp ρ) := by rw [hsumexp]
        _ = (S * M) * (ρ ^ 1 * (1 + Real.log ρ) ^ pw *
              Real.exp (ρ - (c / 2) * Real.exp ρ)) := by ring
    have hsmall : |speed| * Real.exp (-σ / 2) ≤ Real.sqrt δ :=
      hsmall0.trans ((le_of_eq hjoin).trans (hR3 ρ hρ3))
    have hsqmul : (|speed| * Real.exp (-σ / 2)) * (|speed| * Real.exp (-σ / 2)) ≤
        Real.sqrt δ * Real.sqrt δ :=
      mul_self_le_mul_self (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) hsmall
    have hexp : (Real.exp (-σ / 2)) ^ 2 = Real.exp (-σ) := by
      rw [pow_two, ← Real.exp_add]
      ring_nf
    have hleft : (|speed| * Real.exp (-σ / 2)) ^ 2 = |speed| ^ 2 * Real.exp (-σ) := by
      rw [mul_pow, hexp]
    have hright : Real.sqrt δ * Real.sqrt δ = δ := by
      rw [← pow_two, Real.sq_sqrt hδ.le]
    calc |speed| ^ 2 * Real.exp (-σ)
        = (|speed| * Real.exp (-σ / 2)) ^ 2 := by rw [hleft]
      _ = (|speed| * Real.exp (-σ / 2)) * (|speed| * Real.exp (-σ / 2)) := by rw [pow_two]
      _ ≤ Real.sqrt δ * Real.sqrt δ := hsqmul
      _ = δ := hright
  have hweight : Real.exp (-σ) ≤ δ := by
    have hle : Real.exp (-σ) ≤ Real.exp (-(c * Real.exp ρ)) := by
      simpa [σ, ρ, c, f] using hσ
    have hsplit : Real.exp (-(c * Real.exp ρ)) =
        Real.exp (ρ - c * Real.exp ρ) * Real.exp (-ρ) := by
      rw [← Real.exp_add]
      ring_nf
    have hρpos : 0 ≤ ρ := by
      have hroom : (T.geometry.room true ⟨0, hm⟩).start < u := by
        rw [T.geometry.common_start]
        exact hu
      have h1ρ : 1 < ρ := by simpa [ρ, f] using T.geometry.reference_positive true ⟨0, hm⟩ f u hroom
      linarith
    have hexpρ : Real.exp (-ρ) ≤ 1 := by
      have hneg : -ρ ≤ 0 := neg_nonpos.mpr hρpos
      exact (Real.exp_le_exp.mpr hneg).trans (by simp)
    have hdec := hRw ρ hρw
    have hshape : Real.exp (ρ - c * Real.exp ρ) =
        1 * (ρ ^ 0 * (1 + Real.log ρ) ^ 0 * Real.exp (ρ - c * Real.exp ρ)) := by
      simp [pow_zero]
    calc Real.exp (-σ)
        ≤ Real.exp (ρ - c * Real.exp ρ) * Real.exp (-ρ) := by rw [← hsplit]; exact hle
      _ ≤ Real.exp (ρ - c * Real.exp ρ) * 1 :=
          mul_le_mul_of_nonneg_left hexpρ (Real.exp_nonneg _)
      _ = 1 * (ρ ^ 0 * (1 + Real.log ρ) ^ 0 * Real.exp (ρ - c * Real.exp ρ)) := by
          rw [hshape]
          ring
      _ ≤ δ := hdec
  set r : ℝ → ℝ := fun v => Real.exp (-(∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l v)))
  set accel : ℝ := ∑ l : Fin m, νrow l * (deriv (T.path.rate l) u + (T.path.rate l u) ^ 2) *
    Real.exp (T.path.referenceLog l u)
  have hd := poleSweep_exp_neg_sigma_deriv T.path νrow u
  have hident : deriv r = fun v =>
      -(∑ l : Fin m, νrow l * T.path.rate l v * Real.exp (T.path.referenceLog l v)) * r v := by
    funext v
    simpa [r] using (poleSweep_exp_neg_sigma_deriv T.path νrow v).1.deriv
  have hfirst : deriv r u = -speed * r u := by
    simpa [r, speed] using hd.1.deriv
  have hsecond : deriv (deriv r) u = (speed ^ 2 - accel) * r u := by
    rw [hident]
    simpa [r, speed, accel] using hd.2.deriv
  have hrpos : |r u| = r u := abs_of_pos (by simp [r]; exact Real.exp_pos _)
  have h0 : |r u| ≤ δ := by simpa [r, hrpos, σ] using hweight
  have h1 : |deriv r u| ≤ δ := by
    rw [hfirst, abs_mul, abs_neg, hrpos]
    simpa [speed, r, σ] using hspeedLe
  have h2 : |deriv (deriv r) u| ≤ 2 * δ := by
    rw [hsecond, abs_mul, hrpos]
    have hsub : |speed ^ 2 - accel| ≤ speed ^ 2 + |accel| := by
      calc |speed ^ 2 - accel|
          ≤ |speed ^ 2| + |accel| := abs_sub _ _
        _ = speed ^ 2 + |accel| := by rw [abs_of_nonneg (sq_nonneg _)]
    have hmul2 : |speed ^ 2 - accel| * r u ≤ (speed ^ 2 + |accel|) * r u :=
      mul_le_mul_of_nonneg_right hsub (Real.exp_nonneg _)
    have hsplit2 : (speed ^ 2 + |accel|) * r u = speed ^ 2 * r u + |accel| * r u := by ring
    have hsq : speed ^ 2 * r u ≤ δ := by simpa [speed, r, σ, pow_two] using hsqLe
    have hacc : |accel| * r u ≤ δ := by simpa [accel, r, σ] using haccelLe
    have hsum : speed ^ 2 * r u + |accel| * r u ≤ δ + δ := add_le_add hsq hacc
    linarith
  simpa [r] using And.intro h0 (And.intro h1 h2)

/-- On the real column the chart radius and the ordinary jet bounds control every small-slot factor
and its first two derivatives. -/
private theorem poleSweep_factor_jet_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g TC)
    (ν M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {W : PacketRequest m n k b} {pw : ℕ} {εm : VanishingModulus}
        {T : PacketTest F n b W}
        (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
        (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (hε : εm.value u ≤ 1) (s : FastSlot m),
        ‖(smallSlotFactor g (fastChartData A) ν s) (T.ordinary.value (u : ℂ))‖ ≤ B ∧
          ‖deriv (fun v : ℝ => (smallSlotFactor g (fastChartData A) ν s) (T.ordinary.value (v : ℂ))) u‖ ≤
            B ∧
          ‖deriv (deriv (fun v : ℝ =>
            (smallSlotFactor g (fastChartData A) ν s) (T.ordinary.value (v : ℂ)))) u‖ ≤ B := by
  classical
  have hdom : Metric.closedBall (fun i => (b i : ℂ)) κ.radius ⊆ (fastChartData A).ordinaryDomain := by
    intro w hw
    have hw4 : w ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) :=
      Metric.closedBall_subset_ball (by linarith [κ.radius_pos]) hw
    exact κ.ball_inside hw4
  choose Ks hKs using fun s : FastSlot m =>
    (isCompact_closedBall (fun i => (b i : ℂ)) κ.radius).exists_bound_of_continuousOn
      ((smallSlotFactor_analytic g (fastChartData A) ν s).continuousOn.mono hdom)
  set K : ℝ := ∑ s : FastSlot m, |Ks s|
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKs_le : ∀ s : FastSlot m, ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) κ.radius,
      ‖(smallSlotFactor g (fastChartData A) ν s) w‖ ≤ K := by
    intro s w hw
    calc ‖(smallSlotFactor g (fastChartData A) ν s) w‖ ≤ Ks s := hKs s w hw
      _ ≤ |Ks s| := le_abs_self _
      _ ≤ K := Finset.single_le_sum (f := fun s => |Ks s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
  set R : ℝ := κ.radius / 4
  have hR : 0 < R := by
    dsimp [R]
    exact div_pos κ.radius_pos (by norm_num)
  set B : ℝ := K + K / (R / (|M| + 1)) + 2 * K / (R / (|M| + 1)) ^ 2
  have hB0 : 0 ≤ B := by
    dsimp [B]
    positivity
  refine ⟨B, hB0, ?_⟩
  intro W pw εm T hT hm u hu hε s
  let γ : ℝ → ComplexSpace n := fun v => T.ordinary.value (v : ℂ)
  let gC : ComplexSpace n → ℂ := smallSlotFactor g (fastChartData A) ν s
  have htwo : 2 * R = κ.radius / 2 := by
    dsimp [R]
    ring
  have hw : γ u ∈ Metric.ball (fun i => (b i : ℂ)) (κ.radius / 2) := by
    have hreal := poleSweep_reference_mem_ball g TC κ hT hm hu
    rw [← poleSweep_complexify_mem_ball] at hreal
    have hv := poleSweep_ordinary_complexify hT hm hu
    simpa [γ, hv, show complexify b = fun i => (b i : ℂ) by funext i; rfl] using hreal
  have hsub : Metric.ball (γ u) (2 * R) ⊆ (fastChartData A).ordinaryDomain := by
    intro z hz
    have hzw : dist z (γ u) < κ.radius / 2 := by
      rw [htwo] at hz
      exact Metric.mem_ball.mp hz
    have hwb : dist (γ u) (fun i => (b i : ℂ)) < κ.radius / 2 := Metric.mem_ball.mp hw
    have hdist : dist z (fun i => (b i : ℂ)) < κ.radius := by
      have htri := dist_triangle z (γ u) (fun i => (b i : ℂ))
      linarith
    have hwide : z ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) := by
      rw [Metric.mem_ball]
      exact lt_trans hdist (by linarith [κ.radius_pos])
    exact κ.ball_inside hwide
  have hg : AnalyticOnNhd ℂ gC (Metric.ball (γ u) (2 * R)) :=
    (smallSlotFactor_analytic g (fastChartData A) ν s).mono hsub
  have hBnd : ∀ z ∈ Metric.ball (γ u) (2 * R), ‖gC z‖ ≤ K := by
    intro z hz
    have hzw : dist z (γ u) < κ.radius / 2 := by
      rw [htwo] at hz
      exact Metric.mem_ball.mp hz
    have hwb : dist (γ u) (fun i => (b i : ℂ)) < κ.radius / 2 := Metric.mem_ball.mp hw
    have hdist : dist z (fun i => (b i : ℂ)) < κ.radius := by
      have htri := dist_triangle z (γ u) (fun i => (b i : ℂ))
      linarith
    exact hKs_le s z (Metric.mem_closedBall.mpr (le_of_lt hdist))
  have hcoord (v : ℝ) (hv : T.geometry.commonStart < v) (i : Fin n) :
      AnalyticAt ℝ (fun w : ℝ => T.ordinary.value (w : ℂ) i) v :=
    poleSweep_ordinary_coord_analytic hT hm hv i
  have hγ : DifferentiableAt ℝ γ u := by
    rw [differentiableAt_pi]
    intro i
    simpa [γ] using (hcoord u hu i).differentiableAt
  have hγderiv : deriv γ =ᶠ[𝓝 u]
      fun v => fun i => deriv (fun w : ℝ => T.ordinary.value (w : ℂ) i) v := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    have hpi : deriv (fun w : ℝ => T.ordinary.value (w : ℂ)) v =
        fun i => deriv (fun w : ℝ => T.ordinary.value (w : ℂ) i) v := by
      rw [deriv_pi (fun i => (hcoord v hv i).differentiableAt)]
    simpa [γ] using hpi
  have hγ1 : DifferentiableAt ℝ (deriv γ) u := by
    rw [hγderiv.differentiableAt_iff]
    exact differentiableAt_pi.mpr fun i => (hcoord u hu i).deriv.differentiableAt
  have hspeed := poleSweep_ordinary_speed_le hT hm hu
  have hvel : ‖deriv γ u‖ ≤ |M| := by simpa [γ] using hspeed.1
  have hacc : ‖deriv (deriv γ) u‖ ≤ |M| := by simpa [γ] using hspeed.2
  have hnear : deriv (gC ∘ γ) =ᶠ[𝓝 u] fun t => (fderiv ℂ gC (γ t)) (deriv γ t) := by
    filter_upwards [Ioi_mem_nhds hu,
      hγ.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (γ u) (mul_pos (by norm_num : (0 : ℝ) < 2) hR))]
      with t ht htin
    have hγt : DifferentiableAt ℝ γ t := by
      rw [differentiableAt_pi]
      intro i
      simpa [γ] using (hcoord t ht i).differentiableAt
    exact poleSweep_comp_deriv ((hg _ htin).differentiableAt) hγt
  have hg1 : DifferentiableAt ℂ (fderiv ℂ gC) (γ u) := by
    have hcd : ContDiffAt ℂ 2 gC (γ u) :=
      (hg _ (Metric.mem_ball_self (mul_pos (by norm_num : (0 : ℝ) < 2) hR))).contDiffAt
    exact (hcd.fderiv_right_succ).differentiableAt one_ne_zero
  have hcurve := poleSweep_curve_second_le hR hg hBnd hγ hγ1 hnear hg1 hvel hacc
  have hfirstEq := poleSweep_comp_deriv
    ((hg _ (Metric.mem_ball_self (mul_pos (by norm_num : (0 : ℝ) < 2) hR))).differentiableAt) hγ
  have hdir := poleSweep_directional_first_le hR hg hBnd hvel
  have hval : ‖gC (γ u)‖ ≤ K := by
    have hclosed : γ u ∈ Metric.closedBall (fun i => (b i : ℂ)) κ.radius := by
      exact Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le (Metric.mem_ball.mp hw) (by linarith [κ.radius_pos])))
    exact hKs_le s (γ u) hclosed
  have hfirst : ‖deriv (gC ∘ γ) u‖ ≤ K / (R / (|M| + 1)) := by
    rw [hfirstEq]
    simpa [abs_of_nonneg hK0] using hdir
  have hsecond : ‖deriv (deriv (gC ∘ γ)) u‖ ≤ 2 * K / (R / (|M| + 1)) ^ 2 + K / (R / (|M| + 1)) := by
    simpa [abs_of_nonneg hK0] using hcurve
  have hBle : K ≤ B := by
    dsimp [B]
    have h1 : 0 ≤ K / (R / (|M| + 1)) := by positivity
    have h2 : 0 ≤ 2 * K / (R / (|M| + 1)) ^ 2 := by positivity
    linarith
  have hBfirst : K / (R / (|M| + 1)) ≤ B := by
    dsimp [B]
    have h2 : 0 ≤ 2 * K / (R / (|M| + 1)) ^ 2 := by positivity
    linarith
  have hBsecond : 2 * K / (R / (|M| + 1)) ^ 2 + K / (R / (|M| + 1)) ≤ B := by
    dsimp [B]
    linarith
  refine ⟨hval.trans hBle, hfirst.trans hBfirst, hsecond.trans hBsecond⟩

/-- A positive function within `1/8` of `1`, with first two derivatives at most `1/8`, has logarithmic
derivative at most `1/7` and logarithmic second derivative at most `10/49`. -/
private theorem poleSweep_log_jet_le {f : ℝ → ℝ} {u : ℝ}
    (hf : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ f v) (hf1 : DifferentiableAt ℝ (deriv f) u)
    (hclose : |f u - 1| ≤ (1 : ℝ) / 8) (hd1 : |deriv f u| ≤ (1 : ℝ) / 8)
    (hd2 : |deriv (deriv f) u| ≤ (1 : ℝ) / 8) :
    |deriv (fun v => Real.log (f v)) u| ≤ (1 : ℝ) / 7 ∧
      |deriv (deriv (fun v => Real.log (f v))) u| ≤ (10 : ℝ) / 49 := by
  have hfu : DifferentiableAt ℝ f u := hf.self_of_nhds
  have hlo : (7 : ℝ) / 8 ≤ f u := by linarith [abs_sub_le_iff.mp hclose]
  have hhi : f u ≤ (9 : ℝ) / 8 := by linarith [abs_sub_le_iff.mp hclose]
  have hpos : 0 < f u := by linarith
  have hne : f u ≠ 0 := hpos.ne'
  have hident : deriv (fun v => Real.log (f v)) =ᶠ[𝓝 u] fun v => deriv f v / f v := by
    filter_upwards [hf, hfu.continuousAt.eventually_mem (isOpen_compl_singleton.mem_nhds hne)] with v hv hvne
    exact (hv.hasDerivAt.log hvne).deriv
  have hfirst : deriv (fun v => Real.log (f v)) u = deriv f u / f u :=
    (hfu.hasDerivAt.log hne).deriv
  have hfirstLe : |deriv (fun v => Real.log (f v)) u| ≤ (1 : ℝ) / 7 := by
    rw [hfirst, abs_div, abs_of_pos hpos]
    have hmul : |deriv f u| * (7 / 8) ≤ (1 / 8) * f u := by
      have h1 : |deriv f u| * (7 / 8) ≤ (1 / 8) * (7 / 8) :=
        mul_le_mul_of_nonneg_right hd1 (by norm_num)
      have h2 : (1 / 8) * (7 / 8) ≤ (1 / 8) * f u :=
        mul_le_mul_of_nonneg_left hlo (by norm_num)
      linarith
    have hdiv : |deriv f u| / f u ≤ (1 / 8) / (7 / 8) := by
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 7 / 8)]
      linarith
    have hone : (1 : ℝ) / 8 / (7 / 8) = 1 / 7 := by norm_num
    linarith
  have hquot : HasDerivAt (fun v => deriv f v / f v)
      ((deriv (deriv f) u * f u - deriv f u * deriv f u) / f u ^ 2) u :=
    hf1.hasDerivAt.div hfu.hasDerivAt hne
  have hsecondEq : deriv (deriv (fun v => Real.log (f v))) u =
      (deriv (deriv f) u * f u - deriv f u ^ 2) / f u ^ 2 := by
    rw [hident.deriv_eq, hquot.deriv]
    ring
  have hnum : |deriv (deriv f) u * f u - deriv f u ^ 2| ≤ (5 : ℝ) / 32 := by
    have habs : |deriv (deriv f) u * f u - deriv f u ^ 2| ≤
        |deriv (deriv f) u| * |f u| + |deriv f u| ^ 2 := by
      calc |deriv (deriv f) u * f u - deriv f u ^ 2|
          ≤ |deriv (deriv f) u * f u| + |deriv f u ^ 2| := abs_sub _ _
        _ = |deriv (deriv f) u| * |f u| + |deriv f u| ^ 2 := by
            rw [abs_mul, abs_pow]
    have hleft : |deriv (deriv f) u| * |f u| ≤ (1 / 8) * (9 / 8) := by
      rw [abs_of_pos hpos]
      exact mul_le_mul hd2 hhi (by linarith) (by norm_num)
    have hright : |deriv f u| ^ 2 ≤ (1 / 8) ^ 2 := by
      have habs' : |deriv f u| ≤ 1 / 8 := hd1
      have hnn : 0 ≤ |deriv f u| := abs_nonneg _
      exact pow_le_pow_left₀ hnn habs' 2
    have hsum : (1 : ℝ) / 8 * (9 / 8) + (1 / 8) ^ 2 = 5 / 32 := by norm_num
    linarith
  have hden : (49 : ℝ) / 64 ≤ f u ^ 2 := by
    have hsq : ((7 : ℝ) / 8) ^ 2 ≤ f u ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hlo 2
    have heq : ((7 : ℝ) / 8) ^ 2 = 49 / 64 := by norm_num
    linarith
  have hsecondLe : |deriv (deriv (fun v => Real.log (f v))) u| ≤ (10 : ℝ) / 49 := by
    rw [hsecondEq, abs_div, abs_of_pos (pow_pos hpos 2)]
    have hmul : |deriv (deriv f) u * f u - deriv f u ^ 2| * (49 / 64) ≤ (5 / 32) * f u ^ 2 := by
      have h1 : |deriv (deriv f) u * f u - deriv f u ^ 2| * (49 / 64) ≤ (5 / 32) * (49 / 64) :=
        mul_le_mul_of_nonneg_right hnum (by norm_num)
      have h2 : (5 / 32) * (49 / 64) ≤ (5 / 32) * f u ^ 2 :=
        mul_le_mul_of_nonneg_left hden (by norm_num)
      linarith
    have hdiv : |deriv (deriv f) u * f u - deriv f u ^ 2| / f u ^ 2 ≤ (5 / 32) / (49 / 64) := by
      rw [div_le_div_iff₀ (pow_pos hpos 2) (by norm_num : (0 : ℝ) < 49 / 64)]
      linarith
    have hone : (5 : ℝ) / 32 / (49 / 64) = 10 / 49 := by norm_num
    linarith
  exact ⟨hfirstLe, hsecondLe⟩

/-- Logarithms of every node, all compared with one level, together with every gap, are chart comparisons. -/
private theorem poleSweep_threshold_chart (R G : ℝ) :
    ∀ e ∈ (List.ofFn fun i : Fin m => (RateExpression.logarithm i, R)) ++ allGapComparisons m G,
      ChartComparison e := by
  intro e he
  rw [List.mem_append] at he
  rcases he with he | he
  · rw [List.mem_ofFn] at he
    obtain ⟨i, hi⟩ := he
    rw [← hi]
    exact chartComparison_log i R
  · exact chartComparison_mem_allGapComparisons he

/-- A path ready for every logarithm and every gap is past those thresholds. -/
private theorem poleSweep_ready_thresholds {R G u : ℝ} {P : FreePath F}
    (hready : RateThreshold.Ready
      ⟨(List.ofFn fun i : Fin m => (RateExpression.logarithm i, R)) ++ allGapComparisons m G⟩ P u) :
    (∀ i : Fin m, R ≤ P.referenceLog i u) ∧
      (∀ a b : Fin m, a < b → G ≤ P.referenceLog a u - P.referenceLog b u) := by
  constructor
  · intro i
    have hmem : (RateExpression.logarithm i, R) ∈
        (List.ofFn fun j : Fin m => (RateExpression.logarithm j, R)) ++ allGapComparisons m G :=
      List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    exact poleSweep_ready_log hmem hready
  · intro a b hab
    have hgap : (gapExpression a b, G) ∈ allGapComparisons m G := by
      rw [allGapComparisons, List.mem_flatMap]
      refine ⟨a, List.mem_finRange a, ?_⟩
      rw [List.mem_filterMap]
      refine ⟨b, List.mem_finRange b, ?_⟩
      rw [if_pos hab]
    have hmem : (gapExpression a b, G) ∈
        (List.ofFn fun i : Fin m => (RateExpression.logarithm i, R)) ++ allGapComparisons m G :=
      List.mem_append_right _ hgap
    exact poleSweep_ready_gap hmem hready

/-- A real weight times a complex factor keeps the product of their jet bounds. -/
private theorem poleSweep_product_jet_le {r : ℝ → ℝ} {F : ℝ → ℂ} {u δ B : ℝ}
    (hr : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ r v) (hr1 : DifferentiableAt ℝ (deriv r) u)
    (hF : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ F v) (hF1 : DifferentiableAt ℝ (deriv F) u)
    (hr0 : |r u| ≤ δ) (hrd : |deriv r u| ≤ δ) (hrdd : |deriv (deriv r) u| ≤ 2 * δ)
    (hF0 : ‖F u‖ ≤ B) (hFd : ‖deriv F u‖ ≤ B) (hFdd : ‖deriv (deriv F) u‖ ≤ B) :
    let α : ℝ → ℂ := fun v => (r v : ℂ) * F v
    ‖α u‖ ≤ δ * B ∧ ‖deriv α u‖ ≤ 2 * δ * B ∧ ‖deriv (deriv α) u‖ ≤ 5 * δ * B := by
  intro α
  have hru : DifferentiableAt ℝ r u := hr.self_of_nhds
  have hFu : DifferentiableAt ℝ F u := hF.self_of_nhds
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg (r u)) hr0
  have h2δ : 0 ≤ 2 * δ := le_trans (abs_nonneg _) hrdd
  have hfirst : deriv α u = Complex.ofReal (deriv r u) * F u + (r u : ℂ) * deriv F u :=
    (hru.hasDerivAt.ofReal_comp.mul hFu.hasDerivAt).deriv
  have hnear : deriv α =ᶠ[𝓝 u] fun v => Complex.ofReal (deriv r v) * F v + (r v : ℂ) * deriv F v := by
    filter_upwards [hr, hF] with v hrv hFv
    exact ((hrv.hasDerivAt.ofReal_comp).mul hFv.hasDerivAt).deriv
  have hprod1 : HasDerivAt (fun v => Complex.ofReal (deriv r v) * F v)
      (Complex.ofReal (deriv (deriv r) u) * F u + Complex.ofReal (deriv r u) * deriv F u) u :=
    hr1.hasDerivAt.ofReal_comp.mul hFu.hasDerivAt
  have hprod2 : HasDerivAt (fun v => (r v : ℂ) * deriv F v)
      (Complex.ofReal (deriv r u) * deriv F u + (r u : ℂ) * deriv (deriv F) u) u :=
    hru.hasDerivAt.ofReal_comp.mul hF1.hasDerivAt
  have hsumFun : (fun v => Complex.ofReal (deriv r v) * F v + (r v : ℂ) * deriv F v) =
      (fun v => Complex.ofReal (deriv r v) * F v) + fun v => (r v : ℂ) * deriv F v := by
    funext v
    rfl
  have hsecond : deriv (deriv α) u =
      Complex.ofReal (deriv (deriv r) u) * F u + (2 : ℂ) * (Complex.ofReal (deriv r u) * deriv F u) +
        (r u : ℂ) * deriv (deriv F) u := by
    rw [hnear.deriv_eq, hsumFun, (hprod1.add hprod2).deriv]
    ring
  have hval : ‖α u‖ ≤ δ * B := by
    simp only [α]
    calc ‖(r u : ℂ) * F u‖ = |r u| * ‖F u‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ δ * B := mul_le_mul hr0 hF0 (norm_nonneg _) hδ0
  have h1 : ‖deriv α u‖ ≤ 2 * δ * B := by
    rw [hfirst]
    have hsplit : ‖Complex.ofReal (deriv r u) * F u + (r u : ℂ) * deriv F u‖ ≤
        ‖Complex.ofReal (deriv r u) * F u‖ + ‖(r u : ℂ) * deriv F u‖ := norm_add_le _ _
    have hL : ‖Complex.ofReal (deriv r u) * F u‖ ≤ δ * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hrd hF0 (norm_nonneg _) hδ0
    have hR : ‖(r u : ℂ) * deriv F u‖ ≤ δ * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hr0 hFd (norm_nonneg _) hδ0
    linarith
  have h2 : ‖deriv (deriv α) u‖ ≤ 5 * δ * B := by
    rw [hsecond]
    set A : ℂ := Complex.ofReal (deriv (deriv r) u) * F u
    set Cmid : ℂ := (2 : ℂ) * (Complex.ofReal (deriv r u) * deriv F u)
    set Dterm : ℂ := (r u : ℂ) * deriv (deriv F) u
    have hsplit : ‖A + Cmid + Dterm‖ ≤ ‖A‖ + ‖Cmid‖ + ‖Dterm‖ := by
      have hAB : ‖A + Cmid‖ ≤ ‖A‖ + ‖Cmid‖ := norm_add_le _ _
      have hABC : ‖A + Cmid + Dterm‖ ≤ ‖A + Cmid‖ + ‖Dterm‖ := norm_add_le _ _
      linarith
    have hL : ‖A‖ ≤ 2 * δ * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hrdd hF0 (norm_nonneg _) h2δ
    have hM : ‖Cmid‖ ≤ 2 * δ * B := by
      rw [norm_mul]
      have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by simp
      rw [htwo]
      have hinner : ‖Complex.ofReal (deriv r u) * deriv F u‖ = |deriv r u| * ‖deriv F u‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [hinner]
      have hmid : |deriv r u| * ‖deriv F u‖ ≤ δ * B :=
        mul_le_mul hrd hFd (norm_nonneg _) hδ0
      have hmul : 2 * (|deriv r u| * ‖deriv F u‖) ≤ 2 * (δ * B) :=
        mul_le_mul_of_nonneg_left hmid (by norm_num)
      linarith
    have hR : ‖Dterm‖ ≤ δ * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hr0 hFdd (norm_nonneg _) hδ0
    linarith
  exact ⟨hval, h1, h2⟩

/-- A lex shift weight is smooth on the whole line. -/
private theorem poleSweep_shift_weight_smooth (P : FreePath F) (νrow : Space m) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun v => Real.exp (-(∑ l : Fin m, νrow l * Real.exp (P.referenceLog l v)))) := by
  refine ContDiff.exp ?_
  refine ContDiff.neg ?_
  refine ContDiff.sum ?_
  intro l _
  exact contDiff_const.mul ((P.referenceLog_smooth l).exp)

/-- Each small-slot factor is smooth along the real column after the common start. -/
private theorem poleSweep_factor_contDiffAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (_TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g _TC)
    (ν : ℝ) {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (s : FastSlot m) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun v : ℝ => (smallSlotFactor g (fastChartData A) ν s) (T.ordinary.value (v : ℂ))) u := by
  have hbox : T.ordinary.value (u : ℂ) ∈ κ.box := (chartControlledTest_realColumn hT hm hu).2.1
  have hsub := κ.box_sub hbox
  have hmem : T.ordinary.value (u : ℂ) ∈ (fastChartData A).ordinaryDomain :=
    ((MixedChartData.mem_restrict_ordinaryDomain (fastChartData A) κ.radius κ.radius_pos).mp
      hsub.1).1
  have hFan : ContDiffAt ℝ (⊤ : ℕ∞) (smallSlotFactor g (fastChartData A) ν s)
      (T.ordinary.value (u : ℂ)) :=
    ((smallSlotFactor_analytic g (fastChartData A) ν s (T.ordinary.value (u : ℂ)) hmem).restrictScalars
      (𝕜 := ℝ)).contDiffAt
  have hγ : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : ℝ => T.ordinary.value (v : ℂ)) u :=
    (AnalyticAt.pi fun i => poleSweep_ordinary_coord_analytic hT hm hu i).contDiffAt
  exact hFan.fun_comp u hγ

open Classical

/-- One slot argument along the real column, with the early slots removed, has the product jet bound and agrees
with the extracted presentation argument. -/
private theorem poleSweep_argument_jets {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g TC)
    (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ}
    {εm : VanishingModulus} {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (t : Fin (smallBasePres g (fastChartData A) ν hν).count)
    (hshift : |Real.exp (-(∑ l : Fin m, (smallBasePres g (fastChartData A) ν hν).exponent t l *
        Real.exp (T.path.referenceLog l u)))| ≤ δ ∧
      |deriv (fun v => Real.exp (-(∑ l : Fin m, (smallBasePres g (fastChartData A) ν hν).exponent t l *
        Real.exp (T.path.referenceLog l v)))) u| ≤ δ ∧
      |deriv (deriv (fun v => Real.exp (-(∑ l : Fin m,
        (smallBasePres g (fastChartData A) ν hν).exponent t l *
          Real.exp (T.path.referenceLog l v))))) u| ≤ 2 * δ)
    (hfactor : ‖(smallSlotFactor g (fastChartData A) ν
        ((fastSlotEquiv g).symm t).1) (T.ordinary.value (u : ℂ))‖ ≤ B ∧
      ‖deriv (fun v : ℝ => (smallSlotFactor g (fastChartData A) ν
        ((fastSlotEquiv g).symm t).1) (T.ordinary.value (v : ℂ))) u‖ ≤ B ∧
      ‖deriv (deriv (fun v : ℝ => (smallSlotFactor g (fastChartData A) ν
        ((fastSlotEquiv g).symm t).1) (T.ordinary.value (v : ℂ)))) u‖ ≤ B) :
    let P := smallBasePres g (fastChartData A) ν hν
    let r : ℝ → ℝ := fun v =>
      Real.exp (-(∑ l : Fin m, P.exponent t l * Real.exp (T.path.referenceLog l v)))
    let F : ℝ → ℂ := fun v =>
      (smallSlotFactor g (fastChartData A) ν ((fastSlotEquiv g).symm t).1) (T.ordinary.value (v : ℂ))
    let arg : ℝ → ℂ := fun v => if P.Early j t then 0 else (r v : ℂ) * F v
    ‖arg u‖ ≤ δ * B ∧ ‖deriv arg u‖ ≤ 2 * δ * B ∧ ‖deriv (deriv arg) u‖ ≤ 5 * δ * B ∧
      (∀ᶠ v in 𝓝 u, DifferentiableAt ℝ arg v) ∧ DifferentiableAt ℝ (deriv arg) u ∧
      arg u = (P.pointAt j (T.input (u : ℂ))).1 t := by
  classical
  intro P r F arg
  have hrC : ContDiff ℝ (⊤ : ℕ∞) r := by
    simpa [r, P] using poleSweep_shift_weight_smooth T.path (P.exponent t)
  have hFC : ContDiffAt ℝ (⊤ : ℕ∞) F u := by
    simpa [F] using poleSweep_factor_contDiffAt g TC κ ν hT hm hu ((fastSlotEquiv g).symm t).1
  have hr2 : ContDiff ℝ ((2 : ℕ∞) : WithTop ℕ∞) r :=
    hrC.of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by simp)
  have hF2 : ContDiffAt ℝ ((2 : ℕ∞) : WithTop ℕ∞) F u :=
    hFC.of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by simp)
  have hrnear : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ r v :=
    Eventually.of_forall fun _ =>
      (hr2.differentiable (by simp : ((2 : ℕ∞) : WithTop ℕ∞) ≠ 0)).differentiableAt
  have hFnear : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ F v := by
    filter_upwards [hF2.eventually
      (by simp : ((2 : ℕ∞) : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞))] with v hv
    exact hv.differentiableAt (by simp : ((2 : ℕ∞) : WithTop ℕ∞) ≠ 0)
  have hru : DifferentiableAt ℝ r u := hrnear.self_of_nhds
  have hFu : DifferentiableAt ℝ F u := hFnear.self_of_nhds
  have hr1 : DifferentiableAt ℝ (deriv r) u := hr2.differentiable_deriv_two.differentiableAt
  have hF1 : DifferentiableAt ℝ (deriv F) u :=
    (hF2.derivWithin (m := ((1 : ℕ∞) : WithTop ℕ∞))
      (by exact le_rfl :
        ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((2 : ℕ∞) : WithTop ℕ∞))).differentiableAt
      (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≠ 0)
  have hr0 : |r u| ≤ δ := by simpa [r, P] using hshift.1
  have hrd : |deriv r u| ≤ δ := by simpa [r, P] using hshift.2.1
  have hrdd : |deriv (deriv r) u| ≤ 2 * δ := by simpa [r, P] using hshift.2.2
  have hF0 : ‖F u‖ ≤ B := by simpa [F] using hfactor.1
  have hFd : ‖deriv F u‖ ≤ B := by simpa [F] using hfactor.2.1
  have hFdd : ‖deriv (deriv F) u‖ ≤ B := by simpa [F] using hfactor.2.2
  by_cases hE : P.Early j t
  · have harg0 : arg = fun _ => (0 : ℂ) := by
      funext v
      simp [arg, hE]
    have hder0 : deriv arg = fun _ => (0 : ℂ) := by
      funext v
      rw [harg0]
      simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [harg0]
      simpa using mul_nonneg hδ hB
    · rw [hder0]
      simpa using mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ) hB
    · rw [hder0]
      simp [deriv_const]
      exact mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) hδ) hB
    · rw [harg0]
      exact Eventually.of_forall fun _ => differentiableAt_const _
    · rw [hder0]
      exact differentiableAt_const _
    · simp [arg, hE, FlagPresentation.pointAt]
  · have hargFun : arg = fun v => (r v : ℂ) * F v := by
      funext v
      simp [arg, hE]
    have hprod := poleSweep_product_jet_le hrnear hr1 hFnear hF1 hr0 hrd hrdd hF0 hFd hFdd
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hargFun] using hprod.1
    · simpa [hargFun] using hprod.2.1
    · simpa [hargFun] using hprod.2.2
    · have hmulFun : (fun y => (r y : ℂ)) * F = fun v => (r v : ℂ) * F v := by
        funext v
        rfl
      filter_upwards [hrnear, hFnear] with v hrv hFv
      rw [hargFun, ← hmulFun]
      exact (hrv.hasDerivAt.ofReal_comp.mul hFv.hasDerivAt).differentiableAt
    · have hmulFun : (fun y => (r y : ℂ)) * F = fun v => (r v : ℂ) * F v := by
        funext v
        rfl
      have hident : deriv arg =ᶠ[𝓝 u]
          fun v => Complex.ofReal (deriv r v) * F v + (r v : ℂ) * deriv F v := by
        filter_upwards [hrnear, hFnear] with v hrv hFv
        rw [hargFun, ← hmulFun]
        exact (hrv.hasDerivAt.ofReal_comp.mul hFv.hasDerivAt).deriv
      have hsumFun :
          (fun y => Complex.ofReal (deriv r y)) * F + (fun y => (r y : ℂ)) * deriv F =
            fun v => Complex.ofReal (deriv r v) * F v + (r v : ℂ) * deriv F v := by
        funext v
        rfl
      have hformula : DifferentiableAt ℝ
          (fun v => Complex.ofReal (deriv r v) * F v + (r v : ℂ) * deriv F v) u := by
        rw [← hsumFun]
        exact ((hr1.hasDerivAt.ofReal_comp.mul hFu.hasDerivAt).add
          (hru.hasDerivAt.ofReal_comp.mul hF1.hasDerivAt)).differentiableAt
      exact (hident.differentiableAt_iff).mpr hformula
    · have hpt : (P.pointAt j (T.input (u : ℂ))).1 t =
          P.argument t (T.input (u : ℂ)) := by
        simp [FlagPresentation.pointAt, hE]
      rw [hpt]
      have hargdef : P.argument t (T.input (u : ℂ)) =
          flagShiftFrom (fastExtension D) 0 (P.exponent t) (T.input (u : ℂ)) *
            P.factor t (complexOrdinaryPart (T.input (u : ℂ))) := rfl
      rw [hargdef, poleSweep_shift_ofReal g TC κ ν hν hT hm hu (P.exponent t)]
      have hord : complexOrdinaryPart (T.input (u : ℂ)) = T.ordinary.value (u : ℂ) := by
        funext i
        simp [PacketTest.input, complexOrdinaryPart, Fin.append_left]
      have hfac : P.factor t = smallSlotFactor g (fastChartData A) ν
          ((fastSlotEquiv g).symm t).1 := rfl
      rw [hord, hfac]
      simp [arg, hE, r, F, P]

/-- The real part of a clock correction, built from the slot arguments, stays within the summed product bound. -/
private theorem poleSweep_correction_jets {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g TC)
    (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ}
    {εm : VanishingModulus} {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hshift : ∀ t : Fin (smallBasePres g (fastChartData A) ν hν).count,
      |Real.exp (-(∑ l : Fin m, (smallBasePres g (fastChartData A) ν hν).exponent t l *
          Real.exp (T.path.referenceLog l u)))| ≤ δ ∧
        |deriv (fun v => Real.exp (-(∑ l : Fin m,
          (smallBasePres g (fastChartData A) ν hν).exponent t l *
            Real.exp (T.path.referenceLog l v)))) u| ≤ δ ∧
          |deriv (deriv (fun v => Real.exp (-(∑ l : Fin m,
            (smallBasePres g (fastChartData A) ν hν).exponent t l *
              Real.exp (T.path.referenceLog l v))))) u| ≤ 2 * δ)
    (hfactor : ∀ s : FastSlot m,
      ‖(smallSlotFactor g (fastChartData A) ν s) (T.ordinary.value (u : ℂ))‖ ≤ B ∧
        ‖deriv (fun v : ℝ => (smallSlotFactor g (fastChartData A) ν s)
          (T.ordinary.value (v : ℂ))) u‖ ≤ B ∧
          ‖deriv (deriv (fun v : ℝ => (smallSlotFactor g (fastChartData A) ν s)
            (T.ordinary.value (v : ℂ)))) u‖ ≤ B)
    (c : Fin 2) :
    let P := smallBasePres g (fastChartData A) ν hν
    let N : ℝ → ℝ := fun v =>
      (1 + ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        (if P.Early j t then 0 else
          (Real.exp (-(∑ l : Fin m, P.exponent t l * Real.exp (T.path.referenceLog l v))) : ℂ) *
            (smallSlotFactor g (fastChartData A) ν ((fastSlotEquiv g).symm t).1)
              (T.ordinary.value (v : ℂ)))).re
    (∀ᶠ v in 𝓝 u, DifferentiableAt ℝ N v) ∧ DifferentiableAt ℝ (deriv N) u ∧
      |N u - 1| ≤ δ * B * (∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) ∧
      |deriv N u| ≤ 2 * δ * B * (∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) ∧
      |deriv (deriv N) u| ≤
        5 * δ * B * (∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) ∧
      N u = (1 + ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        (P.pointAt j (T.input (u : ℂ))).1 t).re := by
  classical
  intro P N
  let θ : Fin P.count → ℂ := fun t => fastThetaCoeff g c ((fastSlotEquiv g).symm t).1
  let arg : Fin P.count → ℝ → ℂ := fun t v =>
    if P.Early j t then 0 else
      (Real.exp (-(∑ l : Fin m, P.exponent t l * Real.exp (T.path.referenceLog l v))) : ℂ) *
        (smallSlotFactor g (fastChartData A) ν ((fastSlotEquiv g).symm t).1)
          (T.ordinary.value (v : ℂ))
  have harg (t : Fin P.count) :=
    poleSweep_argument_jets g TC κ ν hν j hT hm hu hδ hB t (hshift t)
      (hfactor ((fastSlotEquiv g).symm t).1)
  have hNfun : N = fun v => (1 + ∑ t, θ t * arg t v).re := by
    funext v
    rfl
  set Θ : ℝ := ∑ t, ‖θ t‖
  have hΘ : Θ = ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ := by
    unfold Θ θ
    rfl
  have hterm (t : Fin P.count) :
      ‖arg t u‖ ≤ δ * B ∧ ‖deriv (arg t) u‖ ≤ 2 * δ * B ∧
        ‖deriv (deriv (arg t)) u‖ ≤ 5 * δ * B ∧
        (∀ᶠ v in 𝓝 u, DifferentiableAt ℝ (arg t) v) ∧
        DifferentiableAt ℝ (deriv (arg t)) u := by
    have h := harg t
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  let C : ℝ → ℂ := fun v => 1 + ∑ t, θ t * arg t v
  have hnearC : ∀ᶠ v in 𝓝 u, ∀ t, DifferentiableAt ℝ (arg t) v :=
    eventually_all.mpr fun t => (hterm t).2.2.2.1
  have hsum (v : ℝ) (hv : ∀ t, DifferentiableAt ℝ (arg t) v) :
      HasDerivAt C (∑ t, θ t * deriv (arg t) v) v := by
    have hfun := HasDerivAt.fun_sum (u := Finset.univ) fun t (_ : t ∈ Finset.univ) =>
      (hv t).hasDerivAt.const_mul (θ t)
    simpa [C] using hfun.const_add 1
  have hCu : HasDerivAt C (∑ t, θ t * deriv (arg t) u) u :=
    hsum u fun t => (hterm t).2.2.2.1.self_of_nhds
  have hreFun : Complex.reCLM ∘ C = fun y => (1 + ∑ t, θ t * arg t y).re := by
    funext y
    simp only [Function.comp_def, Complex.reCLM_apply, C]
  have hnearN : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ N v := by
    filter_upwards [hnearC] with v hv
    rw [hNfun]
    exact hreFun ▸ HasDerivAt.differentiableAt
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt v (hsum v hv))
  have hident : deriv N =ᶠ[𝓝 u] fun v => (∑ t, θ t * deriv (arg t) v).re := by
    filter_upwards [hnearC] with v hv
    rw [hNfun, ← hreFun]
    simpa only [Complex.reCLM_apply] using HasDerivAt.deriv
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt v (hsum v hv))
  have hsum2 : HasDerivAt (fun v => ∑ t, θ t * deriv (arg t) v)
      (∑ t, θ t * deriv (deriv (arg t)) u) u :=
    HasDerivAt.fun_sum (u := Finset.univ) fun t (_ : t ∈ Finset.univ) =>
      (hterm t).2.2.2.2.hasDerivAt.const_mul (θ t)
  have hsecond : HasDerivAt (fun v => (∑ t, θ t * deriv (arg t) v).re)
      (∑ t, θ t * deriv (deriv (arg t)) u).re u := by
    simpa only [Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hsum2
  have hDer : DifferentiableAt ℝ (deriv N) u :=
    (hident.differentiableAt_iff).mpr hsecond.differentiableAt
  have hclose : |N u - 1| ≤ δ * B * Θ := by
    have hsub : N u - 1 = (∑ t, θ t * arg t u).re := by
      rw [hNfun]
      simp [Complex.add_re, Complex.one_re]
    rw [hsub]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    have hle : ∑ t, ‖θ t * arg t u‖ ≤ ∑ t, ‖θ t‖ * (δ * B) := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hterm t).1 (norm_nonneg _)
    have hfac : ∑ t, ‖θ t‖ * (δ * B) = Θ * (δ * B) := by
      simpa [Θ] using
        (Finset.sum_mul (Finset.univ : Finset (Fin P.count)) (fun t => ‖θ t‖) (δ * B)).symm
    calc ∑ t, ‖θ t * arg t u‖
        ≤ ∑ t, ‖θ t‖ * (δ * B) := hle
      _ = Θ * (δ * B) := hfac
      _ = δ * B * Θ := by ring
  have hfirst : |deriv N u| ≤ 2 * δ * B * Θ := by
    have hident1 : deriv N u = (∑ t, θ t * deriv (arg t) u).re := by
      rw [hNfun, ← hreFun]
      simpa only [Complex.reCLM_apply] using HasDerivAt.deriv
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hCu)
    rw [hident1]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    have hle : ∑ t, ‖θ t * deriv (arg t) u‖ ≤ ∑ t, ‖θ t‖ * (2 * δ * B) := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hterm t).2.1 (norm_nonneg _)
    have hfac : ∑ t, ‖θ t‖ * (2 * δ * B) = Θ * (2 * δ * B) := by
      simpa [Θ] using
        (Finset.sum_mul (Finset.univ : Finset (Fin P.count)) (fun t => ‖θ t‖) (2 * δ * B)).symm
    calc ∑ t, ‖θ t * deriv (arg t) u‖
        ≤ ∑ t, ‖θ t‖ * (2 * δ * B) := hle
      _ = Θ * (2 * δ * B) := hfac
      _ = 2 * δ * B * Θ := by ring
  have hsecondLe : |deriv (deriv N) u| ≤ 5 * δ * B * Θ := by
    have hdd : deriv (deriv N) u = (∑ t, θ t * deriv (deriv (arg t)) u).re := by
      rw [hident.deriv_eq]
      exact hsecond.deriv
    rw [hdd]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    have hle : ∑ t, ‖θ t * deriv (deriv (arg t)) u‖ ≤ ∑ t, ‖θ t‖ * (5 * δ * B) := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hterm t).2.2.1 (norm_nonneg _)
    have hfac : ∑ t, ‖θ t‖ * (5 * δ * B) = Θ * (5 * δ * B) := by
      simpa [Θ] using
        (Finset.sum_mul (Finset.univ : Finset (Fin P.count)) (fun t => ‖θ t‖) (5 * δ * B)).symm
    calc ∑ t, ‖θ t * deriv (deriv (arg t)) u‖
        ≤ ∑ t, ‖θ t‖ * (5 * δ * B) := hle
      _ = Θ * (5 * δ * B) := hfac
      _ = 5 * δ * B * Θ := by ring
  have hagree : N u = (1 + ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
      (P.pointAt j (T.input (u : ℂ))).1 t).re := by
    have heq : ∀ t, arg t u = (P.pointAt j (T.input (u : ℂ))).1 t := fun t => by
      simpa [arg, P] using (harg t).2.2.2.2.2
    have hsumEq : (∑ t, θ t * arg t u) =
        ∑ t, θ t * (P.pointAt j (T.input (u : ℂ))).1 t := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [heq t]
    have hleft : N u = (1 + ∑ t, θ t * arg t u).re := by
      rw [hNfun]
    rw [hleft]
    have hmid : (1 + ∑ t, θ t * arg t u).re =
        (1 + ∑ t, θ t * (P.pointAt j (T.input (u : ℂ))).1 t).re := by
      apply congrArg Complex.re
      apply congrArg (fun z : ℂ => (1 : ℂ) + z)
      exact hsumEq
    rw [hmid]
    unfold θ
    rfl
  rw [← hΘ]
  exact ⟨hnearN, hDer, hclose, hfirst, hsecondLe, hagree⟩

/-- The real part of a clock correction is smooth along the real column after the common start. -/
private theorem poleSweep_correction_contDiffAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (TC : MixedTreeCoefficients S) (κ : MixedSmallConstants g TC)
    (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ}
    {εm : VanishingModulus} {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (c : Fin 2) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun v =>
        (1 + ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          (if (smallBasePres g (fastChartData A) ν hν).Early j t then 0 else
            (Real.exp (-(∑ l : Fin m,
              (smallBasePres g (fastChartData A) ν hν).exponent t l *
                Real.exp (T.path.referenceLog l v))) : ℂ) *
              (smallSlotFactor g (fastChartData A) ν ((fastSlotEquiv g).symm t).1)
                (T.ordinary.value (v : ℂ)))).re) u := by
  classical
  let P := smallBasePres g (fastChartData A) ν hν
  let θ : Fin P.count → ℂ := fun t => fastThetaCoeff g c ((fastSlotEquiv g).symm t).1
  let arg : Fin P.count → ℝ → ℂ := fun t v =>
    if P.Early j t then 0 else
      (Real.exp (-(∑ l : Fin m, P.exponent t l * Real.exp (T.path.referenceLog l v))) : ℂ) *
        (smallSlotFactor g (fastChartData A) ν ((fastSlotEquiv g).symm t).1)
          (T.ordinary.value (v : ℂ))
  have harg (t : Fin P.count) : ContDiffAt ℝ (⊤ : ℕ∞) (arg t) u := by
    by_cases hE : P.Early j t
    · have harg0 : arg t = fun _ => (0 : ℂ) := by
        funext v
        simp [arg, hE]
      rw [harg0]
      exact contDiffAt_const
    · let r : ℝ → ℝ := fun v =>
        Real.exp (-(∑ l : Fin m, P.exponent t l * Real.exp (T.path.referenceLog l v)))
      let Fv : ℝ → ℂ := fun v =>
        (smallSlotFactor g (fastChartData A) ν ((fastSlotEquiv g).symm t).1)
          (T.ordinary.value (v : ℂ))
      have hr : ContDiff ℝ (⊤ : ℕ∞) r :=
        poleSweep_shift_weight_smooth T.path (P.exponent t)
      have hFv : ContDiffAt ℝ (⊤ : ℕ∞) Fv u :=
        poleSweep_factor_contDiffAt g TC κ ν hT hm hu ((fastSlotEquiv g).symm t).1
      have hrℂ : ContDiff ℝ (⊤ : ℕ∞) (fun v => (r v : ℂ)) :=
        (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp hr
      have hprod : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => (r v : ℂ) * Fv v) u := by
        have hmulFun : (fun v => (r v : ℂ)) * Fv = fun v => (r v : ℂ) * Fv v := by
          funext v
          rfl
        rw [← hmulFun]
        exact hrℂ.contDiffAt.mul hFv
      have hargFun : arg t = fun v => (r v : ℂ) * Fv v := by
        funext v
        simp only [arg, hE, r, Fv]
        rfl
      rw [hargFun]
      exact hprod
  have hterm (t : Fin P.count) : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => θ t * arg t v) u := by
    have hmulFun : (fun _ : ℝ => θ t) * arg t = fun v => θ t * arg t v := by
      funext v
      rfl
    rw [← hmulFun]
    exact contDiffAt_const.mul (harg t)
  have hsum : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => ∑ t, θ t * arg t v) u :=
    ContDiffAt.sum fun t _ => hterm t
  have hC : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => (1 : ℂ) + ∑ t, θ t * arg t v) u :=
    contDiffAt_const.add hsum
  have hre : ContDiff ℝ (⊤ : ℕ∞) (Complex.reCLM : ℂ → ℝ) :=
    Complex.reCLM.contDiff (n := (⊤ : ℕ∞))
  have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
      (Complex.reCLM ∘ fun v => (1 : ℂ) + ∑ t, θ t * arg t v) u :=
    hre.contDiffAt.comp u hC
  have hreFun : Complex.reCLM ∘ (fun v => (1 : ℂ) + ∑ t, θ t * arg t v) =
      fun v => (1 + ∑ t, θ t * arg t v).re := by
    funext v
    rfl
  have hgoal : (fun v => (1 + ∑ t, θ t * arg t v).re) =
      fun v =>
        (1 + ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          (if P.Early j t then 0 else
            (Real.exp (-(∑ l : Fin m, P.exponent t l * Real.exp (T.path.referenceLog l v))) : ℂ) *
              (smallSlotFactor g (fastChartData A) ν ((fastSlotEquiv g).symm t).1)
                (T.ordinary.value (v : ℂ)))).re := by
    funext v
    rfl
  rw [← hgoal, ← hreFun]
  exact hcomp

set_option maxHeartbeats 1000000 in
/-- The real lattice sweeps: on every ready real window after the common start of the rooms of a controlled test, each fixed positive multiple of the real retained ratio is a twice differentiable sweep whose value and speed exceed any prescribed numbers beyond common thresholds, with a curvature constant chosen before those numbers. Source: `08-mixed.tex:611–631,1285–1297,1510–1528`; `02-flags.tex:879–899`. -/
theorem smallPreChart_pole_sweeps {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m),
      g.leadingNode 0 < j →
        j ≤ g.ratioNode →
          ∀ (W : PacketRequest m n k b),
            2 + fastExtraWeight g ≤ W.minimumSideWeight →
              2 ≤ W.jetOrder →
              ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (Mj : ℝ),
                ∃ (Cs : ℝ),
                  0 ≤ Cs ∧
                    ∀ (Xv V : ℝ),
                      ∃ (H : RateThreshold m),
                        (∀ e ∈ H.comparisons, ChartComparison e) ∧
                          ∀ (T : PacketTest F n b W),
                            ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
                              (∀ (l : Fin n) (a : ℕ), 0 < a → a ≤ 2 → ∀ u : ℝ, T.geometry.commonStart < u →
                                (u : ℂ) ∈ T.ordinary.domain →
                                  ‖realJet a (fun v => (T.ordinary.real_reference v l : ℂ)) u‖ ≤ Mj) →
                              ∀ (i : Fin (smallPoleLattices S ν).count) (a_5 L : ℝ),
                                T.geometry.commonStart < a_5 →
                                  (∀ u ∈ Icc a_5 (a_5 + L), H.Ready T.path u) →
                                    ∃ (x : ℝ → ℝ),
                                      Differentiable ℝ x ∧
                                        Differentiable ℝ (deriv x) ∧
                                          ∀ u ∈ Icc a_5 (a_5 + L),
                                            x u =
                                                (smallPoleLattices S ν).multiple i *
                                                  ((fastPoleRatio g (fastExtension D)).value
                                                      ((smallBasePres g (fastChartData A) ν hν).pointAt
                                                        j.val (T.input (Complex.ofReal u)))).re ∧
                                              Xv ≤ x u ∧
                                                V ≤ deriv x u ∧ |deriv (deriv x) u / deriv x u ^ 2| ≤ Cs / x u := by
  classical
  intro ν hν j hjLead hjRatio W _hside hjetOrder M pw εm _Mj
  by_cases hM : 0 < M
  · have hm : 0 < m := by
      have h1 : (g.leadingNode 0).val < j.val := (Fin.lt_def).mp hjLead
      have h2 : j.val < m := j.isLt
      omega
    obtain ⟨cε, hcε⟩ := poleSweep_log_forces_small εm (by norm_num : (0 : ℝ) < 1)
    obtain ⟨Rcurv, hRcurv⟩ := poleSweep_rate_curvature_threshold (M := M) (pw := pw) hM
    obtain ⟨B, hB0, hBspec⟩ := poleSweep_factor_jet_bound g G κ ν M
    let P := smallBasePres g (fastChartData A) ν hν
    let Θc : Fin 2 → ℝ := fun c =>
      ∑ t : Fin P.count, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖
    let Θ : ℝ := Θc 0 + Θc 1
    have hΘnn (c : Fin 2) : 0 ≤ Θc c := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hΘ0 : 0 ≤ Θ := by
      dsimp [Θ]
      linarith [hΘnn 0, hΘnn 1]
    let δ : ℝ := 1 / (40 * (B + 1) * (Θ + 1))
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity
    have hδ0 : 0 ≤ δ := hδ.le
    have hfive : 5 * δ * B * Θ ≤ (1 : ℝ) / 8 := by
      have hden : (0 : ℝ) < 40 * (B + 1) * (Θ + 1) := by positivity
      have hBΘ : B * Θ ≤ (B + 1) * (Θ + 1) := by
        have hdiff : (B + 1) * (Θ + 1) - B * Θ = B + Θ + 1 := by ring
        linarith [hB0, hΘ0]
      have hrewrite : 5 * δ * B * Θ = (5 * B * Θ) / (40 * (B + 1) * (Θ + 1)) := by
        dsimp [δ]
        ring
      rw [hrewrite, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 8)]
      have hL : 5 * B * Θ * 8 = 40 * (B * Θ) := by ring
      have hR : 1 * (40 * (B + 1) * (Θ + 1)) = 40 * ((B + 1) * (Θ + 1)) := by ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left hBΘ (by norm_num)
    have hΘle (c : Fin 2) : Θc c ≤ Θ := by
      fin_cases c <;> dsimp [Θ] <;> linarith [hΘnn 0, hΘnn 1]
    have h5c (c : Fin 2) : 5 * δ * B * Θc c ≤ (1 : ℝ) / 8 := by
      have hnonneg : 0 ≤ 5 * δ * B := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left (hΘle c) hnonneg) hfive
    have h1c (c : Fin 2) : δ * B * Θc c ≤ (1 : ℝ) / 8 := by
      calc δ * B * Θc c
          = 1 * (δ * B * Θc c) := by ring
        _ ≤ 5 * (δ * B * Θc c) :=
            mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 5) (by positivity)
        _ = 5 * δ * B * Θc c := by ring
        _ ≤ 1 / 8 := h5c c
    have h2c (c : Fin 2) : 2 * δ * B * Θc c ≤ (1 : ℝ) / 8 := by
      calc 2 * δ * B * Θc c
          = 2 * (δ * B * Θc c) := by ring
        _ ≤ 5 * (δ * B * Θc c) :=
            mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 5) (by positivity)
        _ = 5 * δ * B * Θc c := by ring
        _ ≤ 1 / 8 := h5c c
    have hslotRaw : ∀ t : Fin P.count, ∃ R G : ℝ, 0 ≤ G ∧
        ∀ {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
          {W : PacketRequest m n k b} {εm : VanishingModulus} {T : PacketTest F n b W}
          (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
          (hu : T.geometry.commonStart < u) (hε : εm.value u ≤ 1),
          R ≤ T.path.referenceLog
              ⟨flagFirstIndex (P.exponent t), flagFirstIndex_lt_of_pos (P.exponent_positive t)⟩ u →
            (∀ l : Fin m, flagFirstIndex (P.exponent t) < l.val →
              G ≤ T.path.referenceLog
                  ⟨flagFirstIndex (P.exponent t), flagFirstIndex_lt_of_pos (P.exponent_positive t)⟩ u -
                T.path.referenceLog l u) →
            |Real.exp (-(∑ l : Fin m, P.exponent t l * Real.exp (T.path.referenceLog l u)))| ≤ δ ∧
              |deriv (fun v => Real.exp (-(∑ l : Fin m, P.exponent t l *
                Real.exp (T.path.referenceLog l v)))) u| ≤ δ ∧
              |deriv (deriv (fun v => Real.exp (-(∑ l : Fin m, P.exponent t l *
                Real.exp (T.path.referenceLog l v))))) u| ≤ 2 * δ :=
      fun t => poleSweep_shift_jets_uniform (le_of_lt hM) (P.exponent t) (P.exponent_positive t) hδ
    choose Rslot Gslot hslot using hslotRaw
    let Rslots : ℝ := ∑ t : Fin P.count, max (Rslot t) 0
    let Gslots : ℝ := ∑ t : Fin P.count, Gslot t
    have hRdom (t : Fin P.count) : Rslot t ≤ Rslots :=
      le_trans (le_max_left (Rslot t) 0)
        (Finset.single_le_sum (fun s _ => le_max_right (Rslot s) (0 : ℝ)) (Finset.mem_univ t))
    have hGdom (t : Fin P.count) : Gslot t ≤ Gslots :=
      Finset.single_le_sum (fun s _ => (hslot s).1) (Finset.mem_univ t)
    have hbg0 : 0 ≤ κ.backgroundBound :=
      (norm_nonneg _).trans (κ.box_background _ κ.germ_mem_box (g.leadingNode 0))
    let Cφ : ℝ :=
      3 * (2 * |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) ^ 2 + |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)))
    let c0 : ℝ := g.leadingCoeff 0 / g.leadingCoeff 1
    have hc0 : 0 < c0 := by
      dsimp [c0]
      exact div_pos (by simpa [MixedUnbalancedGeometry.leadingCoeff] using g.leading_pos 0)
        (by simpa [MixedUnbalancedGeometry.leadingCoeff] using g.leading_pos 1)
    let cpos : ℝ := c0 * Real.exp (-3 * κ.backgroundBound) * (7 / 9)
    have hcpos : 0 < cpos := by
      dsimp [cpos]
      exact mul_pos (mul_pos hc0 (Real.exp_pos _)) (by norm_num)
    let Rphase1 : ℝ := 4 * M * (3 * M + 1)
    let Rphase2 : ℝ := M * Real.sqrt (8 * (Cφ + 1))
    refine ⟨2, by norm_num, ?_⟩
    intro Xv V
    let Rval : ℝ := if Xv ≤ 0 then 0 else Real.log (Xv / cpos)
    let Rspeed : ℝ := if V ≤ 0 then 1 else max 1 (Real.log (V * M * 4 / (3 * cpos)))
    let R0 : ℝ := max cε Rcurv
    let R1 : ℝ := max R0 Rslots
    let R2 : ℝ := max Rphase1 Rphase2
    let Rbase : ℝ := max R1 R2
    let R3 : ℝ := max Rbase Rval
    let Rall : ℝ := max R3 Rspeed
    have hbase_le (X : ℝ) (hX : X ≤ Rbase) : X ≤ Rall :=
      le_trans (le_trans hX (le_max_left Rbase Rval)) (le_max_left R3 Rspeed)
    have hcεR : cε ≤ Rall :=
      hbase_le cε (le_trans (le_max_left cε Rcurv)
        (le_trans (le_max_left R0 Rslots) (le_max_left R1 R2)))
    have hcurvR : Rcurv ≤ Rall :=
      hbase_le Rcurv (le_trans (le_max_right cε Rcurv)
        (le_trans (le_max_left R0 Rslots) (le_max_left R1 R2)))
    have hslotsR : Rslots ≤ Rall :=
      hbase_le Rslots (le_trans (le_max_right R0 Rslots) (le_max_left R1 R2))
    have hphase1R : Rphase1 ≤ Rall :=
      hbase_le Rphase1 (le_trans (le_max_left Rphase1 Rphase2) (le_max_right R1 R2))
    have hphase2R : Rphase2 ≤ Rall :=
      hbase_le Rphase2 (le_trans (le_max_right Rphase1 Rphase2) (le_max_right R1 R2))
    have hvalR : Rval ≤ Rall := le_trans (le_max_right Rbase Rval) (le_max_left R3 Rspeed)
    have hspeedR : Rspeed ≤ Rall := le_max_right R3 Rspeed
    let H : RateThreshold m :=
      ⟨(List.ofFn fun i : Fin m => (RateExpression.logarithm i, Rall)) ++ allGapComparisons m Gslots⟩
    refine ⟨H, ?_, ?_⟩
    · intro e he
      exact poleSweep_threshold_chart Rall Gslots e (by simpa [H] using he)
    · intro T hT _hMj i a5 L ha5 hready
      by_cases hLab : a5 ≤ a5 + L
      · let Nfun : ℝ → ℝ := fun v =>
          (1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
            (if P.Early j.val t then 0 else
              (Real.exp (-(∑ l : Fin m, P.exponent t l * Real.exp (T.path.referenceLog l v))) : ℂ) *
                (smallSlotFactor g (fastChartData A) ν ((fastSlotEquiv g).symm t).1)
                  (T.ordinary.value (v : ℂ)))).re
        let Dfun : ℝ → ℝ := fun v =>
          (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 *
            (if P.Early j.val t then 0 else
              (Real.exp (-(∑ l : Fin m, P.exponent t l * Real.exp (T.path.referenceLog l v))) : ℂ) *
                (smallSlotFactor g (fastChartData A) ν ((fastSlotEquiv g).symm t).1)
                  (T.ordinary.value (v : ℂ)))).re
        let Lfun : ℝ → ℝ := T.path.referenceLog g.ratioNode
        let φfun : ℝ → ℝ := fun v =>
          T.path.referenceBackground v (g.leadingNode 0) -
            T.path.referenceBackground v (g.leadingNode 1) -
            T.path.referenceBackground v g.ratioNode
        let logN : ℝ → ℝ := fun v => Real.log (Nfun v)
        let logD : ℝ → ℝ := fun v => Real.log (Dfun v)
        let phase : ℝ → ℝ := ((Lfun + φfun) + logN) - logD
        have hNcd : ∀ v, T.geometry.commonStart < v → ContDiffAt ℝ (⊤ : ℕ∞) Nfun v := by
          intro v hv
          exact poleSweep_correction_contDiffAt g G κ ν hν j.val hT hm hv 0
        have hDcd : ∀ v, T.geometry.commonStart < v → ContDiffAt ℝ (⊤ : ℕ∞) Dfun v := by
          intro v hv
          exact poleSweep_correction_contDiffAt g G κ ν hν j.val hT hm hv 1
        let Ω : Set ℝ :=
          {v | T.geometry.commonStart < v} ∩ Nfun ⁻¹' Ioi (1 / 2) ∩ Dfun ⁻¹' Ioi (1 / 2)
        have hΩopen : IsOpen Ω := by
          rw [isOpen_iff_mem_nhds]
          intro v hv
          have hNc : ContinuousAt Nfun v := (hNcd v hv.1.1).continuousAt
          have hDc : ContinuousAt Dfun v := (hDcd v hv.1.1).continuousAt
          refine Filter.mem_of_superset
            (Filter.inter_mem (Filter.inter_mem (Ioi_mem_nhds hv.1.1)
              (hNc.preimage_mem_nhds (isOpen_Ioi.mem_nhds hv.1.2)))
              (hDc.preimage_mem_nhds (isOpen_Ioi.mem_nhds hv.2))) ?_
          intro w hw
          exact hw
        have htwo : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
        have hLtop : ContDiff ℝ (⊤ : ℕ∞) Lfun := T.path.referenceLog_smooth g.ratioNode
        have hL2 : ContDiff ℝ 2 Lfun := hLtop.of_le htwo
        have hcoord (l : Fin m) :
            ContDiff ℝ (⊤ : ℕ∞) (fun v => T.path.referenceBackground v l) :=
          (contDiff_apply ℝ ℝ l).comp T.path.referenceBackground_smooth
        have hφtop : ContDiff ℝ (⊤ : ℕ∞) φfun := by
          have hEq : φfun = ((fun v => T.path.referenceBackground v (g.leadingNode 0)) -
              (fun v => T.path.referenceBackground v (g.leadingNode 1))) -
              fun v => T.path.referenceBackground v g.ratioNode := by
            funext v
            rfl
          rw [hEq]
          exact ((hcoord _).sub (hcoord _)).sub (hcoord _)
        have hφ2 : ContDiff ℝ 2 φfun := hφtop.of_le htwo
        have hL1 : Differentiable ℝ (deriv Lfun) := hL2.differentiable_deriv_two
        have hφ1 : Differentiable ℝ (deriv φfun) := hφ2.differentiable_deriv_two
        have horder2 {f : ℝ → ℝ} {v : ℝ} (hf : ContDiffAt ℝ (⊤ : ℕ∞) f v) :
            ContDiffAt ℝ 2 f v := hf.of_le htwo
        have hderiv1 {f : ℝ → ℝ} {v : ℝ} (hf : ContDiffAt ℝ 2 f v) :
            DifferentiableAt ℝ (deriv f) v :=
          (hf.derivWithin (m := ((1 : ℕ∞) : WithTop ℕ∞))
              (by exact le_rfl :
                ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((2 : ℕ∞) : WithTop ℕ∞))).differentiableAt
            (by simp : ((1 : ℕ∞) : WithTop ℕ∞) ≠ 0)
        have hsplit : ∀ v, v ∈ Ω →
            deriv phase v = deriv Lfun v + deriv φfun v + deriv logN v - deriv logD v := by
          intro v hv
          have hNd : DifferentiableAt ℝ Nfun v :=
            (hNcd v hv.1.1).differentiableAt (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
          have hDd : DifferentiableAt ℝ Dfun v :=
            (hDcd v hv.1.1).differentiableAt (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
          have hlogNd : DifferentiableAt ℝ logN v := hNd.log (ne_of_gt (lt_trans (by norm_num) hv.1.2))
          have hlogDd : DifferentiableAt ℝ logD v := hDd.log (ne_of_gt (lt_trans (by norm_num) hv.2))
          have hLd : DifferentiableAt ℝ Lfun v := (hL2.differentiable (by simp)).differentiableAt
          have hφd : DifferentiableAt ℝ φfun v := (hφ2.differentiable (by simp)).differentiableAt
          simpa [phase] using
            (((hLd.hasDerivAt.add hφd.hasDerivAt).add hlogNd.hasDerivAt).sub hlogDd.hasDerivAt).deriv
        have hOn : ContDiffOn ℝ 2 phase Ω := by
          rw [hΩopen.contDiffOn_iff]
          intro v hv
          have hN2 := horder2 (hNcd v hv.1.1)
          have hD2 := horder2 (hDcd v hv.1.1)
          have hlogN2 : ContDiffAt ℝ 2 logN v :=
            hN2.log (ne_of_gt (lt_trans (by norm_num) hv.1.2))
          have hlogD2 : ContDiffAt ℝ 2 logD v :=
            hD2.log (ne_of_gt (lt_trans (by norm_num) hv.2))
          have hEq : phase = ((Lfun + φfun) + logN) - logD := rfl
          rw [hEq]
          exact ((hL2.contDiffAt.add hφ2.contDiffAt).add hlogN2).sub hlogD2
        have hjetT : 2 ≤ T.geometry.jetOrder :=
          le_trans hjetOrder (le_trans (Nat.le_add_right _ _) T.geometry_order)
        have hnum : ∀ u ∈ Icc a5 (a5 + L),
            |Nfun u - 1| ≤ (1 : ℝ) / 8 ∧ |Dfun u - 1| ≤ (1 : ℝ) / 8 ∧
            |deriv logN u| ≤ (1 : ℝ) / 7 ∧ |deriv (deriv logN) u| ≤ (10 : ℝ) / 49 ∧
            |deriv logD u| ≤ (1 : ℝ) / 7 ∧ |deriv (deriv logD) u| ≤ (10 : ℝ) / 49 ∧
            |deriv φfun u| ≤ 3 * M ∧ |deriv (deriv φfun) u| ≤ Cφ ∧
            |deriv (deriv Lfun) u| ≤ (1 / 8) * (deriv Lfun u) ^ 2 ∧
            Lfun u / M ≤ deriv Lfun u ∧
            Nfun u = (1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
              (P.pointAt j.val (T.input (u : ℂ))).1 t).re ∧
            Dfun u = (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 *
              (P.pointAt j.val (T.input (u : ℂ))).1 t).re := by
          intro u hu
          have hu0 : T.geometry.commonStart < u := lt_of_lt_of_le ha5 (mem_Icc.mp hu).1
          have hthr := poleSweep_ready_thresholds (by simpa [H] using hready u hu)
          have hstart : T.path.start < u := lt_of_le_of_lt T.geometry.path_start hu0
          have hε : εm.value u ≤ 1 := hcε u <| by
            rw [← T.path.smallest_log u hstart]
            exact le_trans hcεR (hthr.1 T.path.smallestNode)
          have hshift : ∀ t : Fin P.count,
              |Real.exp (-(∑ l : Fin m, (smallBasePres g (fastChartData A) ν hν).exponent t l *
                  Real.exp (T.path.referenceLog l u)))| ≤ δ ∧
                |deriv (fun v => Real.exp (-(∑ l : Fin m,
                    (smallBasePres g (fastChartData A) ν hν).exponent t l *
                      Real.exp (T.path.referenceLog l v)))) u| ≤ δ ∧
                  |deriv (deriv (fun v => Real.exp (-(∑ l : Fin m,
                      (smallBasePres g (fastChartData A) ν hν).exponent t l *
                        Real.exp (T.path.referenceLog l v))))) u| ≤ 2 * δ := by
            intro t
            refine (hslot t).2 hT hm hu0 hε ?_ ?_
            · exact le_trans (le_trans (hRdom t) hslotsR) (hthr.1 _)
            · intro l hl
              have hlt : (⟨flagFirstIndex (P.exponent t),
                  flagFirstIndex_lt_of_pos (P.exponent_positive t)⟩ : Fin m) < l := by
                rw [Fin.lt_def]
                exact hl
              exact le_trans (hGdom t) (hthr.2 _ _ hlt)
          have hfactor : ∀ s : FastSlot m,
              ‖(smallSlotFactor g (fastChartData A) ν s) (T.ordinary.value (u : ℂ))‖ ≤ B ∧
                ‖deriv (fun v : ℝ => (smallSlotFactor g (fastChartData A) ν s)
                  (T.ordinary.value (v : ℂ))) u‖ ≤ B ∧
                  ‖deriv (deriv (fun v : ℝ => (smallSlotFactor g (fastChartData A) ν s)
                    (T.ordinary.value (v : ℂ)))) u‖ ≤ B :=
            fun s => hBspec hT hm hu0 hε s
          have hcorrN := poleSweep_correction_jets g G κ ν hν j.val hT hm hu0 hδ0 hB0 hshift hfactor 0
          have hcorrD := poleSweep_correction_jets g G κ ν hν j.val hT hm hu0 hδ0 hB0 hshift hfactor 1
          dsimp only at hcorrN hcorrD
          rcases hcorrN with ⟨hnearN, hDerN, hcloseN, hfirstN, hsecondN, hagreeN⟩
          rcases hcorrD with ⟨hnearD, hDerD, hcloseD, hfirstD, hsecondD, hagreeD⟩
          have hcloseN8 : |Nfun u - 1| ≤ (1 : ℝ) / 8 := le_trans hcloseN (h1c 0)
          have hfirstN8 : |deriv Nfun u| ≤ (1 : ℝ) / 8 := le_trans hfirstN (h2c 0)
          have hsecondN8 : |deriv (deriv Nfun) u| ≤ (1 : ℝ) / 8 := le_trans hsecondN (h5c 0)
          have hcloseD8 : |Dfun u - 1| ≤ (1 : ℝ) / 8 := le_trans hcloseD (h1c 1)
          have hfirstD8 : |deriv Dfun u| ≤ (1 : ℝ) / 8 := le_trans hfirstD (h2c 1)
          have hsecondD8 : |deriv (deriv Dfun) u| ≤ (1 : ℝ) / 8 := le_trans hsecondD (h5c 1)
          have hlogNb := poleSweep_log_jet_le hnearN hDerN hcloseN8 hfirstN8 hsecondN8
          have hlogDb := poleSweep_log_jet_le hnearD hDerD hcloseD8 hfirstD8 hsecondD8
          have hφjet := poleSweep_unitPhase_jet_le g G κ hT hm hu0 hε
          dsimp only at hφjet
          have hrate2 := hRcurv hT hm hu0 g.ratioNode hjetT (le_trans hcurvR (hthr.1 g.ratioNode))
          have hrate1 := poleSweep_rate_lower hT hu0 g.ratioNode
          have hrateFun : T.path.rate g.ratioNode = deriv Lfun := by
            funext v
            rfl
          have hL'' : |deriv (deriv Lfun) u| ≤ (1 / 8) * (deriv Lfun u) ^ 2 := by
            rw [← hrateFun]
            exact hrate2
          have hL' : Lfun u / M ≤ deriv Lfun u := by
            rw [← hrateFun]
            simpa [Lfun] using hrate1
          exact ⟨hcloseN8, hcloseD8, hlogNb.1, hlogNb.2, hlogDb.1, hlogDb.2,
            by simpa [φfun] using hφjet.1, by simpa [φfun, Cφ] using hφjet.2,
            hL'', hL', hagreeN, hagreeD⟩
        have hsub : Icc a5 (a5 + L) ⊆ Ω := by
          intro u hu
          have hu0 : T.geometry.commonStart < u := lt_of_lt_of_le ha5 (mem_Icc.mp hu).1
          rcases hnum u hu with ⟨hN8, hD8, -⟩
          have hNgt : 1 / 2 < Nfun u := by linarith [abs_le.mp hN8]
          have hDgt : 1 / 2 < Dfun u := by linarith [abs_le.mp hD8]
          exact ⟨⟨hu0, hNgt⟩, hDgt⟩
        obtain ⟨Fext, hFd, hFd', hExt⟩ :=
          exists_twice_differentiable_extension hΩopen hLab hsub hOn
        let c : ℝ := (smallPoleLattices S ν).multiple i * c0
        have hc : 0 < c :=
          mul_pos ((smallPoleLattices S ν).multiple_positive i) hc0
        let x : ℝ → ℝ := fun v => c * Real.exp (Fext v)
        have hxdiff : Differentiable ℝ x := fun v => (hFd v).exp.const_mul c
        have hxdiff' : Differentiable ℝ (deriv x) := by
          have hform : deriv x = fun v => c * Real.exp (Fext v) * deriv Fext v :=
            funext fun v => sweep_exp_deriv c Fext hFd v
          rw [hform]
          intro v
          exact ((hFd v).exp.const_mul c).mul (hFd' v)
        refine ⟨x, hxdiff, hxdiff', ?_⟩
        intro u hu
        have hu0 : T.geometry.commonStart < u := lt_of_lt_of_le ha5 (mem_Icc.mp hu).1
        have hthr := poleSweep_ready_thresholds (by simpa [H] using hready u hu)
        rcases hnum u hu with ⟨hN8, hD8, hlogN1, hlogN2, hlogD1, hlogD2, hφ1b, hφ2b, hL2b, hL1b,
          hagreeN, hagreeD⟩
        have hLu : Rall ≤ Lfun u := hthr.1 g.ratioNode
        have hLpos : 1 < Lfun u := by
          have hroom : (T.geometry.room true g.ratioNode).start < u := by
            rw [T.geometry.common_start]
            exact hu0
          simpa [Lfun] using
            T.geometry.reference_positive true g.ratioNode g.ratioNode u hroom
        have hLnn : (0 : ℝ) ≤ Lfun u := le_trans zero_le_one (le_of_lt hLpos)
        have hΛpos : 0 < deriv Lfun u :=
          lt_of_lt_of_le (div_pos (by linarith) hM) hL1b
        have hphase1 : (3 / 4) * deriv Lfun u ≤ deriv phase u := by
          have huΩ : u ∈ Ω := hsub hu
          have hsplit_u := hsplit u huΩ
          have habs : deriv φfun u + deriv logN u - deriv logD u ≥
              -(|deriv φfun u| + |deriv logN u| + |deriv logD u|) := by
            linarith [neg_abs_le (deriv φfun u), neg_abs_le (deriv logN u),
              neg_le_neg (le_abs_self (deriv logD u))]
          have hsumabs : |deriv φfun u| + |deriv logN u| + |deriv logD u| ≤ 3 * M + 1 := by
            linarith [hφ1b, hlogN1, hlogD1]
          have hlow : deriv phase u ≥ deriv Lfun u - (3 * M + 1) := by
            rw [hsplit_u]
            linarith
          have hΛ4 : 3 * M + 1 ≤ deriv Lfun u / 4 := by
            have hLbig : Rphase1 ≤ Lfun u := le_trans hphase1R hLu
            have hdiv : Rphase1 / M ≤ Lfun u / M := div_le_div_of_nonneg_right hLbig hM.le
            have hid : Rphase1 / M = 4 * (3 * M + 1) := by
              dsimp [Rphase1]
              field_simp [hM.ne']
            have hΛbig : 4 * (3 * M + 1) ≤ deriv Lfun u := by
              rw [← hid]
              exact le_trans hdiv hL1b
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]
            exact hΛbig
          linarith
        have hphase'' : |deriv (deriv phase) u| ≤ (deriv phase u) ^ 2 := by
          have huΩ : u ∈ Ω := hsub hu
          have hnear : deriv phase =ᶠ[𝓝 u] fun v =>
              deriv Lfun v + deriv φfun v + deriv logN v - deriv logD v := by
            filter_upwards [hΩopen.mem_nhds huΩ] with v hv
            exact hsplit v hv
          have hlogN1d : DifferentiableAt ℝ (deriv logN) u :=
            hderiv1 (horder2 (hNcd u hu0) |>.log (ne_of_gt (by linarith [abs_le.mp hN8])))
          have hlogD1d : DifferentiableAt ℝ (deriv logD) u :=
            hderiv1 (horder2 (hDcd u hu0) |>.log (ne_of_gt (by linarith [abs_le.mp hD8])))
          have hsec : deriv (deriv phase) u =
              deriv (deriv Lfun) u + deriv (deriv φfun) u + deriv (deriv logN) u -
                deriv (deriv logD) u := by
            rw [hnear.deriv_eq]
            exact (((hL1.differentiableAt.hasDerivAt.add hφ1.differentiableAt.hasDerivAt).add
              hlogN1d.hasDerivAt).sub hlogD1d.hasDerivAt).deriv
          have habs : |deriv (deriv phase) u| ≤
              |deriv (deriv Lfun) u| + |deriv (deriv φfun) u| +
                |deriv (deriv logN) u| + |deriv (deriv logD) u| := by
            rw [hsec]
            have hsubAbs := abs_sub
              (deriv (deriv Lfun) u + deriv (deriv φfun) u + deriv (deriv logN) u)
              (deriv (deriv logD) u)
            have hsumAbs := abs_add_le
              (deriv (deriv Lfun) u + deriv (deriv φfun) u)
              (deriv (deriv logN) u)
            have hpairAbs := abs_add_le (deriv (deriv Lfun) u) (deriv (deriv φfun) u)
            linarith [hsubAbs, hsumAbs, hpairAbs]
          have hC : Cφ + 1 ≤ (1 / 8) * (deriv Lfun u) ^ 2 := by
            have hCφ : 0 ≤ Cφ := by
              dsimp [Cφ]
              have hr4 : 0 < κ.radius / 4 / (|M| + 1) := div_pos (div_pos κ.radius_pos (by norm_num)) (by positivity)
              positivity
            have hLbig : Rphase2 ≤ Lfun u := le_trans hphase2R hLu
            have hroot : Real.sqrt (8 * (Cφ + 1)) ≤ Lfun u / M := by
              rw [le_div_iff₀ hM, mul_comm]
              dsimp [Rphase2] at hLbig
              exact hLbig
            have hsq : 8 * (Cφ + 1) ≤ (Lfun u / M) ^ 2 := by
              have hmul := mul_self_le_mul_self (Real.sqrt_nonneg _) hroot
              rw [Real.mul_self_sqrt (by linarith [hCφ] : 0 ≤ 8 * (Cφ + 1))] at hmul
              simpa [pow_two] using hmul
            have hΛsq : (Lfun u / M) ^ 2 ≤ (deriv Lfun u) ^ 2 := by
              have hnn : 0 ≤ Lfun u / M := div_nonneg hLnn hM.le
              exact (sq_le_sq₀ hnn hΛpos.le).mpr hL1b
            have h8 : 8 * (Cφ + 1) ≤ (deriv Lfun u) ^ 2 := le_trans hsq hΛsq
            calc Cφ + 1
                = (8 * (Cφ + 1)) / 8 := by ring
              _ ≤ (deriv Lfun u) ^ 2 / 8 :=
                  div_le_div_of_nonneg_right h8 (by norm_num)
              _ = (1 / 8) * (deriv Lfun u) ^ 2 := by ring
          have hpiece : |deriv (deriv Lfun) u| + |deriv (deriv φfun) u| +
              |deriv (deriv logN) u| + |deriv (deriv logD) u| ≤
              (1 / 4) * (deriv Lfun u) ^ 2 := by
            have hlogs : (10 : ℝ) / 49 + 10 / 49 ≤ 1 := by norm_num
            calc |deriv (deriv Lfun) u| + |deriv (deriv φfun) u| +
                  |deriv (deriv logN) u| + |deriv (deriv logD) u|
                ≤ (1 / 8) * (deriv Lfun u) ^ 2 + Cφ + (10 / 49) + (10 / 49) := by
                    linarith [hL2b, hφ2b, hlogN2, hlogD2]
              _ ≤ (1 / 8) * (deriv Lfun u) ^ 2 + Cφ + 1 := by linarith [hlogs]
              _ ≤ (1 / 8) * (deriv Lfun u) ^ 2 + (1 / 8) * (deriv Lfun u) ^ 2 := by
                    linarith [hC]
              _ = (1 / 4) * (deriv Lfun u) ^ 2 := by ring
          have hquart : (1 / 4) * (deriv Lfun u) ^ 2 ≤ ((3 / 4) * deriv Lfun u) ^ 2 := by
            have hcoef : (1 : ℝ) / 4 ≤ (3 / 4) ^ 2 := by norm_num
            have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (deriv Lfun u))
            rw [mul_pow]
            exact hmul
          have hsq' : ((3 / 4) * deriv Lfun u) ^ 2 ≤ (deriv phase u) ^ 2 := by
            have hnn : 0 ≤ (3 / 4) * deriv Lfun u := by positivity
            have hmul := mul_self_le_mul_self hnn hphase1
            simpa [pow_two] using hmul
          linarith [habs, hpiece, hquart, hsq']
        have hBn (l : Fin m) : |T.path.referenceBackground u l| ≤ κ.backgroundBound := by
          have hmem := (chartControlledTest_realColumn hT hm hu0).2.1
          have hnorm := κ.box_background (T.ordinary.value (u : ℂ)) hmem l
          rw [poleSweep_background_ofReal g G κ hT hm hu0 l, Complex.norm_real, Real.norm_eq_abs] at hnorm
          exact hnorm
        have hφabs : |φfun u| ≤ 3 * κ.backgroundBound := by
          have hsplitAbs : |φfun u| ≤
              |T.path.referenceBackground u (g.leadingNode 0) -
                T.path.referenceBackground u (g.leadingNode 1)| +
              |T.path.referenceBackground u g.ratioNode| := by
            simpa [φfun] using abs_sub
              (T.path.referenceBackground u (g.leadingNode 0) -
                T.path.referenceBackground u (g.leadingNode 1))
              (T.path.referenceBackground u g.ratioNode)
          have hpair : |T.path.referenceBackground u (g.leadingNode 0) -
              T.path.referenceBackground u (g.leadingNode 1)| ≤
              |T.path.referenceBackground u (g.leadingNode 0)| +
              |T.path.referenceBackground u (g.leadingNode 1)| :=
            abs_sub _ _
          linarith [hsplitAbs, hpair, hBn (g.leadingNode 0), hBn (g.leadingNode 1), hBn g.ratioNode]
        have hφexp : Real.exp (-3 * κ.backgroundBound) ≤ Real.exp (φfun u) := by
          refine Real.exp_le_exp.mpr ?_
          linarith [neg_abs_le (φfun u), hφabs]
        have hNlo : (7 : ℝ) / 8 ≤ Nfun u := by linarith [abs_le.mp hN8]
        have hNhi : Nfun u ≤ (9 : ℝ) / 8 := by linarith [abs_le.mp hN8]
        have hDlo : (7 : ℝ) / 8 ≤ Dfun u := by linarith [abs_le.mp hD8]
        have hDhi : Dfun u ≤ (9 : ℝ) / 8 := by linarith [abs_le.mp hD8]
        have hND : (7 : ℝ) / 9 ≤ Nfun u / Dfun u := by
          have hDpos : 0 < Dfun u := by linarith
          have h1 : (7 / 8) / Dfun u ≤ Nfun u / Dfun u :=
            div_le_div_of_nonneg_right hNlo hDpos.le
          have h2 : (7 / 8) / (9 / 8) ≤ (7 / 8) / Dfun u :=
            div_le_div_of_nonneg_left (by norm_num) hDpos hDhi
          have h79 : (7 : ℝ) / 8 / (9 / 8) = 7 / 9 := by norm_num
          linarith
        have hden : 1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 *
            (P.pointAt j.val (T.input (u : ℂ))).1 t ≠ 0 := by
          have him := poleSweep_correctionSum_im g G κ ν hν hT hm hu0 1 j.val
          have him0 : (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 *
              (P.pointAt j.val (T.input (u : ℂ))).1 t).im = 0 := by
            simpa only [Complex.add_im, Complex.one_im, zero_add, P] using him
          rw [poleSweep_eq_ofReal him0, ← hagreeD]
          exact Complex.ofReal_ne_zero.mpr (by linarith)
        have hvalue := poleSweep_value_re g G κ ν hν j (Fin.le_def.mp hjRatio) hT hm hu0 hden
        have hunit := poleSweep_unit_re_eq g G κ hT hm hu0
        have hxid : x u = (smallPoleLattices S ν).multiple i *
            ((fastPoleRatio g (fastExtension D)).value
              (P.pointAt j.val (T.input (Complex.ofReal u)))).re := by
          have hFu : Fext u = phase u := (hExt u hu).1
          have hxu : x u = c * Real.exp (Fext u) := rfl
          rw [hxu, hFu, hvalue, hunit, ← hagreeN, ← hagreeD]
          have hexp : Real.exp (phase u) =
              Real.exp (Lfun u) * Real.exp (φfun u) * (Nfun u / Dfun u) := by
            have hlog : Real.exp (logN u - logD u) = Nfun u / Dfun u := by
              rw [Real.exp_sub, Real.exp_log (by linarith), Real.exp_log (by linarith)]
            calc Real.exp (phase u)
                = Real.exp (Lfun u + φfun u + logN u - logD u) := by
                    simp [phase]
              _ = Real.exp (Lfun u + φfun u) * Real.exp (logN u - logD u) := by
                    rw [← Real.exp_add]
                    congr 1
                    ring
              _ = Real.exp (Lfun u) * Real.exp (φfun u) * (Nfun u / Dfun u) := by
                    rw [Real.exp_add, hlog]
          have hmul : c = (smallPoleLattices S ν).multiple i * c0 := rfl
          rw [hexp, hmul]
          ring
        have hxlow : cpos * Real.exp (Lfun u) ≤ x u := by
          rw [hxid, hvalue, hunit, ← hagreeN, ← hagreeD]
          have hmul1 : (1 : ℝ) ≤ (smallPoleLattices S ν).multiple i := by
            simp only [smallPoleLattices]
            have : (0 : ℝ) ≤ (i.val : ℝ) := by positivity
            linarith
          have hprod : c0 * Real.exp (-3 * κ.backgroundBound) * (7 / 9) * Real.exp (Lfun u) ≤
              (smallPoleLattices S ν).multiple i * (Real.exp (Lfun u) *
                (c0 * Real.exp (φfun u)) * (Nfun u / Dfun u)) := by
            have hmain : c0 * Real.exp (-3 * κ.backgroundBound) * (7 / 9) ≤
                (smallPoleLattices S ν).multiple i * (c0 * Real.exp (φfun u) * (Nfun u / Dfun u)) := by
              have hφmul : c0 * Real.exp (-3 * κ.backgroundBound) ≤ c0 * Real.exp (φfun u) :=
                mul_le_mul_of_nonneg_left hφexp hc0.le
              have h1 : c0 * Real.exp (-3 * κ.backgroundBound) * (7 / 9) ≤
                  c0 * Real.exp (φfun u) * (7 / 9) :=
                mul_le_mul_of_nonneg_right hφmul (by norm_num)
              have hφpos : 0 ≤ c0 * Real.exp (φfun u) := by positivity
              have h2 : c0 * Real.exp (φfun u) * (7 / 9) ≤
                  c0 * Real.exp (φfun u) * (Nfun u / Dfun u) :=
                mul_le_mul_of_nonneg_left hND hφpos
              have hbase0 := le_trans h1 h2
              have hnonneg : 0 ≤ c0 * Real.exp (φfun u) * (Nfun u / Dfun u) := by positivity
              have hmul := mul_le_mul_of_nonneg_right hmul1 hnonneg
              have hmul' : c0 * Real.exp (φfun u) * (Nfun u / Dfun u) ≤
                  (smallPoleLattices S ν).multiple i *
                    (c0 * Real.exp (φfun u) * (Nfun u / Dfun u)) := by
                simpa [one_mul] using hmul
              exact le_trans hbase0 hmul'
            calc c0 * Real.exp (-3 * κ.backgroundBound) * (7 / 9) * Real.exp (Lfun u)
                = (c0 * Real.exp (-3 * κ.backgroundBound) * (7 / 9)) * Real.exp (Lfun u) := by ring
              _ ≤ ((smallPoleLattices S ν).multiple i *
                    (c0 * Real.exp (φfun u) * (Nfun u / Dfun u))) * Real.exp (Lfun u) :=
                  mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le
              _ = (smallPoleLattices S ν).multiple i *
                    (Real.exp (Lfun u) * (c0 * Real.exp (φfun u)) * (Nfun u / Dfun u)) := by ring
          simpa [cpos, Lfun, φfun, c0] using hprod
        have hspeed : cpos * Real.exp (Lfun u) * (3 / 4) * (Lfun u / M) ≤ deriv x u := by
          have hx' : deriv x u = x u * deriv phase u := by
            rw [sweep_exp_deriv c Fext hFd u, (hExt u hu).2.1]
          rw [hx']
          have hrate : (3 / 4) * (Lfun u / M) ≤ deriv phase u := by
            calc (3 / 4) * (Lfun u / M)
                ≤ (3 / 4) * deriv Lfun u :=
                  mul_le_mul_of_nonneg_left hL1b (by norm_num)
              _ ≤ deriv phase u := hphase1
          have hrate_nn : 0 ≤ (3 / 4) * (Lfun u / M) :=
            mul_nonneg (by norm_num) (div_nonneg hLnn hM.le)
          have hxnn : 0 ≤ x u :=
            le_trans (mul_nonneg hcpos.le (Real.exp_pos _).le) hxlow
          have hmul := mul_le_mul hxlow hrate hrate_nn hxnn
          calc cpos * Real.exp (Lfun u) * (3 / 4) * (Lfun u / M)
              = (cpos * Real.exp (Lfun u)) * ((3 / 4) * (Lfun u / M)) := by ring
            _ ≤ x u * deriv phase u := hmul
        refine ⟨hxid, ?_, ?_, ?_⟩
        · by_cases hXv : Xv ≤ 0
          · have hxpos : 0 < x u := by
              rw [show x u = c * Real.exp (Fext u) from rfl]
              exact mul_pos hc (Real.exp_pos _)
            linarith
          · have hlog : Real.log (Xv / cpos) ≤ Lfun u := by
              have hR : Rval = Real.log (Xv / cpos) := by
                dsimp [Rval]
                rw [if_neg hXv]
              rw [← hR]
              exact le_trans hvalR hLu
            have hexp : Xv / cpos ≤ Real.exp (Lfun u) :=
              (Real.log_le_iff_le_exp (div_pos (lt_of_not_ge hXv) hcpos)).mp hlog
            have hXv' : Xv ≤ cpos * Real.exp (Lfun u) := by
              have hmul : Xv ≤ Real.exp (Lfun u) * cpos := (div_le_iff₀ hcpos).mp hexp
              exact le_trans hmul (le_of_eq (mul_comm _ _))
            linarith
        · by_cases hV : V ≤ 0
          · have hpos : 0 < deriv x u := by
              have hx' : deriv x u = x u * deriv phase u := by
                rw [sweep_exp_deriv c Fext hFd u, (hExt u hu).2.1]
              rw [hx']
              have hxpos : 0 < x u := by
                rw [show x u = c * Real.exp (Fext u) from rfl]
                exact mul_pos hc (Real.exp_pos _)
              have hdp : 0 < deriv phase u := by linarith [hphase1, hΛpos]
              exact mul_pos hxpos hdp
            linarith
          · have hR : Rspeed = max 1 (Real.log (V * M * 4 / (3 * cpos))) := by
              dsimp [Rspeed]
              rw [if_neg hV]
            have hlog : Real.log (V * M * 4 / (3 * cpos)) ≤ Lfun u := by
              have hle : Real.log (V * M * 4 / (3 * cpos)) ≤ Rspeed := by
                rw [hR]
                exact le_max_right _ _
              exact le_trans hle (le_trans hspeedR hLu)
            have hL1 : (1 : ℝ) ≤ Lfun u := by
              have hle : 1 ≤ Rspeed := by
                rw [hR]
                exact le_max_left _ _
              exact le_trans hle (le_trans hspeedR hLu)
            have hexp : V * M * 4 / (3 * cpos) ≤ Real.exp (Lfun u) :=
              (Real.log_le_iff_le_exp (div_pos
                (mul_pos (mul_pos (lt_of_not_ge hV) hM) (by norm_num : (0 : ℝ) < 4))
                (mul_pos (by norm_num : (0 : ℝ) < 3) hcpos))).mp hlog
            have hVid : V = cpos * (V * M * 4 / (3 * cpos)) * (3 / 4) * (1 / M) := by
              field_simp [hcpos.ne', hM.ne']
            have hstep : cpos * Real.exp (Lfun u) * (3 / 4) * (Lfun u / M) ≥ V := by
              rw [hVid]
              have h1pre : V * M * 4 / (3 * cpos) ≤ Real.exp (Lfun u) := hexp
              have h1mid : (V * M * 4 / (3 * cpos)) * (1 / M) ≤ Real.exp (Lfun u) * (1 / M) :=
                mul_le_mul_of_nonneg_right h1pre (div_nonneg (by norm_num) hM.le)
              have h1left : cpos * ((V * M * 4 / (3 * cpos)) * (1 / M)) ≤
                  cpos * (Real.exp (Lfun u) * (1 / M)) :=
                mul_le_mul_of_nonneg_left h1mid hcpos.le
              have h1 : cpos * (V * M * 4 / (3 * cpos)) * (3 / 4) * (1 / M) ≤
                  cpos * Real.exp (Lfun u) * (3 / 4) * (1 / M) := by
                have hassoc :
                    cpos * (V * M * 4 / (3 * cpos)) * (3 / 4) * (1 / M) =
                      (cpos * ((V * M * 4 / (3 * cpos)) * (1 / M))) * (3 / 4) := by ring
                have hassoc2 :
                    cpos * Real.exp (Lfun u) * (3 / 4) * (1 / M) =
                      (cpos * (Real.exp (Lfun u) * (1 / M))) * (3 / 4) := by ring
                rw [hassoc, hassoc2]
                exact mul_le_mul_of_nonneg_right h1left (by norm_num)
              have h2pre : (1 : ℝ) / M ≤ Lfun u / M :=
                div_le_div_of_nonneg_right hL1 hM.le
              have h2mid : ((3 : ℝ) / 4) * (1 / M) ≤ (3 / 4) * (Lfun u / M) :=
                mul_le_mul_of_nonneg_left h2pre (by norm_num)
              have h2left : (cpos * Real.exp (Lfun u)) * ((3 / 4) * (1 / M)) ≤
                  (cpos * Real.exp (Lfun u)) * ((3 / 4) * (Lfun u / M)) :=
                mul_le_mul_of_nonneg_left h2mid (by positivity)
              have h2 : cpos * Real.exp (Lfun u) * (3 / 4) * (1 / M) ≤
                  cpos * Real.exp (Lfun u) * (3 / 4) * (Lfun u / M) := by
                have hassoc :
                    cpos * Real.exp (Lfun u) * (3 / 4) * (1 / M) =
                      (cpos * Real.exp (Lfun u)) * ((3 / 4) * (1 / M)) := by ring
                have hassoc2 :
                    cpos * Real.exp (Lfun u) * (3 / 4) * (Lfun u / M) =
                      (cpos * Real.exp (Lfun u)) * ((3 / 4) * (Lfun u / M)) := by ring
                rw [hassoc, hassoc2]
                exact h2left
              linarith
            linarith [hspeed, hstep]
        · have hbb : |deriv (deriv Fext) u| ≤ (2 - 1) * deriv Fext u ^ 2 := by
            rw [(hExt u hu).2.2, (hExt u hu).2.1]
            have hone : (2 : ℝ) - 1 = 1 := by norm_num
            rw [hone, one_mul]
            exact hphase''
          have hne : deriv Fext u ≠ 0 := by
            rw [(hExt u hu).2.1]
            have hdp : 0 < deriv phase u := by linarith [hphase1, hΛpos]
            exact hdp.ne'
          have hcur := sweep_curvature_of_exp c hc Fext hFd hFd' u 2 hne hbb
          have hxu : x u = c * Real.exp (Fext u) := rfl
          rw [hxu]
          exact hcur
      · refine ⟨fun _ => 0, differentiable_const 0, ?_, ?_⟩
        · have hzero : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
            funext v
            simp
          rw [hzero]
          exact differentiable_const 0
        · intro u hu
          rw [Icc_eq_empty hLab] at hu
          cases hu
  · refine ⟨0, le_rfl, ?_⟩
    intro Xv V
    refine ⟨⟨[]⟩, ?_, ?_⟩
    · intro e he
      simp at he
    · intro T hT _hMj i a5 L ha5 hready
      exfalso
      have hcposG : 0 < T.geometry.constant := T.geometry.constant_positive
      have hle : T.geometry.constant ≤ M := hT.2.2.2.2.2.2.2.1
      linarith

end Hilbert16.MixedLayers
