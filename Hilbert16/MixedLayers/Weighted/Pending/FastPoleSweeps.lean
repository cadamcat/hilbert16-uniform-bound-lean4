import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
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
import Hilbert16.MixedLayers.FastBall
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastExtraWeightBound
import Hilbert16.MixedLayers.Weighted.Pending.FastFactorBound
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmallBox
import Hilbert16.Retest.PrefixSupport
/-!
# The real lattice sweeps of the retained ratio
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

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
    (g : MixedUnbalancedGeometry A 1) {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W} (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) :
    (g.ratioUnit E (T.ordinary.value (u : ℂ))).im = 0 ∧
      0 < (g.ratioUnit E (T.ordinary.value (u : ℂ))).re := by
  have hcol := chartControlledTest_realColumn hT hm hu
  have hB (l : Fin m) : E.background (T.ordinary.value (u : ℂ)) l =
      (T.path.referenceBackground u l : ℂ) := hcol.2.2 l
  have hc1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hc0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  set c : ℝ := g.leadingCoeff 1 / g.leadingCoeff 0
  have hc : 0 < c := div_pos hc1 hc0
  unfold MixedUnbalancedGeometry.ratioUnit
  have hother : otherMixedClock (1 : Fin 2) = 0 := by simp [otherMixedClock]
  rw [hother, hB (g.leadingNode 1), hB (g.leadingNode 0), hB g.ratioNode]
  have hdiff : ((T.path.referenceBackground u (g.leadingNode 1) -
      T.path.referenceBackground u (g.leadingNode 0) -
      T.path.referenceBackground u g.ratioNode : ℝ) : ℂ) =
      (T.path.referenceBackground u (g.leadingNode 1) : ℂ) -
      (T.path.referenceBackground u (g.leadingNode 0) : ℂ) -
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
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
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
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (i : Fin m) :
    flagScales (fastExtension D) (T.input (u : ℂ)) i =
      (Real.exp (T.path.referenceLog i u) : ℂ) := by
  simpa [flagScales, FlagChartExtension.restrict] using realColumn_flagScale_eq hT hm hu i

/-- The inverse slot is not extracted at a band at or before the ratio node. -/
private theorem poleSweep_inverse_not_early {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ν : ℝ) (hν : 0 ≤ ν) {j : ℕ} (hj : j ≤ g.ratioNode.val) :
    ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j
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
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  let inverse : FastSlotIndex g := ⟨FastSlot.inverse, by trivial⟩
  have hslot : ((fastSlotEquiv g).symm Q.inverseSlot).1 = FastSlot.inverse := by
    have hinv : Q.inverseSlot = fastSlotEquiv g inverse := rfl
    rw [hinv]
    exact congrArg Subtype.val (Equiv.symm_apply_apply (fastSlotEquiv g) inverse)
  have hexp : P.exponent Q.inverseSlot = F.coefficient g.ratioNode := by
    change fastSlotExponent g (fastOmega S) ν ((fastSlotEquiv g).symm Q.inverseSlot).1 = _
    rw [hslot]
    rfl
  unfold FlagPresentation.Early
  rw [hexp, hfirst]
  have hret : g.ratioNode.val < g.retirementNode.val :=
    Fin.lt_iff_val_lt_val.mp g.ratio_lt_retirement
  omega

/-- Correction coefficients are real. -/
private theorem poleSweep_theta_im {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (c : Fin 2) (s : FastSlot m) :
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
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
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
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (l : Fin m) :
    (fastExtension D).background (T.ordinary.value (u : ℂ)) l =
      (T.path.referenceBackground u l : ℂ) := by
  simpa [FlagChartExtension.restrict] using (chartControlledTest_realColumn hT hm hu).2.2 l

/-- A shift monomial on the real column is the real exponential of the reference shift sum. -/
private theorem poleSweep_shift_ofReal {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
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
    rw [if_pos (Nat.zero_le l.val), poleSweep_scale_ofReal g Φ κ hT hm hu l, ← Complex.ofReal_mul]
  have hsum : (∑ l : Fin m,
      if 0 ≤ l.val then (νrow l : ℂ) * flagScales (fastExtension D) (T.input (u : ℂ)) l else 0) =
      ∑ l : Fin m, ((νrow l * Real.exp (T.path.referenceLog l u) : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun l _ => hterm l
  rw [hsum, ← Complex.ofReal_sum, ← Complex.ofReal_neg, ← Complex.ofReal_exp]

private theorem poleSweep_mul_im_zero {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) : (z * w).im = 0 := by
  simp [Complex.mul_im, hz, hw]

/-- A correction coefficient times its slot argument is real on the real column. -/
private theorem poleSweep_argument_mul_theta_im {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (ν : ℝ) (hν : 0 ≤ ν) {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (c : Fin 2)
    (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count) :
    (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t
          (T.input (u : ℂ))).im = 0 := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  let s := (fastSlotEquiv g).symm t
  let x := T.input (u : ℂ)
  have harg : P.argument t x =
      flagShiftFrom (fastExtension D) 0 (P.exponent t) x * P.factor t (complexOrdinaryPart x) := rfl
  have hord : complexOrdinaryPart x = T.ordinary.value (u : ℂ) := by
    funext j
    simp [x, PacketTest.input, complexOrdinaryPart, Fin.append_left]
  have hshift : (flagShiftFrom (fastExtension D) 0 (P.exponent t) x).im = 0 := by
    rw [poleSweep_shift_ofReal g Φ κ ν hν hT hm hu (P.exponent t)]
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
          have hf : P.factor t = fastSlotFactor g (fastChartData A) (fastOmega S) ν s.1 := rfl
          rw [hf, slot]
          simp only [fastSlotFactor]
          rw [poleSweep_background_ofReal g Φ κ hT hm hu l,
            poleSweep_background_ofReal g Φ κ hT hm hu (g.leadingNode c'),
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
          exact poleSweep_clock_im_zero g Φ κ c' (poleSweep_reference_mem_ball g Φ κ hT hm hu)
        have hB : Complex.exp (-(fastExtension D).background (T.ordinary.value (u : ℂ))
            (g.leadingNode c')) =
            (Real.exp (-T.path.referenceBackground u (g.leadingNode c')) : ℂ) := by
          rw [poleSweep_background_ofReal g Φ κ hT hm hu (g.leadingNode c'),
            ← Complex.ofReal_neg, ← Complex.ofReal_exp]
        have hf : P.factor t (T.ordinary.value (u : ℂ)) =
            ((fastChartData A).clock c').value (T.ordinary.value (u : ℂ)) *
              Complex.exp (-(fastExtension D).background (T.ordinary.value (u : ℂ))
                (g.leadingNode c')) := by
          have hfactor : P.factor t = fastSlotFactor g (fastChartData A) (fastOmega S) ν s.1 := rfl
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
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (ν : ℝ) (hν : 0 ≤ ν) {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (c : Fin 2) (j : ℕ) :
    (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j
          (T.input (u : ℂ))).1 t).im = 0 := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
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
      exact poleSweep_argument_mul_theta_im g Φ κ ν hν hT hm hu c t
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
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m) (hj : j.val ≤ g.ratioNode.val)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u)
    (hden : 1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val
          (T.input (u : ℂ))).1 t ≠ 0) :
    ((fastPoleRatio g (fastExtension D)).value
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val
          (T.input (u : ℂ)))).re =
      Real.exp (T.path.referenceLog g.ratioNode u) *
        (g.ratioUnit (fastExtension D) (T.ordinary.value (u : ℂ))).re *
        ((1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 *
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val
              (T.input (u : ℂ))).1 t).re /
          (1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val
              (T.input (u : ℂ))).1 t).re) := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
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
    · rw [poleSweep_shift_ofReal g Φ κ ν hν hT hm hu (P.exponent Q.inverseSlot)]
      exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    · have hf : P.factor Q.inverseSlot =
          fastSlotFactor g (fastChartData A) (fastOmega S) ν
            ((fastSlotEquiv g).symm Q.inverseSlot).1 := rfl
      rw [hf, hkind]
      simp only [fastSlotFactor]
      exact Complex.exp_ne_zero _
  have hdenForm : 1 + ∑ t, Q.denominator t y.2 * y.1 t =
      1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * y.1 t := by
    simp [Q, fastPoleRatio, otherMixedClock]
  have hnumForm : 1 + ∑ t, Q.numerator t y.2 * y.1 t =
      1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t := by
    simp [Q, fastPoleRatio]
  have hexp : P.exponent Q.inverseSlot = F.coefficient g.ratioNode := by
    change fastSlotExponent g (fastOmega S) ν ((fastSlotEquiv g).symm Q.inverseSlot).1 = _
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
    have hshift := poleSweep_shift_ofReal g Φ κ ν hν hT hm hu (F.coefficient g.ratioNode)
    have hfac : P.factor Q.inverseSlot (complexOrdinaryPart x) =
        (Real.exp (-T.path.referenceBackground u g.ratioNode) : ℂ) := by
      have hf : P.factor Q.inverseSlot =
          fastSlotFactor g (fastChartData A) (fastOmega S) ν
            ((fastSlotEquiv g).symm Q.inverseSlot).1 := rfl
      rw [hf, hkind, hord0]
      simp only [fastSlotFactor]
      rw [poleSweep_background_ofReal g Φ κ hT hm hu g.ratioNode, ← Complex.ofReal_neg,
        ← Complex.ofReal_exp]
    rw [hshift, hfac, ← Complex.ofReal_mul, ← Real.exp_add]
    have hsum : -(∑ l, F.coefficient g.ratioNode l * Real.exp (T.path.referenceLog l u)) +
        -T.path.referenceBackground u g.ratioNode = -T.path.referenceLog g.ratioNode u := by
      rw [← neg_add, hdep]
    rw [hsum, Real.exp_neg, Complex.ofReal_inv]
    rw [poleSweep_scale_ofReal g Φ κ hT hm hu g.ratioNode]
  have hformula : Q.value y =
      flagScales (fastExtension D) x g.ratioNode *
        (Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
          (1 + ∑ t, Q.denominator t y.2 * y.1 t)) := by
    change Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
        (y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t)) = _
    rw [hcoord, hinvArg]
    field_simp [hargNe]
  have hNim := poleSweep_correctionSum_im g Φ κ ν hν hT hm hu (1 : Fin 2) j.val
  have hDim := poleSweep_correctionSum_im g Φ κ ν hν hT hm hu (0 : Fin 2) j.val
  have hscale := poleSweep_scale_ofReal g Φ κ hT hm hu g.ratioNode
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
  set N := 1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t
  set Dsum := 1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * y.1 t
  have hNi : N.im = 0 := by
    have hsum : (∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t).im = 0 := by
      simpa [y, x] using hNim
    simp only [N, Complex.add_im, Complex.one_im, hsum, zero_add]
  have hDi : Dsum.im = 0 := by
    have hsum : (∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * y.1 t).im = 0 := by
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
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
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
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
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
  have hmargin := poleSweep_column_margin g Φ κ hT hm hu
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
      simpa [gC, γ, B] using poleSweep_background_ofReal g Φ κ hT hm ht l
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
        simpa [gC, γ, B] using poleSweep_background_ofReal g Φ κ hT hm ht l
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
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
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
  have hmargin := poleSweep_column_margin g Φ κ hT hm hu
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
    simpa [gC, γ, B] using poleSweep_background_ofReal g Φ κ hT hm hv l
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
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (hε : εm.value u ≤ 1) :
    let φ : ℝ → ℝ := fun v =>
      T.path.referenceBackground v (g.leadingNode 1) -
        T.path.referenceBackground v (g.leadingNode 0) -
        T.path.referenceBackground v g.ratioNode
    |deriv φ u| ≤ 3 * M ∧
      |deriv (deriv φ) u| ≤
        3 * (2 * |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) ^ 2 + |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1))) := by
  intro φ
  let A : ℝ → ℝ := fun v => T.path.referenceBackground v (g.leadingNode 1)
  let B0 : ℝ → ℝ := fun v => T.path.referenceBackground v (g.leadingNode 0)
  let Br : ℝ → ℝ := fun v => T.path.referenceBackground v g.ratioNode
  have hφfun : φ = fun v => A v - B0 v - Br v := by
    funext v
    rfl
  have hnear : deriv φ =ᶠ[𝓝 u] fun v => deriv A v - deriv B0 v - deriv Br v := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    have hA := (poleSweep_referenceBackground_diff g Φ κ hT hm hv (g.leadingNode 1)).1
    have hB := (poleSweep_referenceBackground_diff g Φ κ hT hm hv (g.leadingNode 0)).1
    have hR := (poleSweep_referenceBackground_diff g Φ κ hT hm hv g.ratioNode).1
    have hderiv := ((hA.hasDerivAt.sub hB.hasDerivAt).sub hR.hasDerivAt).deriv
    have hfun : (fun t => A t - B0 t - Br t) = (A - B0) - Br := by
      funext t
      rfl
    rw [hφfun, hfun]
    simpa [A, B0, Br] using hderiv
  have hA' := hT.2.2.2.2.1 (g.leadingNode 1) u hu
  have hB' := hT.2.2.2.2.1 (g.leadingNode 0) u hu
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
  have hA2 := poleSweep_background_second_le g Φ κ hT hm hu hε (g.leadingNode 1)
  have hB2 := poleSweep_background_second_le g Φ κ hT hm hu hε (g.leadingNode 0)
  have hR2 := poleSweep_background_second_le g Φ κ hT hm hu hε g.ratioNode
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
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) :
    (g.ratioUnit (fastExtension D) (T.ordinary.value (u : ℂ))).re =
      (g.leadingCoeff 1 / g.leadingCoeff 0) * Real.exp
        (T.path.referenceBackground u (g.leadingNode 1) -
          T.path.referenceBackground u (g.leadingNode 0) -
          T.path.referenceBackground u g.ratioNode) := by
  set c : ℝ := g.leadingCoeff 1 / g.leadingCoeff 0
  have hB (l : Fin m) := poleSweep_background_ofReal g Φ κ hT hm hu l
  unfold MixedUnbalancedGeometry.ratioUnit
  rw [show otherMixedClock (1 : Fin 2) = 0 by simp [otherMixedClock]]
  rw [hB (g.leadingNode 1), hB (g.leadingNode 0), hB g.ratioNode]
  have hdiff : ((T.path.referenceBackground u (g.leadingNode 1) -
      T.path.referenceBackground u (g.leadingNode 0) -
      T.path.referenceBackground u g.ratioNode : ℝ) : ℂ) =
      (T.path.referenceBackground u (g.leadingNode 1) : ℂ) -
      (T.path.referenceBackground u (g.leadingNode 0) : ℂ) -
      (T.path.referenceBackground u g.ratioNode : ℂ) := by
    simp [Complex.ofReal_sub]
  rw [← hdiff, ← Complex.ofReal_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, c]

/-- A real shift is at most the exponential of the negative of any lower bound of its exponent sum. -/
private theorem poleSweep_shift_norm_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (ν : ℝ) (hν : 0 ≤ ν) {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (νrow : Space m) {σ : ℝ}
    (hsum : σ ≤ ∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l u)) :
    ‖flagShiftFrom (fastExtension D) 0 νrow (T.input (u : ℂ))‖ ≤ Real.exp (-σ) := by
  rw [poleSweep_shift_ofReal g Φ κ ν hν hT hm hu νrow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (neg_le_neg hsum)

/-- After a uniform gap past its first index, a positive lex shift is at most the exponential of
half its leading term. -/
private theorem poleSweep_lexShift_norm_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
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
  simpa [f, neg_mul] using poleSweep_shift_norm_le g Φ κ ν hν hT hm hu νrow hsum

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
private theorem poleSweep_shift_jet_eventually {M : ℝ} {pw : ℕ} (hM : 0 ≤ M) (νrow : Space m)
    (hpos : 0 < exponentOfCoordinates m νrow) {G : ℝ} (hG : 0 ≤ G)
    (htail : Real.exp (-G) * (∑ l : Fin m, if flagFirstIndex νrow < l.val then |νrow l| else 0) ≤
      νrow ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ / 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
      {W : PacketRequest m n k b} {εm : VanishingModulus} {T : PacketTest F n b W}
      (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ},
      T.geometry.commonStart < u → εm.value u ≤ 1 →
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
  have hA1 : 0 ≤ S * M := mul_nonneg hS0 hM
  have hA2 : 0 ≤ 2 * S * M ^ 2 := by
    have h2S : 0 ≤ 2 * S := mul_nonneg (by norm_num) hS0
    exact mul_nonneg h2S (sq_nonneg _)
  obtain ⟨R1, hR1⟩ := poleSweep_scaled_exp_decay hc hδ hA1 1 pw
  obtain ⟨R2, hR2⟩ := poleSweep_scaled_exp_decay hc hδ hA2 2 (2 * pw)
  obtain ⟨R3, hR3⟩ := poleSweep_scaled_exp_decay (half_pos hc) (Real.sqrt_pos.mpr hδ) hA1 1 pw
  refine ⟨max (max R1 R2) R3, ?_⟩
  intro E box W εm T hT hm u hu hε hR hgap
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
  exact ⟨by simpa [speed, σ] using hspeedLe, haccelLe, by simpa [speed, σ] using hsqLe⟩

/-- Once the leading logarithm is large, the shift weight itself is small. -/
private theorem poleSweep_shift_weight_eventually (νrow : Space m)
    (hpos : 0 < exponentOfCoordinates m νrow) {G : ℝ}
    (htail : Real.exp (-G) * (∑ l : Fin m, if flagFirstIndex νrow < l.val then |νrow l| else 0) ≤
      νrow ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ / 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ {W : PacketRequest m n k b} {T : PacketTest F n b W} {u : ℝ},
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
  intro W T u hR hgap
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
private theorem poleSweep_exp_neg_sigma_small {M : ℝ} {pw : ℕ} (hM : 0 ≤ M) (νrow : Space m)
    (hpos : 0 < exponentOfCoordinates m νrow) {G : ℝ} (hG : 0 ≤ G)
    (htail : Real.exp (-G) * (∑ l : Fin m, if flagFirstIndex νrow < l.val then |νrow l| else 0) ≤
      νrow ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ / 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
      {W : PacketRequest m n k b} {εm : VanishingModulus} {T : PacketTest F n b W}
      (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ},
      T.geometry.commonStart < u → εm.value u ≤ 1 →
      R ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u →
      (∀ l : Fin m, flagFirstIndex νrow < l.val →
        G ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u -
          T.path.referenceLog l u) →
      |Real.exp (-(∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l u)))| ≤ δ ∧
        |deriv (fun v => Real.exp (-(∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l v)))) u| ≤
          δ ∧
        |deriv (deriv (fun v => Real.exp
          (-(∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l v))))) u| ≤ 2 * δ := by
  obtain ⟨Rj, hRj⟩ := poleSweep_shift_jet_eventually hM νrow hpos hG htail hδ
  obtain ⟨Rw, hRw⟩ := poleSweep_shift_weight_eventually νrow hpos htail hδ
  refine ⟨max Rj Rw, ?_⟩
  intro E box W εm T hT hm u hu hε hR hgap
  set r : ℝ → ℝ := fun v => Real.exp (-(∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l v)))
  set speed : ℝ := ∑ l : Fin m, νrow l * T.path.rate l u * Real.exp (T.path.referenceLog l u)
  set accel : ℝ := ∑ l : Fin m, νrow l * (deriv (T.path.rate l) u + (T.path.rate l u) ^ 2) *
    Real.exp (T.path.referenceLog l u)
  have hjet := hRj hT hm (u := u) hu hε (le_trans (le_max_left Rj Rw) hR) hgap
  have hweight := hRw (T := T) (u := u) (le_trans (le_max_right Rj Rw) hR) hgap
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

/-- The product of a real jet with the exponential of a phase, and its first two derivatives. -/
private theorem poleSweep_exp_mul_deriv (r ψ : ℝ → ℝ) (u : ℝ)
    (hr : HasDerivAt r (deriv r u) u) (hr2 : HasDerivAt (deriv r) (deriv (deriv r) u) u)
    (hψ : HasDerivAt ψ (deriv ψ u) u) (hψ2 : HasDerivAt (deriv ψ) (deriv (deriv ψ) u) u) :
    HasDerivAt (fun v => r v * Real.exp (ψ v))
        (deriv r u * Real.exp (ψ u) + r u * (deriv ψ u * Real.exp (ψ u))) u ∧
      HasDerivAt (fun v => deriv r v * Real.exp (ψ v) + r v * (deriv ψ v * Real.exp (ψ v)))
        (Real.exp (ψ u) * (deriv (deriv r) u + 2 * deriv r u * deriv ψ u +
          r u * ((deriv ψ u) ^ 2 + deriv (deriv ψ) u))) u := by
  have hexp := hψ.exp
  have hmul := hr.mul hexp
  have hfun : r * (fun v => Real.exp (ψ v)) = fun v => r v * Real.exp (ψ v) := by
    funext v
    rfl
  rw [hfun] at hmul
  refine ⟨hmul.congr_deriv (by ring), ?_⟩
  have hre : HasDerivAt (fun v => deriv r v * Real.exp (ψ v))
      (deriv (deriv r) u * Real.exp (ψ u) + deriv r u * (Real.exp (ψ u) * deriv ψ u)) u := by
    have hprod := hr2.mul hexp
    have hfun1 : (deriv r) * (fun v => Real.exp (ψ v)) =
        fun v => deriv r v * Real.exp (ψ v) := by
      funext v
      rfl
    rw [hfun1] at hprod
    exact hprod.congr_deriv (by ring)
  have hse : HasDerivAt (fun v => deriv ψ v * Real.exp (ψ v))
      (deriv (deriv ψ) u * Real.exp (ψ u) + deriv ψ u * (Real.exp (ψ u) * deriv ψ u)) u := by
    have hprod := hψ2.mul hexp
    have hfun1 : (deriv ψ) * (fun v => Real.exp (ψ v)) =
        fun v => deriv ψ v * Real.exp (ψ v) := by
      funext v
      rfl
    rw [hfun1] at hprod
    exact hprod.congr_deriv (by ring)
  have hrs : HasDerivAt (fun v => r v * (deriv ψ v * Real.exp (ψ v)))
      (deriv r u * (deriv ψ u * Real.exp (ψ u)) + r u *
        (deriv (deriv ψ) u * Real.exp (ψ u) + deriv ψ u * (Real.exp (ψ u) * deriv ψ u))) u := by
    have hprod := hr.mul hse
    have hfun1 : r * (fun v => deriv ψ v * Real.exp (ψ v)) =
        fun v => r v * (deriv ψ v * Real.exp (ψ v)) := by
      funext v
      rfl
    rw [hfun1] at hprod
    exact hprod.congr_deriv (by ring)
  have hadd := hre.add hrs
  have hfun2 : (fun v => deriv r v * Real.exp (ψ v)) +
      (fun v => r v * (deriv ψ v * Real.exp (ψ v))) =
      fun v => deriv r v * Real.exp (ψ v) + r v * (deriv ψ v * Real.exp (ψ v)) := by
    funext v
    rfl
  rw [hfun2] at hadd
  exact hadd.congr_deriv (by ring)

/-- A small jet times a bounded exponential phase stays small through two derivatives. -/
private theorem poleSweep_exp_mul_bounds {r ψ : ℝ → ℝ} {u δ Ψ A B : ℝ}
    (hψabs : |ψ u| ≤ Ψ) (hA : |deriv ψ u| ≤ A) (hB : |deriv (deriv ψ) u| ≤ B)
    (hr0 : |r u| ≤ δ) (hr1 : |deriv r u| ≤ δ) (hr2 : |deriv (deriv r) u| ≤ 2 * δ)
    (hfirst : deriv (fun v => r v * Real.exp (ψ v)) u =
      deriv r u * Real.exp (ψ u) + r u * (deriv ψ u * Real.exp (ψ u)))
    (hsecond : deriv (deriv (fun v => r v * Real.exp (ψ v))) u =
      Real.exp (ψ u) * (deriv (deriv r) u + 2 * deriv r u * deriv ψ u +
        r u * ((deriv ψ u) ^ 2 + deriv (deriv ψ) u))) :
    |r u * Real.exp (ψ u)| ≤ δ * Real.exp Ψ ∧
      |deriv (fun v => r v * Real.exp (ψ v)) u| ≤ δ * Real.exp Ψ * (1 + A) ∧
      |deriv (deriv (fun v => r v * Real.exp (ψ v))) u| ≤
        δ * Real.exp Ψ * (2 + 2 * A + A ^ 2 + B) := by
  have hΨ : ψ u ≤ Ψ := le_trans (le_abs_self _) hψabs
  have hexp : Real.exp (ψ u) ≤ Real.exp Ψ := Real.exp_le_exp.mpr hΨ
  have hexp0 : 0 ≤ Real.exp (ψ u) := Real.exp_nonneg _
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) hr0
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) hA
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hB
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg hexp0]
    exact (mul_le_mul_of_nonneg_right hr0 hexp0).trans (mul_le_mul_of_nonneg_left hexp hδ)
  · rw [hfirst]
    have hsum : |deriv r u * Real.exp (ψ u) + r u * (deriv ψ u * Real.exp (ψ u))| ≤
        |deriv r u| * Real.exp (ψ u) + |r u| * (|deriv ψ u| * Real.exp (ψ u)) := by
      calc |deriv r u * Real.exp (ψ u) + r u * (deriv ψ u * Real.exp (ψ u))|
          ≤ |deriv r u * Real.exp (ψ u)| + |r u * (deriv ψ u * Real.exp (ψ u))| := abs_add_le _ _
        _ = |deriv r u| * Real.exp (ψ u) + |r u| * |deriv ψ u * Real.exp (ψ u)| := by
            rw [abs_mul, abs_of_nonneg hexp0, abs_mul]
        _ = |deriv r u| * Real.exp (ψ u) + |r u| * (|deriv ψ u| * Real.exp (ψ u)) := by
            rw [abs_mul, abs_of_nonneg hexp0]
    have hmain : |deriv r u| * Real.exp (ψ u) + |r u| * (|deriv ψ u| * Real.exp (ψ u)) ≤
        δ * Real.exp Ψ + δ * (A * Real.exp Ψ) := by
      have h1 : |deriv r u| * Real.exp (ψ u) ≤ δ * Real.exp Ψ := by
        exact (mul_le_mul_of_nonneg_right hr1 hexp0).trans (mul_le_mul_of_nonneg_left hexp hδ)
      have h2 : |r u| * (|deriv ψ u| * Real.exp (ψ u)) ≤ δ * (A * Real.exp Ψ) := by
        have hleft : |r u| * (|deriv ψ u| * Real.exp (ψ u)) ≤
            δ * (|deriv ψ u| * Real.exp (ψ u)) :=
          mul_le_mul_of_nonneg_right hr0 (mul_nonneg (abs_nonneg _) hexp0)
        have hright : δ * (|deriv ψ u| * Real.exp (ψ u)) ≤ δ * (A * Real.exp Ψ) := by
          have hphase : |deriv ψ u| * Real.exp (ψ u) ≤ A * Real.exp Ψ :=
            (mul_le_mul_of_nonneg_right hA hexp0).trans (mul_le_mul_of_nonneg_left hexp hA0)
          exact mul_le_mul_of_nonneg_left hphase hδ
        exact hleft.trans hright
      exact add_le_add h1 h2
    have hform : δ * Real.exp Ψ + δ * (A * Real.exp Ψ) = δ * Real.exp Ψ * (1 + A) := by ring
    exact hsum.trans (hmain.trans (le_of_eq hform))
  · rw [hsecond, abs_mul, abs_of_nonneg hexp0]
    have hinside : |deriv (deriv r) u + 2 * deriv r u * deriv ψ u +
        r u * ((deriv ψ u) ^ 2 + deriv (deriv ψ) u)| ≤
        2 * δ + 2 * δ * A + δ * A ^ 2 + δ * B := by
      have hsplit : |deriv (deriv r) u + 2 * deriv r u * deriv ψ u +
          r u * ((deriv ψ u) ^ 2 + deriv (deriv ψ) u)| ≤
          |deriv (deriv r) u| + |2 * deriv r u * deriv ψ u| +
            |r u| * |(deriv ψ u) ^ 2 + deriv (deriv ψ) u| := by
        calc |deriv (deriv r) u + 2 * deriv r u * deriv ψ u +
              r u * ((deriv ψ u) ^ 2 + deriv (deriv ψ) u)|
            ≤ |deriv (deriv r) u + 2 * deriv r u * deriv ψ u| +
                |r u * ((deriv ψ u) ^ 2 + deriv (deriv ψ) u)| := abs_add_le _ _
          _ ≤ |deriv (deriv r) u| + |2 * deriv r u * deriv ψ u| +
                |r u| * |(deriv ψ u) ^ 2 + deriv (deriv ψ) u| := by
              rw [abs_mul]
              exact add_le_add (abs_add_le _ _) le_rfl
      have h1 : |deriv (deriv r) u| ≤ 2 * δ := hr2
      have h2 : |2 * deriv r u * deriv ψ u| ≤ 2 * δ * A := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hrate : |deriv r u| * |deriv ψ u| ≤ δ * A :=
          (mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hA hδ)
        calc 2 * |deriv r u| * |deriv ψ u|
            = 2 * (|deriv r u| * |deriv ψ u|) := by ring
          _ ≤ 2 * (δ * A) := mul_le_mul_of_nonneg_left hrate (by norm_num)
          _ = 2 * δ * A := by ring
      have hsq : |(deriv ψ u) ^ 2| = (deriv ψ u) ^ 2 := abs_of_nonneg (sq_nonneg _)
      have hsqA : (deriv ψ u) ^ 2 ≤ A ^ 2 := by
        have hmul := mul_le_mul hA hA (abs_nonneg _) hA0
        simpa [pow_two, abs_mul] using hmul
      have h3 : |r u| * |(deriv ψ u) ^ 2 + deriv (deriv ψ) u| ≤ δ * A ^ 2 + δ * B := by
        have habs : |(deriv ψ u) ^ 2 + deriv (deriv ψ) u| ≤ (deriv ψ u) ^ 2 + |deriv (deriv ψ) u| := by
          calc |(deriv ψ u) ^ 2 + deriv (deriv ψ) u|
              ≤ |(deriv ψ u) ^ 2| + |deriv (deriv ψ) u| := abs_add_le _ _
            _ = (deriv ψ u) ^ 2 + |deriv (deriv ψ) u| := by rw [hsq]
        have hleft : |r u| * |(deriv ψ u) ^ 2 + deriv (deriv ψ) u| ≤
            δ * ((deriv ψ u) ^ 2 + |deriv (deriv ψ) u|) := by
          exact (mul_le_mul_of_nonneg_right hr0 (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_left habs hδ)
        have hright : δ * ((deriv ψ u) ^ 2 + |deriv (deriv ψ) u|) ≤ δ * (A ^ 2 + B) := by
          have hsum : (deriv ψ u) ^ 2 + |deriv (deriv ψ) u| ≤ A ^ 2 + B :=
            add_le_add hsqA hB
          exact mul_le_mul_of_nonneg_left hsum hδ
        have hform : δ * (A ^ 2 + B) = δ * A ^ 2 + δ * B := by ring
        exact hleft.trans (hright.trans (le_of_eq hform))
      linarith
    have hbound0 : 0 ≤ 2 * δ + 2 * δ * A + δ * A ^ 2 + δ * B := by
      positivity
    have hmul : Real.exp (ψ u) * |deriv (deriv r) u + 2 * deriv r u * deriv ψ u +
        r u * ((deriv ψ u) ^ 2 + deriv (deriv ψ) u)| ≤
        Real.exp Ψ * (2 * δ + 2 * δ * A + δ * A ^ 2 + δ * B) :=
      (mul_le_mul_of_nonneg_left hinside hexp0).trans
        (mul_le_mul_of_nonneg_right hexp hbound0)
    · have hform : Real.exp Ψ * (2 * δ + 2 * δ * A + δ * A ^ 2 + δ * B) =
          δ * Real.exp Ψ * (2 + 2 * A + A ^ 2 + B) := by ring
      exact hmul.trans (le_of_eq hform)

/-- The difference of two reference backgrounds has a bounded value, slope, and curvature. -/
private theorem poleSweep_background_diff_jet {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (hε : εm.value u ≤ 1)
    (i j : Fin m) :
    let ψ : ℝ → ℝ := fun v => T.path.referenceBackground v i - T.path.referenceBackground v j
    |ψ u| ≤ 2 * |κ.backgroundBound| ∧ |deriv ψ u| ≤ 2 * M ∧
      |deriv (deriv ψ) u| ≤ 2 * (2 * |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) ^ 2 +
        |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1))) := by
  intro ψ
  let Bi : ℝ → ℝ := fun v => T.path.referenceBackground v i
  let Bj : ℝ → ℝ := fun v => T.path.referenceBackground v j
  have hψfun : ψ = fun v => Bi v - Bj v := by
    funext v
    rfl
  have hmargin := poleSweep_column_margin g Φ κ hT hm hu
  have hself : T.ordinary.value (u : ℂ) ∈
      Metric.ball (T.ordinary.value (u : ℂ)) (κ.radius / 2) :=
    Metric.mem_ball_self (div_pos κ.radius_pos (by norm_num))
  have hnorm (l : Fin m) : |T.path.referenceBackground u l| ≤ |κ.backgroundBound| := by
    have hbg := poleSweep_background_ofReal g Φ κ hT hm hu l
    have hle := hmargin.2 (T.ordinary.value (u : ℂ)) hself l
    rw [hbg, Complex.norm_real, Real.norm_eq_abs] at hle
    exact hle
  have hvalue : |ψ u| ≤ 2 * |κ.backgroundBound| := by
    have habs : |Bi u - Bj u| ≤ |Bi u| + |Bj u| := abs_sub _ _
    have hBi : |Bi u| ≤ |κ.backgroundBound| := by simpa [Bi] using hnorm i
    have hBj : |Bj u| ≤ |κ.backgroundBound| := by simpa [Bj] using hnorm j
    have hsum : |Bi u| + |Bj u| ≤ |κ.backgroundBound| + |κ.backgroundBound| := add_le_add hBi hBj
    rw [hψfun]
    linarith
  have hBi := (poleSweep_referenceBackground_diff g Φ κ hT hm hu i).1
  have hBj := (poleSweep_referenceBackground_diff g Φ κ hT hm hu j).1
  have hfirstEq : deriv ψ u = deriv Bi u - deriv Bj u := by
    have hsub := (hBi.hasDerivAt.sub hBj.hasDerivAt).deriv
    have hfun : (fun v => Bi v - Bj v) = Bi - Bj := by
      funext v
      rfl
    rw [hψfun, hfun]
    simpa [Bi, Bj] using hsub
  have hfirst : |deriv ψ u| ≤ 2 * M := by
    rw [hfirstEq]
    have hAi : |deriv Bi u| ≤ M := by simpa [Bi] using hT.2.2.2.2.1 i u hu
    have hAj : |deriv Bj u| ≤ M := by simpa [Bj] using hT.2.2.2.2.1 j u hu
    have habs : |deriv Bi u - deriv Bj u| ≤ |deriv Bi u| + |deriv Bj u| := abs_sub _ _
    linarith
  have hBi2 := poleSweep_background_second_le g Φ κ hT hm hu hε i
  have hBj2 := poleSweep_background_second_le g Φ κ hT hm hu hε j
  have hsecondEq : deriv (deriv ψ) u = deriv (deriv Bi) u - deriv (deriv Bj) u := by
    have hnear : deriv ψ =ᶠ[𝓝 u] fun v => deriv Bi v - deriv Bj v := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      have hBiv := (poleSweep_referenceBackground_diff g Φ κ hT hm hv i).1
      have hBjv := (poleSweep_referenceBackground_diff g Φ κ hT hm hv j).1
      have hsub := (hBiv.hasDerivAt.sub hBjv.hasDerivAt).deriv
      have hfun : (fun w => Bi w - Bj w) = Bi - Bj := by
        funext w
        rfl
      rw [hψfun, hfun]
      simpa [Bi, Bj] using hsub
    have hstep := hnear.deriv_eq
    have hsub := (hBi2.1.hasDerivAt.sub hBj2.1.hasDerivAt).deriv
    have hfun : (fun v => deriv Bi v - deriv Bj v) = deriv Bi - deriv Bj := by
      funext v
      rfl
    rw [hψfun] at hstep
    have hsub' : deriv (fun v => deriv Bi v - deriv Bj v) u =
        deriv (deriv Bi) u - deriv (deriv Bj) u := by
      rw [hfun]
      simpa [Bi, Bj] using hsub
    exact hstep.trans hsub'
  have hsecond : |deriv (deriv ψ) u| ≤ 2 * (2 * |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) ^ 2 +
      |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1))) := by
    rw [hsecondEq]
    have hAi : |deriv (deriv Bi) u| ≤ 2 * |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) ^ 2 +
        |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) := by
      simpa [Bi] using hBi2.2
    have hAj : |deriv (deriv Bj) u| ≤ 2 * |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) ^ 2 +
        |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) := by
      simpa [Bj] using hBj2.2
    have habs : |deriv (deriv Bi) u - deriv (deriv Bj) u| ≤
        |deriv (deriv Bi) u| + |deriv (deriv Bj) u| := abs_sub _ _
    linarith
  exact ⟨hvalue, hfirst, hsecond⟩

/-- A clock is bounded on the closed ball of radius `2 κ.radius` about the chart center. -/
private theorem poleSweep_clock_norm_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (c : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius),
      ‖((fastChartData A).clock c).value z‖ ≤ C := by
  let center : ComplexSpace n := fun j => (b j : ℂ)
  let K : Set (ComplexSpace n) := Metric.closedBall center (2 * κ.radius)
  have hKsub : K ⊆ Metric.ball center (4 * κ.radius) := by
    intro z hz
    simp only [K, Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt hz (by nlinarith [κ.radius_pos])
  have hdom : Metric.ball center (4 * κ.radius) ⊆ ((fastChartData A).clock c).domain := by
    intro z hz
    have hord : z ∈ (fastChartData A).ordinaryDomain := κ.ball_inside hz
    change z ∈ (fastExtension D).domain ∩ ((fastChartData A).clock 0).domain ∩
      ((fastChartData A).clock 1).domain ∩ ⋂ j, ((fastChartData A).bounded j).domain at hord
    fin_cases c
    · exact hord.1.1.2
    · exact hord.1.2
  have hcont : ContinuousOn ((fastChartData A).clock c).value K :=
    (((fastChartData A).clock c).analytic.continuousOn).mono (hKsub.trans hdom)
  have hne : K.Nonempty := Metric.nonempty_closedBall.mpr (by nlinarith [κ.radius_pos])
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall center (2 * κ.radius)).exists_isMaxOn hne
    (continuous_norm.comp_continuousOn hcont)
  refine ⟨‖((fastChartData A).clock c).value z‖, norm_nonneg _, ?_⟩
  intro w hw
  exact hmax hw

/-- Along the real column, a clock and its first two derivatives are bounded by the Cauchy constants
of its values on the chart ball. -/
private theorem poleSweep_clock_jet_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (hε : εm.value u ≤ 1) (c : Fin 2)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ z ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius),
      ‖((fastChartData A).clock c).value z‖ ≤ C) :
    let ρ : ℝ → ℝ := fun v => (((fastChartData A).clock c).value (T.ordinary.value (v : ℂ))).re
    DifferentiableAt ℝ (deriv ρ) u ∧ |ρ u| ≤ C ∧ |deriv ρ u| ≤ C / (κ.radius / 4 / (|M| + 1)) ∧
      |deriv (deriv ρ) u| ≤ 2 * C / (κ.radius / 4 / (|M| + 1)) ^ 2 + C / (κ.radius / 4 / (|M| + 1)) := by
  intro ρ
  let R : ℝ := κ.radius / 4
  have hR : 0 < R := by
    dsimp [R]
    exact div_pos κ.radius_pos (by norm_num)
  let center : ComplexSpace n := fun j => (b j : ℂ)
  let γ : ℝ → ComplexSpace n := fun v => T.ordinary.value (v : ℂ)
  let gC : ComplexSpace n → ℂ := fun w => ((fastChartData A).clock c).value w
  have htwo : 2 * R = κ.radius / 2 := by
    dsimp [R]
    ring
  have hγball : γ u ∈ Metric.ball center (κ.radius / 2) := by
    simpa [γ, center] using κ.box_inner (chartControlledTest_realColumn hT hm hu).2.1
  have hdist {z : ComplexSpace n} (hz : z ∈ Metric.ball (γ u) (κ.radius / 2)) :
      dist z center < κ.radius := by
    have hzw : dist z (γ u) < κ.radius / 2 := Metric.mem_ball.mp hz
    have hwc : dist (γ u) center < κ.radius / 2 := Metric.mem_ball.mp hγball
    have htri := dist_triangle z (γ u) center
    linarith
  have hsubDom : Metric.ball (γ u) (2 * R) ⊆ ((fastChartData A).clock c).domain := by
    intro z hz
    have hwide : z ∈ Metric.ball center (4 * κ.radius) := by
      rw [Metric.mem_ball]
      exact lt_of_lt_of_le (hdist (by simpa [htwo] using hz)) (by nlinarith [κ.radius_pos])
    have hord : z ∈ (fastChartData A).ordinaryDomain := κ.ball_inside hwide
    change z ∈ (fastExtension D).domain ∩ ((fastChartData A).clock 0).domain ∩
      ((fastChartData A).clock 1).domain ∩ ⋂ j, ((fastChartData A).bounded j).domain at hord
    fin_cases c
    · exact hord.1.1.2
    · exact hord.1.2
  have hg : AnalyticOnNhd ℂ gC (Metric.ball (γ u) (2 * R)) := by
    simpa [gC] using ((fastChartData A).clock c).analytic.mono hsubDom
  have hBnd : ∀ z ∈ Metric.ball (γ u) (2 * R), ‖gC z‖ ≤ C := by
    intro z hz
    have hzclosed : z ∈ Metric.closedBall center (2 * κ.radius) := by
      rw [Metric.mem_closedBall]
      exact le_of_lt (lt_of_lt_of_le (hdist (by simpa [htwo] using hz)) (by nlinarith [κ.radius_pos]))
    simpa [gC] using hC z hzclosed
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
      hγ.continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds (γ u) (mul_pos (by norm_num : (0 : ℝ) < 2) hR))] with t ht htin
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
  have hreal (v : ℝ) (hv : T.geometry.commonStart < v) :
      gC (γ v) = (((gC (γ v)).re : ℝ) : ℂ) := by
    have him : (gC (γ v)).im = 0 := by
      simpa [gC, γ] using
        (poleSweep_ordinary_complexify hT hm hv ▸
          poleSweep_clock_im_zero g Φ κ c (poleSweep_reference_mem_ball g Φ κ hT hm hv))
    exact poleSweep_eq_ofReal him
  have hopenBall : Metric.ball (γ u) (2 * R) ∈ 𝓝 (γ u) :=
    Metric.ball_mem_nhds _ (mul_pos (by norm_num : (0 : ℝ) < 2) hR)
  have hlocal : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ ρ v ∧
      deriv (fun t : ℝ => (ρ t : ℂ)) v = Complex.ofReal (deriv ρ v) := by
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
    have hBeq : (fun t => (ρ t : ℂ)) =ᶠ[𝓝 v] gC ∘ γ := by
      filter_upwards [Ioi_mem_nhds hv] with t ht
      symm
      simpa [gC, γ, ρ] using hreal t ht
    have hBC : DifferentiableAt ℝ (fun t => (ρ t : ℂ)) v :=
      (hBeq.differentiableAt_iff).mpr hgv
    have hρdiff : DifferentiableAt ℝ ρ v := by
      have hre := Complex.differentiable_re.differentiableAt.comp v hBC
      simpa [ρ, Function.comp_def, Complex.ofReal_re] using hre
    exact ⟨hρdiff, hρdiff.hasDerivAt.ofReal_comp.deriv⟩
  have hderivCast : deriv (fun t : ℝ => (ρ t : ℂ)) =ᶠ[𝓝 u] fun v => Complex.ofReal (deriv ρ v) := by
    filter_upwards [hlocal] with v hv
    exact hv.2
  have hfirstFun : deriv (gC ∘ γ) =ᶠ[𝓝 u] fun v => Complex.ofReal (deriv ρ v) := by
    have hderivFun : deriv (gC ∘ γ) =ᶠ[𝓝 u] deriv (fun t : ℝ => (ρ t : ℂ)) := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      have hevv : gC ∘ γ =ᶠ[𝓝 v] fun t => (ρ t : ℂ) := by
        filter_upwards [Ioi_mem_nhds hv] with t ht
        simpa [gC, γ, ρ] using hreal t ht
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
  have hρ1C : DifferentiableAt ℝ (fun v => Complex.ofReal (deriv ρ v)) u :=
    (hfirstFun.symm.differentiableAt_iff).mpr hderivDiff
  have hρ1 : DifferentiableAt ℝ (deriv ρ) u := by
    have hre := Complex.differentiable_re.differentiableAt.comp u hρ1C
    simpa [Function.comp_def, Complex.ofReal_re] using hre
  have hcomplex : deriv (deriv (gC ∘ γ)) u = Complex.ofReal (deriv (deriv ρ) u) :=
    hfirstFun.deriv_eq.trans hρ1.hasDerivAt.ofReal_comp.deriv
  have hsecond : |deriv (deriv ρ) u| ≤ 2 * C / (R / (|M| + 1)) ^ 2 + C / (R / (|M| + 1)) := by
    have hnorm : ‖Complex.ofReal (deriv (deriv ρ) u)‖ ≤ 2 * |C| / (R / (|M| + 1)) ^ 2 + |C| / (R / (|M| + 1)) := by
      rw [← hcomplex]
      simpa [abs_abs] using hcurve
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC0] at hnorm
    exact hnorm
  have hvalue : |ρ u| ≤ C := by
    have hclosed : γ u ∈ Metric.closedBall center (2 * κ.radius) := by
      rw [Metric.mem_closedBall]
      exact le_of_lt (lt_trans (Metric.mem_ball.mp hγball) (by nlinarith [κ.radius_pos]))
    have hle : ‖gC (γ u)‖ ≤ C := by simpa [gC] using hC (γ u) hclosed
    have hre : gC (γ u) = ((ρ u : ℝ) : ℂ) := by simpa [ρ, gC, γ] using hreal u hu
    rw [hre, Complex.norm_real, Real.norm_eq_abs] at hle
    exact hle
  have hslope : |deriv ρ u| ≤ C / (R / (|M| + 1)) := by
    have hdir := poleSweep_directional_first_le hR hg hBnd hvel
    have hcomp := poleSweep_comp_deriv
      ((hg _ (Metric.mem_ball_self (mul_pos (by norm_num : (0 : ℝ) < 2) hR))).differentiableAt) hγ
    rw [← hcomp] at hdir
    have hcast : deriv (gC ∘ γ) u = Complex.ofReal (deriv ρ u) := hfirstFun.self_of_nhds
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC0] at hdir
    exact hdir
  refine ⟨hρ1, hvalue, ?_, ?_⟩
  · simpa [R] using hslope
  · simpa [R] using hsecond

/-- The product of two real jets and the jet of that product. -/
private theorem poleSweep_mul_deriv (f g : ℝ → ℝ) (u : ℝ)
    (hf : HasDerivAt f (deriv f u) u) (hf2 : HasDerivAt (deriv f) (deriv (deriv f) u) u)
    (hg : HasDerivAt g (deriv g u) u) (hg2 : HasDerivAt (deriv g) (deriv (deriv g) u) u) :
    HasDerivAt (fun v => f v * g v) (deriv f u * g u + f u * deriv g u) u ∧
      HasDerivAt (fun v => deriv f v * g v + f v * deriv g v)
        (deriv (deriv f) u * g u + 2 * deriv f u * deriv g u + f u * deriv (deriv g) u) u := by
  have hmul := hf.mul hg
  have hfun : f * g = fun v => f v * g v := by
    funext v
    rfl
  rw [hfun] at hmul
  refine ⟨hmul.congr_deriv (by ring), ?_⟩
  have hfg : HasDerivAt (fun v => deriv f v * g v)
      (deriv (deriv f) u * g u + deriv f u * deriv g u) u := by
    have hprod := hf2.mul hg
    have hfun1 : (deriv f) * g = fun v => deriv f v * g v := by
      funext v
      rfl
    rw [hfun1] at hprod
    exact hprod.congr_deriv (by ring)
  have hgf : HasDerivAt (fun v => f v * deriv g v)
      (deriv f u * deriv g u + f u * deriv (deriv g) u) u := by
    have hprod := hf.mul hg2
    have hfun1 : f * deriv g = fun v => f v * deriv g v := by
      funext v
      rfl
    rw [hfun1] at hprod
    exact hprod.congr_deriv (by ring)
  have hadd := hfg.add hgf
  have hfun2 : (fun v => deriv f v * g v) + (fun v => f v * deriv g v) =
      fun v => deriv f v * g v + f v * deriv g v := by
    funext v
    rfl
  rw [hfun2] at hadd
  exact hadd.congr_deriv (by ring)

/-- A product of two bounded jets is bounded by the sum of the jet products. -/
private theorem poleSweep_mul_bounds {f g : ℝ → ℝ} {u F0 F1 F2 G0 G1 G2 : ℝ}
    (hf0 : |f u| ≤ F0) (hf1 : |deriv f u| ≤ F1) (hf2 : |deriv (deriv f) u| ≤ F2)
    (hg0 : |g u| ≤ G0) (hg1 : |deriv g u| ≤ G1) (hg2 : |deriv (deriv g) u| ≤ G2)
    (hF0 : 0 ≤ F0) (hF1 : 0 ≤ F1) (hF2 : 0 ≤ F2)
    (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hG2 : 0 ≤ G2)
    (hfirst : deriv (fun v => f v * g v) u = deriv f u * g u + f u * deriv g u)
    (hsecond : deriv (deriv (fun v => f v * g v)) u =
      deriv (deriv f) u * g u + 2 * deriv f u * deriv g u + f u * deriv (deriv g) u) :
    |f u * g u| ≤ F0 * G0 ∧
      |deriv (fun v => f v * g v) u| ≤ F1 * G0 + F0 * G1 ∧
      |deriv (deriv (fun v => f v * g v)) u| ≤ F2 * G0 + 2 * F1 * G1 + F0 * G2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hf0 (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hg0 hF0)
  · rw [hfirst]
    have habs : |deriv f u * g u + f u * deriv g u| ≤ |deriv f u| * |g u| + |f u| * |deriv g u| := by
      calc |deriv f u * g u + f u * deriv g u|
          ≤ |deriv f u * g u| + |f u * deriv g u| := abs_add_le _ _
        _ = |deriv f u| * |g u| + |f u| * |deriv g u| := by rw [abs_mul, abs_mul]
    have h1 : |deriv f u| * |g u| ≤ F1 * G0 :=
      (mul_le_mul_of_nonneg_right hf1 (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hg0 hF1)
    have h2 : |f u| * |deriv g u| ≤ F0 * G1 :=
      (mul_le_mul_of_nonneg_right hf0 (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hg1 hF0)
    exact habs.trans (add_le_add h1 h2)
  · rw [hsecond]
    have habs : |deriv (deriv f) u * g u + 2 * deriv f u * deriv g u + f u * deriv (deriv g) u| ≤
        |deriv (deriv f) u| * |g u| + |2 * deriv f u * deriv g u| + |f u| * |deriv (deriv g) u| := by
      calc |deriv (deriv f) u * g u + 2 * deriv f u * deriv g u + f u * deriv (deriv g) u|
          ≤ |deriv (deriv f) u * g u + 2 * deriv f u * deriv g u| +
              |f u * deriv (deriv g) u| := abs_add_le _ _
        _ ≤ |deriv (deriv f) u * g u| + |2 * deriv f u * deriv g u| +
              |f u * deriv (deriv g) u| := add_le_add (abs_add_le _ _) le_rfl
        _ = |deriv (deriv f) u| * |g u| + |2 * deriv f u * deriv g u| +
              |f u| * |deriv (deriv g) u| := by
            rw [abs_mul (deriv (deriv f) u) (g u), abs_mul (f u) (deriv (deriv g) u)]
    have h1 : |deriv (deriv f) u| * |g u| ≤ F2 * G0 :=
      (mul_le_mul_of_nonneg_right hf2 (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hg0 hF2)
    have h2 : |2 * deriv f u * deriv g u| ≤ 2 * F1 * G1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hprod : |deriv f u| * |deriv g u| ≤ F1 * G1 :=
        (mul_le_mul_of_nonneg_right hf1 (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hg1 hF1)
      calc 2 * |deriv f u| * |deriv g u|
          = 2 * (|deriv f u| * |deriv g u|) := by ring
        _ ≤ 2 * (F1 * G1) := mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = 2 * F1 * G1 := by ring
    have h3 : |f u| * |deriv (deriv g) u| ≤ F0 * G2 :=
      (mul_le_mul_of_nonneg_right hf0 (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hg2 hF0)
    linarith

/-- A constant multiple preserves the three jet bounds. -/
private theorem poleSweep_const_mul_jet {q : ℝ → ℝ} {u θ Q0 Q1 Q2 : ℝ}
    (h0 : |q u| ≤ Q0) (h1 : |deriv q u| ≤ Q1) (h2 : |deriv (deriv q) u| ≤ Q2)
    (hfirst : deriv (fun v => θ * q v) u = θ * deriv q u)
    (hsecond : deriv (deriv (fun v => θ * q v)) u = θ * deriv (deriv q) u) :
    |θ * q u| ≤ |θ| * Q0 ∧
      |deriv (fun v => θ * q v) u| ≤ |θ| * Q1 ∧
      |deriv (deriv (fun v => θ * q v)) u| ≤ |θ| * Q2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
  · rw [hfirst, abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  · rw [hsecond, abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

/-- The shift weight `exp(-σ)` is twice differentiable, with derivative `-σ' exp(-σ)`. -/
private theorem poleSweep_shift_weight_hasDeriv (P : FreePath F) (νrow : Space m) (u : ℝ) :
    let r : ℝ → ℝ := fun v => Real.exp (-(∑ l : Fin m, νrow l * Real.exp (P.referenceLog l v)))
    HasDerivAt r (deriv r u) u ∧ HasDerivAt (deriv r) (deriv (deriv r) u) u := by
  intro r
  have hd := poleSweep_exp_neg_sigma_deriv P νrow u
  have hident : deriv r = fun v =>
      -(∑ l : Fin m, νrow l * P.rate l v * Real.exp (P.referenceLog l v)) * r v := by
    funext v
    simpa [r] using (poleSweep_exp_neg_sigma_deriv P νrow v).1.deriv
  refine ⟨?_, ?_⟩
  · simpa [r] using hd.1.congr_deriv hd.1.deriv.symm
  · have hsecond : deriv (deriv r) u =
        ((∑ l : Fin m, νrow l * P.rate l u * Real.exp (P.referenceLog l u)) ^ 2 -
          ∑ l : Fin m, νrow l * (deriv (P.rate l) u + (P.rate l u) ^ 2) *
            Real.exp (P.referenceLog l u)) * r u := by
      rw [hident]
      simpa [r] using hd.2.deriv
    have hAt := hd.2
    rw [← hident] at hAt
    exact hAt.congr_deriv hsecond.symm

/-- A node correction `θ exp(-σ) exp(B_i - B_j)` is smaller than a prescribed tolerance past a
logarithm threshold fixed by the slot exponent and the background bounds. -/
private theorem poleSweep_node_correction_threshold {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {M : ℝ} {pw : ℕ} (hM : 0 ≤ M) (νrow : Space m)
    (hpos : 0 < exponentOfCoordinates m νrow) {G : ℝ} (hG : 0 ≤ G)
    (htail : Real.exp (-G) * (∑ l : Fin m, if flagFirstIndex νrow < l.val then |νrow l| else 0) ≤
      νrow ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ / 2)
    (i j : Fin m) (θ η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, ∀ {W : PacketRequest m n k b} {εm : VanishingModulus} {T : PacketTest F n b W}
      (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
      (hm : 0 < m) {u : ℝ}, T.geometry.commonStart < u → εm.value u ≤ 1 →
      R ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u →
      (∀ l : Fin m, flagFirstIndex νrow < l.val →
        G ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u -
          T.path.referenceLog l u) →
      let ψ : ℝ → ℝ := fun v => T.path.referenceBackground v i - T.path.referenceBackground v j
      let p : ℝ → ℝ := fun v => θ * (Real.exp (-(∑ l : Fin m, νrow l *
        Real.exp (T.path.referenceLog l v))) * Real.exp (ψ v))
      |p u| ≤ η ∧ |deriv p u| ≤ η ∧ |deriv (deriv p) u| ≤ η := by
  by_cases hθ : θ = 0
  · refine ⟨0, ?_⟩
    intro W εm T hT hm u _hu _hε _hR _hgap ψ p
    have hp : p = fun _ : ℝ => 0 := by
      funext v
      simp [p, hθ]
    have hdp : deriv p u = 0 := by
      rw [hp]
      simp
    have hd2 : deriv (deriv p) u = 0 := by
      have hfun : deriv p = fun _ : ℝ => 0 := by
        rw [hp]
        funext v
        simp
      rw [hfun]
      simp
    refine ⟨?_, ?_, ?_⟩
    · simp [hp, abs_zero, hη.le]
    · simp [hdp, abs_zero, hη.le]
    · simp [hd2, abs_zero, hη.le]
  · let Ψ : ℝ := 2 * |κ.backgroundBound|
    let slope : ℝ := 2 * M
    let curv : ℝ := 2 * (2 * |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) ^ 2 +
        |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)))
    let K : ℝ := Real.exp Ψ * (2 + 2 * slope + slope ^ 2 + curv)
    have hK : 0 < K := by
      have hcurv : 0 ≤ curv := by
        dsimp [curv]
        have hden : 0 < κ.radius / 4 / (|M| + 1) := div_pos (div_pos κ.radius_pos (by norm_num)) (by positivity)
        have hsq : 0 < (κ.radius / 4 / (|M| + 1)) ^ 2 := sq_pos_of_pos hden
        have h1 : 0 ≤ |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) := div_nonneg (abs_nonneg _) hden.le
        have h2 : 0 ≤ 2 * |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) ^ 2 :=
          div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hsq.le
        exact mul_nonneg (by norm_num) (add_nonneg h2 h1)
      have hslope : 0 ≤ slope := by
        dsimp [slope]
        exact mul_nonneg (by norm_num) hM
      have hpoly : 0 < 2 + 2 * slope + slope ^ 2 + curv := by
        nlinarith [hslope, sq_nonneg slope, hcurv]
      exact mul_pos (Real.exp_pos _) hpoly
    have hδ : 0 < η / (|θ| * K) := div_pos hη (mul_pos (abs_pos.mpr hθ) hK)
    obtain ⟨R, hsmallR⟩ := poleSweep_exp_neg_sigma_small hM νrow hpos hG htail hδ
    refine ⟨R, ?_⟩
    intro W εm T hT hm u hu hε hlog hgap ψ p
    let r : ℝ → ℝ := fun v => Real.exp (-(∑ l : Fin m, νrow l * Real.exp (T.path.referenceLog l v)))
    let q : ℝ → ℝ := fun v => r v * Real.exp (ψ v)
    have hsmall := hsmallR hT hm hu hε hlog hgap
    have hphase := poleSweep_background_diff_jet g Φ κ hT hm hu hε i j
    have hψ0 : |ψ u| ≤ Ψ := by
      simpa [ψ, Ψ] using hphase.1
    have hψ1 : |deriv ψ u| ≤ slope := by
      simpa [ψ, slope] using hphase.2.1
    have hψ2 : |deriv (deriv ψ) u| ≤ curv := by
      simpa [ψ, curv] using hphase.2.2
    have hr0 : |r u| ≤ η / (|θ| * K) := by simpa [r] using hsmall.1
    have hr1 : |deriv r u| ≤ η / (|θ| * K) := by simpa [r] using hsmall.2.1
    have hr2 : |deriv (deriv r) u| ≤ 2 * (η / (|θ| * K)) := by simpa [r] using hsmall.2.2
    have hrAt := poleSweep_shift_weight_hasDeriv T.path νrow u
    have hψAt : HasDerivAt ψ (deriv ψ u) u := by
      let Bi : ℝ → ℝ := fun v => T.path.referenceBackground v i
      let Bj : ℝ → ℝ := fun v => T.path.referenceBackground v j
      have hBi := (poleSweep_referenceBackground_diff g Φ κ hT hm hu i).1
      have hBj := (poleSweep_referenceBackground_diff g Φ κ hT hm hu j).1
      have hsub := hBi.hasDerivAt.sub hBj.hasDerivAt
      have hfun : ψ = fun v => Bi v - Bj v := by
        funext v
        rfl
      have hpair : (fun v => Bi v - Bj v) = Bi - Bj := by
        funext v
        rfl
      have hAt : HasDerivAt (fun v => Bi v - Bj v) (deriv Bi u - deriv Bj u) u := by
        rw [hpair]
        exact hsub
      rw [← hfun] at hAt
      exact hAt.congr_deriv hAt.deriv.symm
    have hψDerivAt : HasDerivAt (deriv ψ) (deriv (deriv ψ) u) u := by
      let Bi : ℝ → ℝ := fun v => T.path.referenceBackground v i
      let Bj : ℝ → ℝ := fun v => T.path.referenceBackground v j
      have hBi2 := poleSweep_background_second_le g Φ κ hT hm hu hε i
      have hBj2 := poleSweep_background_second_le g Φ κ hT hm hu hε j
      have hnear : deriv ψ =ᶠ[𝓝 u] fun v => deriv Bi v - deriv Bj v := by
        filter_upwards [Ioi_mem_nhds hu] with v hv
        have hBiv := (poleSweep_referenceBackground_diff g Φ κ hT hm hv i).1
        have hBjv := (poleSweep_referenceBackground_diff g Φ κ hT hm hv j).1
        have hsub := hBiv.hasDerivAt.sub hBjv.hasDerivAt
        have hfun : (fun w => Bi w - Bj w) = Bi - Bj := by
          funext w
          rfl
        have hψv : ψ = fun w => Bi w - Bj w := by
          funext w
          rfl
        rw [hψv, hfun]
        simpa [Bi, Bj] using hsub.deriv
      have hdiff : DifferentiableAt ℝ (fun v => deriv Bi v - deriv Bj v) u :=
        (hBi2.1.hasDerivAt.sub hBj2.1.hasDerivAt).differentiableAt
      have hψd : DifferentiableAt ℝ (deriv ψ) u :=
        (hnear.differentiableAt_iff).mpr hdiff
      exact hψd.hasDerivAt
    have hq := poleSweep_exp_mul_deriv r ψ u hrAt.1 hrAt.2 hψAt hψDerivAt
    have hnearQ : deriv q =ᶠ[𝓝 u] fun v =>
        deriv r v * Real.exp (ψ v) + r v * (deriv ψ v * Real.exp (ψ v)) := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      have hrv := poleSweep_shift_weight_hasDeriv T.path νrow v
      let Bi : ℝ → ℝ := fun t => T.path.referenceBackground t i
      let Bj : ℝ → ℝ := fun t => T.path.referenceBackground t j
      have hBiv := (poleSweep_referenceBackground_diff g Φ κ hT hm hv i).1
      have hBjv := (poleSweep_referenceBackground_diff g Φ κ hT hm hv j).1
      have hψv : HasDerivAt ψ (deriv ψ v) v := by
        have hsub := hBiv.hasDerivAt.sub hBjv.hasDerivAt
        have hfun : ψ = fun t => Bi t - Bj t := by
          funext t
          rfl
        have hpair : (fun t => Bi t - Bj t) = Bi - Bj := by
          funext t
          rfl
        have hAt : HasDerivAt (fun t => Bi t - Bj t) (deriv Bi v - deriv Bj v) v := by
          rw [hpair]
          exact hsub
        rw [← hfun] at hAt
        exact hAt.congr_deriv hAt.deriv.symm
      have hmul := hrv.1.mul hψv.exp
      have hfun : r * (fun t => Real.exp (ψ t)) = q := by
        funext t
        rfl
      rw [hfun] at hmul
      exact hmul.deriv.trans (by
        congr 1
        exact congr_arg (fun t : ℝ => r v * t) (mul_comm (Real.exp (ψ v)) (deriv ψ v)))
    have hsecondQ : deriv (deriv q) u =
        Real.exp (ψ u) * (deriv (deriv r) u + 2 * deriv r u * deriv ψ u +
          r u * ((deriv ψ u) ^ 2 + deriv (deriv ψ) u)) := by
      exact hnearQ.deriv_eq.trans hq.2.deriv
    have hqBounds := poleSweep_exp_mul_bounds hψ0 hψ1 hψ2 hr0 hr1 hr2 hq.1.deriv hsecondQ
    have hp_fun : p = fun v => θ * q v := by
      funext v
      simp [p, q, r]
    have hfirstP : deriv p u = θ * deriv q u := by
      have hconst := (hq.1.congr_deriv hq.1.deriv.symm).const_mul θ
      rw [← hp_fun] at hconst
      exact hconst.deriv
    have hsecondP : deriv (deriv p) u = θ * deriv (deriv q) u := by
      have hnearP : deriv p =ᶠ[𝓝 u] fun v => θ * deriv q v := by
        filter_upwards [Ioi_mem_nhds hu, hnearQ] with v hvStart hv
        have hconst : deriv (fun t => θ * q t) v = θ * deriv q v := by
          have hvAt : HasDerivAt q (deriv q v) v := by
            have hform : HasDerivAt q
                (deriv r v * Real.exp (ψ v) + r v * (deriv ψ v * Real.exp (ψ v))) v := by
              have hrw := poleSweep_shift_weight_hasDeriv T.path νrow v
              let Bi : ℝ → ℝ := fun t => T.path.referenceBackground t i
              let Bj : ℝ → ℝ := fun t => T.path.referenceBackground t j
              have hBiv := (poleSweep_referenceBackground_diff g Φ κ hT hm hvStart i).1
              have hBjv := (poleSweep_referenceBackground_diff g Φ κ hT hm hvStart j).1
              have hψw : HasDerivAt ψ (deriv ψ v) v := by
                have hsub := hBiv.hasDerivAt.sub hBjv.hasDerivAt
                have hfun : ψ = fun t => Bi t - Bj t := by funext t; rfl
                have hpair : (fun t => Bi t - Bj t) = Bi - Bj := by funext t; rfl
                have hAt : HasDerivAt (fun t => Bi t - Bj t) (deriv Bi v - deriv Bj v) v := by
                  rw [hpair]
                  exact hsub
                rw [← hfun] at hAt
                exact hAt.congr_deriv hAt.deriv.symm
              have hmul := hrw.1.mul hψw.exp
              have hfun : r * (fun t => Real.exp (ψ t)) = q := by funext t; rfl
              rw [hfun] at hmul
              exact hmul.congr_deriv (by
                congr 1
                exact congr_arg (fun t : ℝ => r v * t) (mul_comm (Real.exp (ψ v)) (deriv ψ v)))
            exact hform.congr_deriv hform.deriv.symm
          exact (hvAt.const_mul θ).deriv
        rw [← hp_fun] at hconst
        exact hconst
      have hq2 : HasDerivAt (deriv q) (deriv (deriv q) u) u :=
        (hq.2.congr_of_eventuallyEq hnearQ).congr_deriv hsecondQ.symm
      have hnearDeriv := hnearP.deriv_eq
      exact hnearDeriv.trans (hq2.const_mul θ).deriv
    have hscaled : |p u| ≤ |θ| * (η / (|θ| * K) * Real.exp Ψ) ∧
        |deriv p u| ≤ |θ| * (η / (|θ| * K) * Real.exp Ψ * (1 + slope)) ∧
        |deriv (deriv p) u| ≤ |θ| * (η / (|θ| * K) * Real.exp Ψ *
          (2 + 2 * slope + slope ^ 2 + curv)) := by
      rw [hp_fun]
      exact poleSweep_const_mul_jet hqBounds.1 hqBounds.2.1 hqBounds.2.2
        (by simpa [hp_fun] using hfirstP) (by simpa [hp_fun] using hsecondP)
    have hden : |θ| * K ≠ 0 := mul_ne_zero (abs_pos.mpr hθ).ne' hK.ne'
    have hnonnegδ : 0 ≤ η / (|θ| * K) :=
      div_nonneg hη.le (mul_nonneg (abs_nonneg _) hK.le)
    have hpoly : (1 : ℝ) ≤ 2 + 2 * slope + slope ^ 2 + curv := by
      have hslope : 0 ≤ slope := by
        dsimp [slope]
        exact mul_nonneg (by norm_num) hM
      have hcurv : 0 ≤ curv := by
        dsimp [curv]
        have hrad : 0 < κ.radius / 4 / (|M| + 1) := div_pos (div_pos κ.radius_pos (by norm_num)) (by positivity)
        exact mul_nonneg (by norm_num) (add_nonneg
          (div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (sq_pos_of_pos hrad).le)
          (div_nonneg (abs_nonneg _) hrad.le))
      have hrest : 0 ≤ 2 * slope + slope ^ 2 + curv :=
        add_nonneg (add_nonneg (mul_nonneg (by norm_num) hslope) (sq_nonneg slope)) hcurv
      have hshift : (2 : ℝ) + 0 ≤ 2 + (2 * slope + slope ^ 2 + curv) := by
        calc (2 : ℝ) + 0 = 0 + 2 := by ring
          _ ≤ (2 * slope + slope ^ 2 + curv) + 2 := add_le_add_left hrest 2
          _ = 2 + (2 * slope + slope ^ 2 + curv) := by ring
      calc (1 : ℝ) ≤ 2 := by norm_num
        _ = 2 + 0 := by ring
        _ ≤ 2 + (2 * slope + slope ^ 2 + curv) := hshift
        _ = 2 + 2 * slope + slope ^ 2 + curv := by ring
    have hExpLe : Real.exp Ψ ≤ K := by
      calc Real.exp Ψ
          = Real.exp Ψ * 1 := by ring
        _ ≤ Real.exp Ψ * (2 + 2 * slope + slope ^ 2 + curv) :=
            mul_le_mul_of_nonneg_left hpoly (Real.exp_nonneg _)
        _ = K := by
            dsimp [K] <;> ring
    have hcancel : |θ| * (η / (|θ| * K)) * K = η := by
      calc |θ| * (η / (|θ| * K)) * K
          = η / (|θ| * K) * (|θ| * K) := by ring
        _ = η := div_mul_cancel₀ _ hden
    have hKpoly : K = Real.exp Ψ * (2 + 2 * slope + slope ^ 2 + curv) := by
      dsimp [K]
    have hbase :
        |θ| * (η / (|θ| * K)) * (Real.exp Ψ * (2 + 2 * slope + slope ^ 2 + curv)) = η := by
      rw [← hKpoly]
      exact hcancel
    refine ⟨?_, ?_, ?_⟩
    · exact (hscaled.1).trans (by
        calc |θ| * (η / (|θ| * K) * Real.exp Ψ)
            = |θ| * (η / (|θ| * K)) * Real.exp Ψ := by ring
          _ ≤ |θ| * (η / (|θ| * K)) * K :=
              mul_le_mul_of_nonneg_left hExpLe (mul_nonneg (abs_nonneg _) hnonnegδ)
          _ = η := hcancel)
    · have hgrow : 1 + slope ≤ 2 + 2 * slope + slope ^ 2 + curv := by
        have hslope : 0 ≤ slope := by
          dsimp [slope]
          exact mul_nonneg (by norm_num) hM
        have hcurv : 0 ≤ slope ^ 2 + curv :=
          add_nonneg (sq_nonneg slope) (by
            dsimp [curv]
            have hrad : 0 < κ.radius / 4 / (|M| + 1) := div_pos (div_pos κ.radius_pos (by norm_num)) (by positivity)
            exact mul_nonneg (by norm_num) (add_nonneg
              (div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (sq_pos_of_pos hrad).le)
              (div_nonneg (abs_nonneg _) hrad.le)))
        have h1 : 1 + slope ≤ 2 + 2 * slope := by
          dsimp [slope]
          linarith [hM]
        have h2 : 2 + 2 * slope ≤ 2 + 2 * slope + (slope ^ 2 + curv) :=
          le_add_of_nonneg_right hcurv
        have h3 : 2 + 2 * slope + (slope ^ 2 + curv) = 2 + 2 * slope + slope ^ 2 + curv := by
          ring
        exact h1.trans (h2.trans (le_of_eq h3))
      exact (hscaled.2.1).trans (by
        calc |θ| * (η / (|θ| * K) * Real.exp Ψ * (1 + slope))
            = |θ| * (η / (|θ| * K)) * (Real.exp Ψ * (1 + slope)) := by ring
          _ ≤ |θ| * (η / (|θ| * K)) * (Real.exp Ψ * (2 + 2 * slope + slope ^ 2 + curv)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hgrow (Real.exp_nonneg _))
                (mul_nonneg (abs_nonneg _) hnonnegδ)
          _ = η := hbase)
    · exact (hscaled.2.2).trans (le_of_eq (by
        calc |θ| * (η / (|θ| * K) * Real.exp Ψ * (2 + 2 * slope + slope ^ 2 + curv))
            = |θ| * (η / (|θ| * K)) * (Real.exp Ψ * (2 + 2 * slope + slope ^ 2 + curv)) := by ring
          _ = η := hbase))

/-- Along the real column, the real part of a clock is differentiable. -/
private theorem poleSweep_clock_hasDeriv {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (c : Fin 2) :
    let ρ : ℝ → ℝ := fun v => (((fastChartData A).clock c).value (T.ordinary.value (v : ℂ))).re
    HasDerivAt ρ (deriv ρ u) u := by
  intro ρ
  let γ : ℝ → ComplexSpace n := fun v => T.ordinary.value (v : ℂ)
  let gC : ComplexSpace n → ℂ := fun w => ((fastChartData A).clock c).value w
  have hγball : γ u ∈ Metric.ball (fun j => (b j : ℂ)) (κ.radius / 2) := by
    simpa [γ] using κ.box_inner (chartControlledTest_realColumn hT hm hu).2.1
  have hwide : γ u ∈ Metric.ball (fun j => (b j : ℂ)) (4 * κ.radius) := by
    rw [Metric.mem_ball]
    exact lt_trans (Metric.mem_ball.mp hγball) (by nlinarith [κ.radius_pos])
  have hord : γ u ∈ (fastChartData A).ordinaryDomain := κ.ball_inside hwide
  have hdom : γ u ∈ ((fastChartData A).clock c).domain := by
    change γ u ∈ (fastExtension D).domain ∩ ((fastChartData A).clock 0).domain ∩
      ((fastChartData A).clock 1).domain ∩ ⋂ j, ((fastChartData A).bounded j).domain at hord
    fin_cases c
    · exact hord.1.1.2
    · exact hord.1.2
  have hg : AnalyticAt ℂ gC (γ u) := by
    simpa [gC] using ((fastChartData A).clock c).analytic (γ u) hdom
  have hγ : DifferentiableAt ℝ γ u := by
    rw [differentiableAt_pi]
    intro i
    simpa [γ] using (poleSweep_ordinary_coord_analytic hT hm hu i).differentiableAt
  have hgv : DifferentiableAt ℝ (gC ∘ γ) u := by
    have hgR : DifferentiableAt ℝ gC (γ u) := hg.differentiableAt.restrictScalars ℝ
    have hfun : DifferentiableAt ℝ (fun t => gC (γ t)) u :=
      DifferentiableAt.fun_comp' (x := u) hgR hγ
    simpa [Function.comp_def] using hfun
  have hreal (v : ℝ) (hv : T.geometry.commonStart < v) :
      gC (γ v) = (((gC (γ v)).re : ℝ) : ℂ) := by
    have him : (gC (γ v)).im = 0 := by
      simpa [gC, γ] using
        (poleSweep_ordinary_complexify hT hm hv ▸
          poleSweep_clock_im_zero g Φ κ c (poleSweep_reference_mem_ball g Φ κ hT hm hv))
    exact poleSweep_eq_ofReal him
  have hBeq : (fun t => (ρ t : ℂ)) =ᶠ[𝓝 u] gC ∘ γ := by
    filter_upwards [Ioi_mem_nhds hu] with t ht
    symm
    simpa [gC, γ, ρ] using hreal t ht
  have hBC : DifferentiableAt ℝ (fun t => (ρ t : ℂ)) u :=
    (hBeq.differentiableAt_iff).mpr hgv
  have hρ : DifferentiableAt ℝ ρ u := by
    have hre := Complex.differentiable_re.differentiableAt.comp u hBC
    simpa [ρ, Function.comp_def, Complex.ofReal_re] using hre
  exact hρ.hasDerivAt

/-- The exponential of a negative reference background is a bounded real jet on the real column. -/
private theorem poleSweep_neg_background_exp_jet {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (hε : εm.value u ≤ 1) (l : Fin m) :
    let B : ℝ → ℝ := fun v => T.path.referenceBackground v l
    let β : ℝ → ℝ := fun v => Real.exp (-B v)
    let Ψ : ℝ := |κ.backgroundBound|
    let slope : ℝ := M
    let curv : ℝ := 2 * |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) ^ 2 + |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1))
    HasDerivAt β (deriv β u) u ∧ HasDerivAt (deriv β) (deriv (deriv β) u) u ∧
      |β u| ≤ Real.exp Ψ ∧
      |deriv β u| ≤ Real.exp Ψ * (1 + slope) ∧
      |deriv (deriv β) u| ≤ Real.exp Ψ * (2 + 2 * slope + slope ^ 2 + curv) := by
  intro B β Ψ slope curv
  let ψ : ℝ → ℝ := fun v => -B v
  let r : ℝ → ℝ := fun _ => 1
  have hB : DifferentiableAt ℝ B u :=
    (poleSweep_referenceBackground_diff g Φ κ hT hm hu l).1
  have hmargin := poleSweep_column_margin g Φ κ hT hm hu
  have hself : T.ordinary.value (u : ℂ) ∈
      Metric.ball (T.ordinary.value (u : ℂ)) (κ.radius / 2) :=
    Metric.mem_ball_self (div_pos κ.radius_pos (by norm_num))
  have hBabs : |B u| ≤ Ψ := by
    have hbg := poleSweep_background_ofReal g Φ κ hT hm hu l
    have hle := hmargin.2 (T.ordinary.value (u : ℂ)) hself l
    rw [hbg, Complex.norm_real, Real.norm_eq_abs] at hle
    simpa [B, Ψ] using hle
  have hψ0 : |ψ u| ≤ Ψ := by
    have hfun : ψ u = -B u := rfl
    rw [hfun, abs_neg]
    exact hBabs
  have hψ1eq : deriv ψ u = -deriv B u := by
    have hneg := hB.hasDerivAt.neg
    have hfun : ψ = fun v => -B v := by funext v; rfl
    rw [hfun]
    exact hneg.deriv
  have hψ1 : |deriv ψ u| ≤ slope := by
    rw [hψ1eq, abs_neg]
    simpa [B, slope] using hT.2.2.2.2.1 l u hu
  have hnearψ : deriv ψ =ᶠ[𝓝 u] fun v => -deriv B v := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    have hBv := (poleSweep_referenceBackground_diff g Φ κ hT hm hv l).1
    have hneg := hBv.hasDerivAt.neg
    have hfun : ψ = fun t => -B t := by funext t; rfl
    rw [hfun]
    exact hneg.deriv
  have hB2 := (poleSweep_background_second_le g Φ κ hT hm hu hε l).1
  have hneg2 := hB2.hasDerivAt.neg
  have hψ2eq : deriv (deriv ψ) u = -deriv (deriv B) u :=
    hnearψ.deriv_eq.trans hneg2.deriv
  have hψAt : HasDerivAt ψ (deriv ψ u) u := by
    have hneg := hB.hasDerivAt.neg
    have hfun : ψ = fun v => -B v := by funext v; rfl
    have hAt : HasDerivAt (fun v => -B v) (-deriv B u) u := hneg
    rw [← hfun] at hAt
    exact hAt.congr_deriv hAt.deriv.symm
  have hψDerivAt : HasDerivAt (deriv ψ) (deriv (deriv ψ) u) u :=
    (hneg2.congr_of_eventuallyEq hnearψ).congr_deriv hψ2eq.symm
  have hψ2 : |deriv (deriv ψ) u| ≤ curv := by
    rw [hψ2eq, abs_neg]
    simpa [B, curv] using (poleSweep_background_second_le g Φ κ hT hm hu hε l).2
  have hr : HasDerivAt r (deriv r u) u := by
    have hconst := hasDerivAt_const u (1 : ℝ)
    simpa [r] using hconst.congr_deriv hconst.deriv.symm
  have hzero : deriv r = fun _ : ℝ => 0 := by
    funext v
    have hconst := hasDerivAt_const v (1 : ℝ)
    simpa [r] using hconst.deriv
  have hr2 : HasDerivAt (deriv r) (deriv (deriv r) u) u := by
    rw [hzero]
    have hconst := hasDerivAt_const u (0 : ℝ)
    exact hconst.congr_deriv hconst.deriv.symm
  have hq := poleSweep_exp_mul_deriv r ψ u hr hr2 hψAt hψDerivAt
  have hnearQ : deriv (fun v => r v * Real.exp (ψ v)) =ᶠ[𝓝 u]
      fun v => deriv r v * Real.exp (ψ v) + r v * (deriv ψ v * Real.exp (ψ v)) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    have hBv := (poleSweep_referenceBackground_diff g Φ κ hT hm hv l).1
    have hψv : HasDerivAt ψ (deriv ψ v) v := by
      have hneg := hBv.hasDerivAt.neg
      have hfun : ψ = fun t => -B t := by funext t; rfl
      have hAt : HasDerivAt (fun t => -B t) (-deriv B v) v := hneg
      rw [← hfun] at hAt
      exact hAt.congr_deriv hAt.deriv.symm
    have hrv : HasDerivAt r (deriv r v) v := by
      have hconst := hasDerivAt_const v (1 : ℝ)
      simpa [r] using hconst.congr_deriv hconst.deriv.symm
    have hmul := hrv.mul hψv.exp
    have hfun : r * (fun t => Real.exp (ψ t)) = fun t => r t * Real.exp (ψ t) := by
      funext t
      rfl
    rw [hfun] at hmul
    exact hmul.deriv.trans (by
      congr 1
      exact congr_arg (fun t : ℝ => r v * t) (mul_comm (Real.exp (ψ v)) (deriv ψ v)))
  have hsecondQ : deriv (deriv (fun v => r v * Real.exp (ψ v))) u =
      Real.exp (ψ u) * (deriv (deriv r) u + 2 * deriv r u * deriv ψ u +
        r u * ((deriv ψ u) ^ 2 + deriv (deriv ψ) u)) :=
    hnearQ.deriv_eq.trans hq.2.deriv
  have hr0 : |r u| ≤ 1 := by simp [r]
  have hdu : deriv r u = 0 := by
    rw [hzero]
  have hd2 : deriv (deriv r) u = 0 := by
    rw [hzero]
    exact (hasDerivAt_const u (0 : ℝ)).deriv
  have hr1 : |deriv r u| ≤ 1 := by
    rw [hdu, abs_zero]
    norm_num
  have hr2 : |deriv (deriv r) u| ≤ 2 * 1 := by
    rw [hd2, abs_zero]
    norm_num
  have hbnd := poleSweep_exp_mul_bounds hψ0 hψ1 hψ2 hr0 hr1 hr2 hq.1.deriv hsecondQ
  have hβfun : β = fun v => r v * Real.exp (ψ v) := by
    funext v
    simp [β, r, ψ, B]
  have hAtβ : HasDerivAt β (deriv β u) u := by
    have hAt := hq.1
    rw [← hβfun] at hAt
    exact hAt.congr_deriv hAt.deriv.symm
  have hnearβ : deriv β =ᶠ[𝓝 u]
      fun v => deriv r v * Real.exp (ψ v) + r v * (deriv ψ v * Real.exp (ψ v)) :=
    (Filter.EventuallyEq.of_eq (congr_arg deriv hβfun)).trans hnearQ
  have hsecβ : deriv (deriv β) u =
      Real.exp (ψ u) * (deriv (deriv r) u + 2 * deriv r u * deriv ψ u +
        r u * ((deriv ψ u) ^ 2 + deriv (deriv ψ) u)) :=
    hnearβ.deriv_eq.trans hq.2.deriv
  have hAtβ2 : HasDerivAt (deriv β) (deriv (deriv β) u) u :=
    (hq.2.congr_of_eventuallyEq hnearβ).congr_deriv hsecβ.symm
  refine ⟨hAtβ, hAtβ2, ?_, ?_, ?_⟩
  · rw [hβfun]
    exact hbnd.1.trans (le_of_eq (by ring : (1 : ℝ) * Real.exp Ψ = Real.exp Ψ))
  · have hde : deriv β = deriv (fun v => r v * Real.exp (ψ v)) := congr_arg deriv hβfun
    rw [hde]
    exact hbnd.2.1.trans
      (le_of_eq (by ring : (1 : ℝ) * Real.exp Ψ * (1 + slope) = Real.exp Ψ * (1 + slope)))
  · have hde : deriv β = deriv (fun v => r v * Real.exp (ψ v)) := congr_arg deriv hβfun
    rw [hde]
    exact hbnd.2.2.trans (le_of_eq (by ring :
      (1 : ℝ) * Real.exp Ψ * (2 + 2 * slope + slope ^ 2 + curv) =
        Real.exp Ψ * (2 + 2 * slope + slope ^ 2 + curv)))

/-- An ordinary correction `θ exp(-σ) exp(-B) ρ` is smaller than a prescribed tolerance past a
logarithm threshold fixed by the leading exponent, the background, and the clock bound. -/
private theorem poleSweep_ordinary_correction_threshold {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {M : ℝ} {pw : ℕ} (hM : 0 ≤ M) (νrow : Space m)
    (hpos : 0 < exponentOfCoordinates m νrow) {G : ℝ} (hG : 0 ≤ G)
    (htail : Real.exp (-G) * (∑ l : Fin m, if flagFirstIndex νrow < l.val then |νrow l| else 0) ≤
      νrow ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ / 2)
    (c : Fin 2) (node : Fin m) (θ η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, ∀ {W : PacketRequest m n k b} {εm : VanishingModulus} {T : PacketTest F n b W}
      (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
      (hm : 0 < m) {u : ℝ}, T.geometry.commonStart < u → εm.value u ≤ 1 →
      R ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u →
      (∀ j : Fin m, flagFirstIndex νrow < j.val →
        G ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u -
          T.path.referenceLog j u) →
      let r : ℝ → ℝ := fun v => Real.exp (-(∑ j : Fin m, νrow j *
        Real.exp (T.path.referenceLog j v)))
      let β : ℝ → ℝ := fun v => Real.exp (-T.path.referenceBackground v node)
      let ρ : ℝ → ℝ := fun v => (((fastChartData A).clock c).value (T.ordinary.value (v : ℂ))).re
      let p : ℝ → ℝ := fun v => θ * r v * β v * ρ v
      |p u| ≤ η ∧ |deriv p u| ≤ η ∧ |deriv (deriv p) u| ≤ η := by
  by_cases hθ : θ = 0
  · refine ⟨0, ?_⟩
    intro W εm T hT hm u _hu _hε _hR _hgap r β ρ p
    have hp : p = fun _ : ℝ => 0 := by
      funext v
      simp [p, hθ]
    have hdp : deriv p u = 0 := by
      rw [hp]
      simp
    have hd2 : deriv (deriv p) u = 0 := by
      have hfun : deriv p = fun _ : ℝ => 0 := by
        rw [hp]
        funext v
        simp
      rw [hfun]
      simp
    refine ⟨?_, ?_, ?_⟩
    · simp [hp, abs_zero, hη.le]
    · simp [hdp, abs_zero, hη.le]
    · simp [hd2, abs_zero, hη.le]
  · obtain ⟨C, hC0, hC⟩ := poleSweep_clock_norm_bound g Φ κ c
    let Ψ : ℝ := |κ.backgroundBound|
    let slope : ℝ := M
    let curv : ℝ := 2 * |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1)) ^ 2 +
      |κ.backgroundBound| / (κ.radius / 4 / (|M| + 1))
    let G0 : ℝ := Real.exp Ψ
    let G1 : ℝ := Real.exp Ψ * (1 + slope)
    let G2 : ℝ := Real.exp Ψ * (2 + 2 * slope + slope ^ 2 + curv)
    let C1 : ℝ := C / (κ.radius / 4 / (|M| + 1))
    let C2 : ℝ := 2 * C / (κ.radius / 4 / (|M| + 1)) ^ 2 + C / (κ.radius / 4 / (|M| + 1))
    let Kβ : ℝ := 2 * G0 + 2 * G1 + G2
    let Kc : ℝ := C + 2 * C1 + C2 + 1
    let K : ℝ := |θ| * Kβ * Kc
    have hrad : 0 < κ.radius / 4 / (|M| + 1) := div_pos (div_pos κ.radius_pos (by norm_num)) (by positivity)
    have hcurv : 0 ≤ curv := by
      dsimp [curv]
      have hsq : 0 < (κ.radius / 4 / (|M| + 1)) ^ 2 := sq_pos_of_pos hrad
      exact add_nonneg
        (div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hsq.le)
        (div_nonneg (abs_nonneg _) hrad.le)
    have hG0 : 0 < G0 := by
      dsimp [G0]
      exact Real.exp_pos _
    have hG1 : 0 ≤ G1 := by
      dsimp [G1, slope]
      exact mul_nonneg (Real.exp_nonneg _) (add_nonneg (by norm_num) hM)
    have hG2 : 0 ≤ G2 := by
      dsimp [G2, slope]
      exact mul_nonneg (Real.exp_nonneg _)
        (add_nonneg (add_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) hM))
          (sq_nonneg M)) hcurv)
    have hKβ : 0 < Kβ := by
      have hrest : 0 ≤ 2 * G1 + G2 :=
        add_nonneg (mul_nonneg (by norm_num) hG1) hG2
      calc (0 : ℝ) < 2 * G0 := mul_pos (by norm_num) hG0
        _ ≤ 2 * G0 + (2 * G1 + G2) := le_add_of_nonneg_right hrest
        _ = Kβ := by dsimp [Kβ] <;> ring
    have hC1 : 0 ≤ C1 := by
      dsimp [C1]
      exact div_nonneg hC0 hrad.le
    have hC2 : 0 ≤ C2 := by
      dsimp [C2]
      exact add_nonneg
        (div_nonneg (mul_nonneg (by norm_num) hC0) (sq_pos_of_pos hrad).le)
        (div_nonneg hC0 hrad.le)
    have hKc : 0 < Kc := by
      have hrest : 0 ≤ C + 2 * C1 + C2 :=
        add_nonneg (add_nonneg hC0 (mul_nonneg (by norm_num) hC1)) hC2
      calc (0 : ℝ) < 1 := by norm_num
        _ = 0 + 1 := by ring
        _ ≤ (C + 2 * C1 + C2) + 1 := add_le_add_left hrest 1
        _ = Kc := by dsimp [Kc] <;> ring
    have hK : 0 < K := by
      dsimp [K]
      exact mul_pos (mul_pos (abs_pos.mpr hθ) hKβ) hKc
    have hδ : 0 < η / K := div_pos hη hK
    obtain ⟨R, hsmallR⟩ := poleSweep_exp_neg_sigma_small hM νrow hpos hG htail hδ
    refine ⟨R, ?_⟩
    intro W εm T hT hm u hu hε hlog hgap r β ρ p
    let δ : ℝ := η / K
    let F0 : ℝ := |θ| * δ
    let F2 : ℝ := |θ| * (2 * δ)
    let q : ℝ → ℝ := fun v => θ * r v
    let s : ℝ → ℝ := fun v => q v * β v
    have hsmall := hsmallR hT hm hu hε hlog hgap
    have hr0 : |r u| ≤ δ := by simpa [r, δ] using hsmall.1
    have hr1 : |deriv r u| ≤ δ := by simpa [r, δ] using hsmall.2.1
    have hr2 : |deriv (deriv r) u| ≤ 2 * δ := by simpa [r, δ] using hsmall.2.2
    have hrAt := poleSweep_shift_weight_hasDeriv T.path νrow u
    have hfirstQ : deriv (fun v => θ * r v) u = θ * deriv r u :=
      (hrAt.1.const_mul θ).deriv
    have hnearQ : deriv (fun v => θ * r v) =ᶠ[𝓝 u] fun v => θ * deriv r v := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      exact ((poleSweep_shift_weight_hasDeriv T.path νrow v).1.const_mul θ).deriv
    have hsecondQ : deriv (deriv (fun v => θ * r v)) u = θ * deriv (deriv r) u :=
      hnearQ.deriv_eq.trans (hrAt.2.const_mul θ).deriv
    have hqBnd := poleSweep_const_mul_jet hr0 hr1 hr2 hfirstQ hsecondQ
    have hqNear (v : ℝ) : HasDerivAt q (deriv q v) v := by
      have hrw := (poleSweep_shift_weight_hasDeriv T.path νrow v).1.const_mul θ
      have hfun : (fun t => θ * r t) = q := by funext t; rfl
      rw [hfun] at hrw
      exact hrw.congr_deriv hrw.deriv.symm
    have hderivQ : deriv q = fun v => θ * deriv r v := by
      funext v
      have hrw := (poleSweep_shift_weight_hasDeriv T.path νrow v).1.const_mul θ
      have hfun : (fun t => θ * r t) = q := by funext t; rfl
      rw [hfun] at hrw
      exact hrw.deriv
    have hq2 : HasDerivAt (deriv q) (deriv (deriv q) u) u := by
      have hmul := hrAt.2.const_mul θ
      have hfun : (fun y => θ * deriv r y) = deriv q := hderivQ.symm
      rw [hfun] at hmul
      exact hmul.congr_deriv hmul.deriv.symm
    have hβJet := poleSweep_neg_background_exp_jet g Φ κ hT hm hu hε node
    have hβNear (v : ℝ) (hv : T.geometry.commonStart < v) : HasDerivAt β (deriv β v) v := by
      have hBv := (poleSweep_referenceBackground_diff g Φ κ hT hm hv node).1
      have hexp := hBv.hasDerivAt.neg.exp
      have hfun : (fun x => Real.exp ((-fun t => T.path.referenceBackground t node) x)) = β := by
        funext x
        simp [β]
      rw [hfun] at hexp
      exact hexp.congr_deriv hexp.deriv.symm
    have hβ0 : |β u| ≤ G0 := by simpa [β, G0, Ψ] using hβJet.2.2.1
    have hβ1 : |deriv β u| ≤ G1 := by simpa [β, G1, Ψ, slope] using hβJet.2.2.2.1
    have hβ2b : |deriv (deriv β) u| ≤ G2 := by
      simpa [β, G2, Ψ, slope, curv] using hβJet.2.2.2.2
    have hβAt : HasDerivAt β (deriv β u) u := hβNear u hu
    have hβ2 : HasDerivAt (deriv β) (deriv (deriv β) u) u := by
      simpa [β] using hβJet.2.1
    have hmulS := poleSweep_mul_deriv q β u (hqNear u) hq2 hβAt hβ2
    have hnearS : deriv s =ᶠ[𝓝 u] fun v => deriv q v * β v + q v * deriv β v := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      have hmul := (hqNear v).mul (hβNear v hv)
      have hfun : q * β = s := by funext t; rfl
      rw [hfun] at hmul
      exact hmul.deriv
    have hsecondS : deriv (deriv s) u =
        deriv (deriv q) u * β u + 2 * deriv q u * deriv β u + q u * deriv (deriv β) u :=
      hnearS.deriv_eq.trans hmulS.2.deriv
    have hF0 : 0 ≤ F0 := mul_nonneg (abs_nonneg _) (le_of_lt hδ)
    have hF2 : 0 ≤ F2 := mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (le_of_lt hδ))
    have hsBnd := poleSweep_mul_bounds (f := q) (g := β)
      (by simpa [q] using hqBnd.1) (by simpa [q] using hqBnd.2.1) (by simpa [q] using hqBnd.2.2)
      hβ0 hβ1 hβ2b hF0 hF0 hF2 (le_of_lt hG0) hG1 hG2
      hmulS.1.deriv (by simpa [s] using hsecondS)
    let H0 : ℝ := F0 * Kβ
    have hH0 : 0 ≤ H0 := mul_nonneg hF0 (le_of_lt hKβ)
    have hG0le : G0 ≤ Kβ := by
      have hrest : 0 ≤ G0 + 2 * G1 + G2 :=
        add_nonneg (add_nonneg (le_of_lt hG0) (mul_nonneg (by norm_num) hG1)) hG2
      calc G0 ≤ G0 + (G0 + 2 * G1 + G2) := le_add_of_nonneg_right hrest
        _ = Kβ := by dsimp [Kβ] <;> ring
    have hGsumle : G0 + G1 ≤ Kβ := by
      have hrest : 0 ≤ G0 + G1 + G2 :=
        add_nonneg (add_nonneg (le_of_lt hG0) hG1) hG2
      calc G0 + G1 ≤ (G0 + G1) + (G0 + G1 + G2) := le_add_of_nonneg_right hrest
        _ = Kβ := by dsimp [Kβ] <;> ring
    have hF2eq : F2 = 2 * F0 := by
      dsimp [F2, F0]
      ring
    have hs0 : |s u| ≤ H0 := by
      have hstep : |s u| ≤ F0 * G0 := by simpa [s] using hsBnd.1
      exact hstep.trans (mul_le_mul_of_nonneg_left hG0le hF0)
    have hs1 : |deriv s u| ≤ H0 := by
      have hstep : |deriv s u| ≤ F0 * G0 + F0 * G1 := by simpa [s] using hsBnd.2.1
      have hsum : F0 * G0 + F0 * G1 = F0 * (G0 + G1) := by ring
      have hle : F0 * (G0 + G1) ≤ F0 * Kβ := mul_le_mul_of_nonneg_left hGsumle hF0
      exact hstep.trans (by rw [hsum]; exact hle)
    have hs2b : |deriv (deriv s) u| ≤ H0 := by
      have hstep : |deriv (deriv s) u| ≤ F2 * G0 + 2 * F0 * G1 + F0 * G2 := by
        simpa [s] using hsBnd.2.2
      have hrew : F2 * G0 + 2 * F0 * G1 + F0 * G2 = F0 * Kβ := by
        rw [hF2eq]
        dsimp [Kβ]
        ring
      exact hstep.trans (le_of_eq hrew)
    have hρAt := poleSweep_clock_hasDeriv g Φ κ hT hm hu c
    have hρJet := poleSweep_clock_jet_le g Φ κ hT hm hu hε c hC0 hC
    have hρ0 : |ρ u| ≤ C := by simpa [ρ] using hρJet.2.1
    have hρ1 : |deriv ρ u| ≤ C1 := by simpa [ρ, C1] using hρJet.2.2.1
    have hρ2b : |deriv (deriv ρ) u| ≤ C2 := by simpa [ρ, C2] using hρJet.2.2.2
    have hρ2 : HasDerivAt (deriv ρ) (deriv (deriv ρ) u) u := by
      simpa [ρ] using hρJet.1.hasDerivAt
    have hρHas : HasDerivAt ρ (deriv ρ u) u := by
      simpa [ρ] using hρAt
    have hρNear (v : ℝ) (hv : T.geometry.commonStart < v) : HasDerivAt ρ (deriv ρ v) v := by
      simpa [ρ] using poleSweep_clock_hasDeriv g Φ κ hT hm hv c
    have hs2 : HasDerivAt (deriv s) (deriv (deriv s) u) u :=
      (hmulS.2.congr_of_eventuallyEq hnearS).congr_deriv hsecondS.symm
    have hsAt : HasDerivAt s (deriv s u) u := by
      have hmul := (hqNear u).mul hβAt
      have hfun : q * β = s := by funext t; rfl
      rw [hfun] at hmul
      exact hmul.congr_deriv hmul.deriv.symm
    have hmulP := poleSweep_mul_deriv s ρ u hsAt hs2 hρHas hρ2
    have hnearP : deriv (fun v => s v * ρ v) =ᶠ[𝓝 u]
        fun v => deriv s v * ρ v + s v * deriv ρ v := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      have hmul := (by
        have hAt := (hqNear v).mul (hβNear v hv)
        have hfun : q * β = s := by funext t; rfl
        rw [hfun] at hAt
        exact hAt.congr_deriv hAt.deriv.symm : HasDerivAt s (deriv s v) v).mul (hρNear v hv)
      exact hmul.deriv
    have hsecondP : deriv (deriv (fun v => s v * ρ v)) u =
        deriv (deriv s) u * ρ u + 2 * deriv s u * deriv ρ u + s u * deriv (deriv ρ) u :=
      hnearP.deriv_eq.trans hmulP.2.deriv
    have hpBnd := poleSweep_mul_bounds hs0 hs1 hs2b hρ0 hρ1 hρ2b hH0 hH0 hH0 hC0 hC1 hC2
      hmulP.1.deriv hsecondP
    have hpFun : p = fun v => s v * ρ v := by
      funext v
      simp [p, s, q]
    have hdp : deriv p = deriv (fun v => s v * ρ v) := congr_arg deriv hpFun
    have hd2p : deriv (deriv p) = deriv (deriv (fun v => s v * ρ v)) := congr_arg deriv hdp
    have hcancel : H0 * Kc = η := by
      have hden : K ≠ 0 := hK.ne'
      have hKeq : K = |θ| * Kβ * Kc := by
        dsimp [K]
      calc H0 * Kc = F0 * Kβ * Kc := by dsimp [H0]
        _ = (|θ| * δ) * Kβ * Kc := by dsimp [F0]
        _ = |θ| * (η / K) * Kβ * Kc := by dsimp [δ]
        _ = η / K * K := by rw [hKeq]; ring
        _ = η := div_mul_cancel₀ _ hden
    have hCsum : C + 2 * C1 + C2 ≤ Kc := by
      calc C + 2 * C1 + C2 ≤ C + 2 * C1 + C2 + 1 := le_add_of_nonneg_right (by norm_num)
        _ = Kc := by dsimp [Kc] <;> ring
    have hCpair : C + C1 ≤ Kc := by
      have hle : C + C1 ≤ C + 2 * C1 + C2 := by
        have hrest : 0 ≤ C1 + C2 := add_nonneg hC1 hC2
        calc C + C1 ≤ (C + C1) + (C1 + C2) := le_add_of_nonneg_right hrest
          _ = C + 2 * C1 + C2 := by ring
      exact hle.trans hCsum
    have hCle : C ≤ Kc := by
      have hle : C ≤ C + (2 * C1 + C2) :=
        le_add_of_nonneg_right (add_nonneg (mul_nonneg (by norm_num) hC1) hC2)
      exact (hle.trans (le_of_eq (by ring : C + (2 * C1 + C2) = C + 2 * C1 + C2))).trans hCsum
    refine ⟨?_, ?_, ?_⟩
    · rw [hpFun]
      exact hpBnd.1.trans ((mul_le_mul_of_nonneg_left hCle hH0).trans (le_of_eq hcancel))
    · rw [hdp]
      have hstep : |deriv (fun v => s v * ρ v) u| ≤ H0 * C + H0 * C1 := hpBnd.2.1
      have hsum : H0 * C + H0 * C1 = H0 * (C + C1) := by ring
      exact hstep.trans (by
        rw [hsum]
        exact (mul_le_mul_of_nonneg_left hCpair hH0).trans (le_of_eq hcancel))
    · rw [hd2p]
      have hstep : |deriv (deriv (fun v => s v * ρ v)) u| ≤
          H0 * C + 2 * H0 * C1 + H0 * C2 := hpBnd.2.2
      have hsum : H0 * C + 2 * H0 * C1 + H0 * C2 = H0 * (C + 2 * C1 + C2) := by ring
      exact hstep.trans (by
        rw [hsum]
        exact (mul_le_mul_of_nonneg_left hCsum hH0).trans (le_of_eq hcancel))

/-- On the real column, a node correction that has not yet been extracted is the real monomial
`θ exp(-σ) exp(B_l - B_lead)`. -/
private theorem poleSweep_thetaNode_term_re {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (ν : ℝ) (hν : 0 ≤ ν) {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (c : Fin 2) (l : Fin m) (j : ℕ)
    (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count)
    (hslot : ((fastSlotEquiv g).symm t).1 = FastSlot.thetaNode c l)
    (hnot : ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t) :
    (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j
          (T.input (u : ℂ))).1 t).re =
      (g.clockRow c l / g.leadingCoeff c) *
        Real.exp (-(∑ i : Fin m, (F.coefficient (g.leadingNode c) - F.coefficient l) i *
          Real.exp (T.path.referenceLog i u))) *
        Real.exp (T.path.referenceBackground u l -
          T.path.referenceBackground u (g.leadingNode c)) := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  let s := (fastSlotEquiv g).symm t
  let x := T.input (u : ℂ)
  have hy : (P.pointAt j x).1 t = P.argument t x := by
    have hneg : ¬ P.Early j t := by simpa [P] using hnot
    simp [FlagPresentation.pointAt, hneg]
  have harg : P.argument t x =
      flagShiftFrom (fastExtension D) 0 (P.exponent t) x * P.factor t (complexOrdinaryPart x) := rfl
  have hord : complexOrdinaryPart x = T.ordinary.value (u : ℂ) := by
    funext i
    simp [x, PacketTest.input, complexOrdinaryPart, Fin.append_left]
  have hexp : P.exponent t = F.coefficient (g.leadingNode c) - F.coefficient l := by
    change fastSlotExponent g (fastOmega S) ν s.1 = _
    rw [hslot]
    rfl
  have hθ : fastThetaCoeff g c s.1 =
      ((g.clockRow c l / g.leadingCoeff c : ℝ) : ℂ) := by
    rw [hslot]
    simp [fastThetaCoeff]
  have hshift := poleSweep_shift_ofReal g Φ κ ν hν hT hm hu (P.exponent t)
  have hshift' : flagShiftFrom (fastExtension D) 0
      (F.coefficient (g.leadingNode c) - F.coefficient l) x =
      (Real.exp (-(∑ i : Fin m, (F.coefficient (g.leadingNode c) - F.coefficient l) i *
        Real.exp (T.path.referenceLog i u))) : ℂ) := by
    simpa [x, hexp] using hshift
  have hB : P.factor t (T.ordinary.value (u : ℂ)) =
      (Real.exp (T.path.referenceBackground u l -
        T.path.referenceBackground u (g.leadingNode c)) : ℂ) := by
    have hf : P.factor t = fastSlotFactor g (fastChartData A) (fastOmega S) ν s.1 := rfl
    rw [hf, hslot]
    simp only [fastSlotFactor]
    rw [poleSweep_background_ofReal g Φ κ hT hm hu l,
      poleSweep_background_ofReal g Φ κ hT hm hu (g.leadingNode c),
      ← Complex.ofReal_sub, ← Complex.ofReal_exp]
  rw [hy, harg, hord, hθ, hexp, hshift', hB]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- On the real column, an ordinary correction that has not yet been extracted is the real monomial
`θ exp(-σ) exp(-B_lead) ρ`. -/
private theorem poleSweep_thetaOrdinary_term_re {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (ν : ℝ) (hν : 0 ≤ ν) {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (c : Fin 2) (j : ℕ)
    (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count)
    (hslot : ((fastSlotEquiv g).symm t).1 = FastSlot.thetaOrdinary c)
    (hnot : ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t) :
    (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j
          (T.input (u : ℂ))).1 t).re =
      (g.leadingCoeff c)⁻¹ *
        Real.exp (-(∑ i : Fin m, F.coefficient (g.leadingNode c) i *
          Real.exp (T.path.referenceLog i u))) *
        Real.exp (-T.path.referenceBackground u (g.leadingNode c)) *
        (((fastChartData A).clock c).value (T.ordinary.value (u : ℂ))).re := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  let s := (fastSlotEquiv g).symm t
  let x := T.input (u : ℂ)
  have hy : (P.pointAt j x).1 t = P.argument t x := by
    have hneg : ¬ P.Early j t := by simpa [P] using hnot
    simp [FlagPresentation.pointAt, hneg]
  have harg : P.argument t x =
      flagShiftFrom (fastExtension D) 0 (P.exponent t) x * P.factor t (complexOrdinaryPart x) := rfl
  have hord : complexOrdinaryPart x = T.ordinary.value (u : ℂ) := by
    funext i
    simp [x, PacketTest.input, complexOrdinaryPart, Fin.append_left]
  have hexp : P.exponent t = F.coefficient (g.leadingNode c) := by
    change fastSlotExponent g (fastOmega S) ν s.1 = _
    rw [hslot]
    rfl
  have hθ : fastThetaCoeff g c s.1 = (((g.leadingCoeff c)⁻¹ : ℝ) : ℂ) := by
    rw [hslot]
    simp [fastThetaCoeff]
  have hshift := poleSweep_shift_ofReal g Φ κ ν hν hT hm hu (P.exponent t)
  have hshift' : flagShiftFrom (fastExtension D) 0 (F.coefficient (g.leadingNode c)) x =
      (Real.exp (-(∑ i : Fin m, F.coefficient (g.leadingNode c) i *
        Real.exp (T.path.referenceLog i u))) : ℂ) := by
    simpa [x, hexp] using hshift
  have hclock : ((fastChartData A).clock c).value (T.ordinary.value (u : ℂ)) =
      ((((fastChartData A).clock c).value (T.ordinary.value (u : ℂ))).re : ℂ) := by
    apply poleSweep_eq_ofReal
    rw [poleSweep_ordinary_complexify hT hm hu]
    exact poleSweep_clock_im_zero g Φ κ c (poleSweep_reference_mem_ball g Φ κ hT hm hu)
  have hB : Complex.exp (-(fastExtension D).background (T.ordinary.value (u : ℂ))
      (g.leadingNode c)) =
      (Real.exp (-T.path.referenceBackground u (g.leadingNode c)) : ℂ) := by
    rw [poleSweep_background_ofReal g Φ κ hT hm hu (g.leadingNode c),
      ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  have hfac : P.factor t (T.ordinary.value (u : ℂ)) =
      ((fastChartData A).clock c).value (T.ordinary.value (u : ℂ)) *
        Complex.exp (-(fastExtension D).background (T.ordinary.value (u : ℂ))
          (g.leadingNode c)) := by
    have hf : P.factor t = fastSlotFactor g (fastChartData A) (fastOmega S) ν s.1 := rfl
    rw [hf, hslot]
    rfl
  rw [hy, harg, hord, hθ, hexp, hshift', hfac, hclock, hB]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- A real node correction and its first two derivatives are smaller than a prescribed tolerance past
the logarithm threshold of its shift. -/
private theorem poleSweep_thetaNode_term_jet {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {M : ℝ} {pw : ℕ} (hM : 0 ≤ M) (ν : ℝ) (hν : 0 ≤ ν) (νrow : Space m)
    (hpos : 0 < exponentOfCoordinates m νrow) {G : ℝ} (hG : 0 ≤ G)
    (htail : Real.exp (-G) * (∑ i : Fin m, if flagFirstIndex νrow < i.val then |νrow i| else 0) ≤
      νrow ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ / 2)
    (c : Fin 2) (l : Fin m) (j : ℕ)
    (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count)
    (hslot : ((fastSlotEquiv g).symm t).1 = FastSlot.thetaNode c l)
    (hnot : ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t)
    (hνrow : νrow = F.coefficient (g.leadingNode c) - F.coefficient l)
    (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, ∀ {W : PacketRequest m n k b} {εm : VanishingModulus} {T : PacketTest F n b W}
      (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
      (hm : 0 < m) {u : ℝ}, T.geometry.commonStart < u → εm.value u ≤ 1 →
      R ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u →
      (∀ i : Fin m, flagFirstIndex νrow < i.val →
        G ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u -
          T.path.referenceLog i u) →
      let f : ℝ → ℝ := fun v =>
        (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j
            (T.input (v : ℂ))).1 t).re
      |f u| ≤ η ∧ |deriv f u| ≤ η ∧ |deriv (deriv f) u| ≤ η := by
  let θ : ℝ := g.clockRow c l / g.leadingCoeff c
  obtain ⟨R, hnode⟩ := poleSweep_node_correction_threshold g Φ κ hM νrow hpos hG htail
    l (g.leadingNode c) θ η hη
  refine ⟨R, ?_⟩
  intro W εm T hT hm u hu hε hlog hgap f
  let ψ : ℝ → ℝ := fun v =>
    T.path.referenceBackground v l - T.path.referenceBackground v (g.leadingNode c)
  let r : ℝ → ℝ := fun v =>
    Real.exp (-(∑ i : Fin m, νrow i * Real.exp (T.path.referenceLog i v)))
  let p : ℝ → ℝ := fun v => θ * (r v * Real.exp (ψ v))
  have hjet := hnode hT hm hu hε hlog hgap
  have hp : |p u| ≤ η ∧ |deriv p u| ≤ η ∧ |deriv (deriv p) u| ≤ η := by
    simpa [p, r, ψ, θ] using hjet
  have heq : f =ᶠ[𝓝 u] p := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    have hre := poleSweep_thetaNode_term_re g Φ κ ν hν hT hm hv c l j t hslot hnot
    have hassoc : (θ * r v) * Real.exp (ψ v) = p v := by
      simp [p]
      ring
    calc f v = (θ * r v) * Real.exp (ψ v) := by
          simpa [f, θ, r, ψ, hνrow] using hre
      _ = p v := hassoc
  have hderiv : deriv f u = deriv p u := heq.deriv_eq
  have hsecond : deriv (deriv f) u = deriv (deriv p) u := heq.deriv.deriv_eq
  refine ⟨?_, ?_, ?_⟩
  · have hfu : f u = p u := heq.self_of_nhds
    simpa [hfu] using hp.1
  · simpa [hderiv] using hp.2.1
  · simpa [hsecond] using hp.2.2

/-- A real ordinary correction and its first two derivatives are smaller than a prescribed tolerance
past the logarithm threshold of its shift. -/
private theorem poleSweep_thetaOrdinary_term_jet {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {M : ℝ} {pw : ℕ} (hM : 0 ≤ M) (ν : ℝ) (hν : 0 ≤ ν) (νrow : Space m)
    (hpos : 0 < exponentOfCoordinates m νrow) {G : ℝ} (hG : 0 ≤ G)
    (htail : Real.exp (-G) * (∑ i : Fin m, if flagFirstIndex νrow < i.val then |νrow i| else 0) ≤
      νrow ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ / 2)
    (c : Fin 2) (j : ℕ)
    (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count)
    (hslot : ((fastSlotEquiv g).symm t).1 = FastSlot.thetaOrdinary c)
    (hnot : ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t)
    (hνrow : νrow = F.coefficient (g.leadingNode c))
    (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, ∀ {W : PacketRequest m n k b} {εm : VanishingModulus} {T : PacketTest F n b W}
      (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
      (hm : 0 < m) {u : ℝ}, T.geometry.commonStart < u → εm.value u ≤ 1 →
      R ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u →
      (∀ i : Fin m, flagFirstIndex νrow < i.val →
        G ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u -
          T.path.referenceLog i u) →
      let f : ℝ → ℝ := fun v =>
        (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j
            (T.input (v : ℂ))).1 t).re
      |f u| ≤ η ∧ |deriv f u| ≤ η ∧ |deriv (deriv f) u| ≤ η := by
  let θ : ℝ := (g.leadingCoeff c)⁻¹
  obtain ⟨R, hord⟩ := poleSweep_ordinary_correction_threshold g Φ κ hM νrow hpos hG htail
    c (g.leadingNode c) θ η hη
  refine ⟨R, ?_⟩
  intro W εm T hT hm u hu hε hlog hgap f
  let r : ℝ → ℝ := fun v =>
    Real.exp (-(∑ i : Fin m, νrow i * Real.exp (T.path.referenceLog i v)))
  let β : ℝ → ℝ := fun v => Real.exp (-T.path.referenceBackground v (g.leadingNode c))
  let ρ : ℝ → ℝ := fun v => (((fastChartData A).clock c).value (T.ordinary.value (v : ℂ))).re
  let p : ℝ → ℝ := fun v => θ * r v * β v * ρ v
  have hjet := hord hT hm hu hε hlog hgap
  have hp : |p u| ≤ η ∧ |deriv p u| ≤ η ∧ |deriv (deriv p) u| ≤ η := by
    simpa [p, r, β, ρ, θ] using hjet
  have heq : f =ᶠ[𝓝 u] p := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    have hre := poleSweep_thetaOrdinary_term_re g Φ κ ν hν hT hm hv c j t hslot hnot
    simpa [f, p, θ, r, β, ρ, hνrow] using hre
  have hderiv : deriv f u = deriv p u := heq.deriv_eq
  have hsecond : deriv (deriv f) u = deriv (deriv p) u := heq.deriv.deriv_eq
  refine ⟨?_, ?_, ?_⟩
  · have hfu : f u = p u := heq.self_of_nhds
    simpa [hfu] using hp.1
  · simpa [hderiv] using hp.2.1
  · simpa [hsecond] using hp.2.2

/-- Some nonnegative gap makes the tail of a positive exponent at most half the leading weight. -/
private theorem poleSweep_tail_gap {m : ℕ} (νrow : Space m)
    (hpos : 0 < exponentOfCoordinates m νrow) :
    ∃ G : ℝ, 0 ≤ G ∧
      Real.exp (-G) * (∑ l : Fin m, if flagFirstIndex νrow < l.val then |νrow l| else 0) ≤
        νrow ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ / 2 := by
  let hf := flagFirstIndex_lt_of_pos hpos
  let νf : ℝ := νrow ⟨flagFirstIndex νrow, hf⟩
  have hνf : 0 < νf := flagFirstIndex_pos hpos
  let S : ℝ := ∑ l : Fin m, if flagFirstIndex νrow < l.val then |νrow l| else 0
  have hS : 0 ≤ S := by
    refine Finset.sum_nonneg ?_
    intro l _
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  let target : ℝ := νf / 2
  have htarget : 0 < target := by
    dsimp [target]
    exact div_pos hνf (by norm_num)
  by_cases hzero : S = 0
  · refine ⟨0, le_rfl, ?_⟩
    simp [S, hzero, target, Real.exp_zero]
    exact htarget.le
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    let ratio : ℝ := S / target
    have hratio : 0 < ratio := div_pos hSpos htarget
    refine ⟨max 0 (Real.log ratio), le_max_left _ _, ?_⟩
    have hsmall : Real.exp (-max 0 (Real.log ratio)) * S ≤ target := by
      have hexp : Real.exp (-max 0 (Real.log ratio)) ≤ Real.exp (-Real.log ratio) :=
        Real.exp_le_exp.mpr (neg_le_neg (le_max_right 0 (Real.log ratio)))
      have hright : Real.exp (-Real.log ratio) * S = target := by
        rw [Real.exp_neg, Real.exp_log hratio, inv_div, div_mul_cancel₀ _ hSpos.ne']
      exact (mul_le_mul_of_nonneg_right hexp hS).trans (le_of_eq hright)
    simpa [S, target, ratio] using hsmall

/-- The real node model `θ exp(-σ) exp(B_i - B_j)` is smooth. -/
private theorem poleSweep_node_model_contDiff (P : FreePath F) (νrow : Space m) (i j : Fin m)
    (θ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) fun v => θ *
      (Real.exp (-(∑ l : Fin m, νrow l * Real.exp (P.referenceLog l v))) *
        Real.exp (P.referenceBackground v i - P.referenceBackground v j)) := by
  have hshift : ContDiff ℝ (⊤ : ℕ∞) fun v =>
      Real.exp (-(∑ l : Fin m, νrow l * Real.exp (P.referenceLog l v))) := by
    refine ContDiff.exp ?_
    refine ContDiff.neg ?_
    refine ContDiff.sum ?_
    intro l _
    exact (contDiff_const (c := νrow l)).mul ((P.referenceLog_smooth l).exp)
  have hphase : ContDiff ℝ (⊤ : ℕ∞) fun v =>
      Real.exp (P.referenceBackground v i - P.referenceBackground v j) := by
    refine ContDiff.exp ?_
    exact ((contDiff_pi.mp P.referenceBackground_smooth) i).sub
      ((contDiff_pi.mp P.referenceBackground_smooth) j)
  exact (contDiff_const (c := θ)).mul (hshift.mul hphase)

/-- Each real correction slot is differentiable on the real column, and its derivative is
differentiable under the ordinary jet bounds. -/
private theorem poleSweep_slot_twice {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (ν : ℝ) (hν : 0 ≤ ν) {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (hε : εm.value u ≤ 1)
    (c : Fin 2) (j : ℕ) (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count) :
    let f : ℝ → ℝ := fun v =>
      (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j
          (T.input (v : ℂ))).1 t).re
    DifferentiableAt ℝ f u ∧ DifferentiableAt ℝ (deriv f) u := by
  classical
  intro f
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  have hzero (hθ : fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 = 0) :
      f = fun _ : ℝ => 0 := by
    funext v
    simp [f, hθ]
  have hzeroDeriv (hf : f = fun _ : ℝ => 0) :
      DifferentiableAt ℝ f u ∧ DifferentiableAt ℝ (deriv f) u := by
    refine ⟨?_, ?_⟩
    · rw [hf]
      exact differentiableAt_const 0
    · have hderiv : deriv f = fun _ : ℝ => 0 := by
        rw [hf]
        funext v
        simp
      rw [hderiv]
      exact differentiableAt_const 0
  by_cases hE : P.Early j t
  · apply hzeroDeriv
    funext v
    have hy : (P.pointAt j (T.input (v : ℂ))).1 t = 0 := by
      simp [FlagPresentation.pointAt, hE]
    simp only [f]
    rw [hy]
    simp [mul_zero, Complex.zero_re]
  · cases hslot : ((fastSlotEquiv g).symm t).1 with
    | thetaNode c' l =>
      by_cases hcc : c' = c
      · rw [hcc] at hslot
        let νrow : Space m := F.coefficient (g.leadingNode c) - F.coefficient l
        let θ : ℝ := g.clockRow c l / g.leadingCoeff c
        let p : ℝ → ℝ := fun v => θ *
          (Real.exp (-(∑ i : Fin m, νrow i * Real.exp (T.path.referenceLog i v))) *
            Real.exp (T.path.referenceBackground v l -
              T.path.referenceBackground v (g.leadingNode c)))
        have hpC := poleSweep_node_model_contDiff T.path νrow l (g.leadingNode c) θ
        have hp : DifferentiableAt ℝ p u :=
          (hpC.differentiable (by simp)).differentiableAt
        have hp2 : DifferentiableAt ℝ (deriv p) u := by
          have h2 : ContDiff ℝ 2 p :=
            hpC.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
          exact h2.differentiable_deriv_two.differentiableAt
        have heq : f =ᶠ[𝓝 u] p := by
          filter_upwards [Ioi_mem_nhds hu] with v hv
          have hre := poleSweep_thetaNode_term_re g Φ κ ν hν hT hm hv c l j t hslot
            (by simpa [P] using hE)
          have hassoc : (θ * Real.exp (-(∑ i : Fin m, νrow i *
                Real.exp (T.path.referenceLog i v)))) *
              Real.exp (T.path.referenceBackground v l -
                T.path.referenceBackground v (g.leadingNode c)) = p v := by
            simp [p]
            ring
          calc f v = (θ * Real.exp (-(∑ i : Fin m, νrow i *
                  Real.exp (T.path.referenceLog i v)))) *
                Real.exp (T.path.referenceBackground v l -
                  T.path.referenceBackground v (g.leadingNode c)) := by
                simpa [f, θ, νrow] using hre
            _ = p v := hassoc
        refine ⟨(heq.differentiableAt_iff).mpr hp, ?_⟩
        exact (heq.deriv.differentiableAt_iff).mpr hp2
      · exact hzeroDeriv (hzero (by simp [hslot, hcc, fastThetaCoeff]))
    | thetaOrdinary c' =>
      by_cases hcc : c' = c
      · rw [hcc] at hslot
        let νrow : Space m := F.coefficient (g.leadingNode c)
        let θ : ℝ := (g.leadingCoeff c)⁻¹
        let r : ℝ → ℝ := fun v =>
          Real.exp (-(∑ i : Fin m, νrow i * Real.exp (T.path.referenceLog i v)))
        let β : ℝ → ℝ := fun v => Real.exp (-T.path.referenceBackground v (g.leadingNode c))
        let ρ : ℝ → ℝ := fun v =>
          (((fastChartData A).clock c).value (T.ordinary.value (v : ℂ))).re
        let q : ℝ → ℝ := fun v => θ * r v * β v
        let p : ℝ → ℝ := fun v => q v * ρ v
        have hqC : ContDiff ℝ (⊤ : ℕ∞) q := by
          have hr : ContDiff ℝ (⊤ : ℕ∞) r := by
            refine ContDiff.exp ?_
            refine ContDiff.neg ?_
            refine ContDiff.sum ?_
            intro i _
            exact (contDiff_const (c := νrow i)).mul ((T.path.referenceLog_smooth i).exp)
          have hβ : ContDiff ℝ (⊤ : ℕ∞) β := by
            refine ContDiff.exp ?_
            exact ((contDiff_pi.mp T.path.referenceBackground_smooth) (g.leadingNode c)).neg
          exact ((contDiff_const (c := θ)).mul hr).mul hβ
        have hq : Differentiable ℝ q := hqC.differentiable (by simp)
        have hq2 : Differentiable ℝ (deriv q) := by
          have h2 : ContDiff ℝ 2 q :=
            hqC.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
          exact h2.differentiable_deriv_two
        obtain ⟨Cclk, hC0, hC⟩ := poleSweep_clock_norm_bound g Φ κ c
        have hρ2 := (poleSweep_clock_jet_le g Φ κ hT hm hu hε c hC0 hC).1
        have hρAt := poleSweep_clock_hasDeriv g Φ κ hT hm hu c
        have heq : f =ᶠ[𝓝 u] p := by
          filter_upwards [Ioi_mem_nhds hu] with v hv
          have hre := poleSweep_thetaOrdinary_term_re g Φ κ ν hν hT hm hv c j t hslot
            (by simpa [P] using hE)
          simpa [f, p, q, r, β, ρ, θ, νrow] using hre
        have hp : DifferentiableAt ℝ p u :=
          (hq.differentiableAt.mul hρAt.differentiableAt)
        have hnear : deriv p =ᶠ[𝓝 u] fun v => deriv q v * ρ v + q v * deriv ρ v := by
          filter_upwards [Ioi_mem_nhds hu] with v hv
          have hρv := poleSweep_clock_hasDeriv g Φ κ hT hm hv c
          have hmul := hq.differentiableAt.hasDerivAt.mul hρv
          have hfun : q * ρ = p := by funext w; rfl
          rw [hfun] at hmul
          exact hmul.deriv
        have hform : DifferentiableAt ℝ (fun v => deriv q v * ρ v + q v * deriv ρ v) u :=
          ((hq2.differentiableAt.mul hρAt.differentiableAt).add
            (hq.differentiableAt.mul hρ2))
        refine ⟨(heq.differentiableAt_iff).mpr hp, ?_⟩
        exact (heq.deriv.differentiableAt_iff).mpr
          ((hnear.differentiableAt_iff).mpr hform)
      · exact hzeroDeriv (hzero (by simp [hslot, hcc, fastThetaCoeff]))
    | charge => exact hzeroDeriv (hzero (by simp [hslot, fastThetaCoeff]))
    | shift => exact hzeroDeriv (hzero (by simp [hslot, fastThetaCoeff]))
    | shiftNode l => exact hzeroDeriv (hzero (by simp [hslot, fastThetaCoeff]))
    | shiftOrdinary => exact hzeroDeriv (hzero (by simp [hslot, fastThetaCoeff]))
    | inverse => exact hzeroDeriv (hzero (by simp [hslot, fastThetaCoeff]))
    | leadInverse c' => exact hzeroDeriv (hzero (by simp [hslot, fastThetaCoeff]))

/-- A real correction slot is differentiable at every point of the real column after the common start. -/
private theorem poleSweep_slot_diff {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (ν : ℝ) (hν : 0 ≤ ν) {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (c : Fin 2) (j : ℕ)
    (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count) :
    let f : ℝ → ℝ := fun v =>
      (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j
          (T.input (v : ℂ))).1 t).re
    DifferentiableAt ℝ f u := by
  classical
  intro f
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  have hzero (hθ : fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 = 0) : f = fun _ : ℝ => 0 := by
    funext v
    simp [f, hθ]
  by_cases hE : P.Early j t
  · have hf : f = fun _ : ℝ => 0 := by
      funext v
      have hy : (P.pointAt j (T.input (v : ℂ))).1 t = 0 := by
        simp [FlagPresentation.pointAt, hE]
      simp only [f]
      rw [hy]
      simp [mul_zero, Complex.zero_re]
    rw [hf]
    exact differentiableAt_const 0
  · cases hslot : ((fastSlotEquiv g).symm t).1 with
    | thetaNode c' l =>
      by_cases hcc : c' = c
      · rw [hcc] at hslot
        let νrow : Space m := F.coefficient (g.leadingNode c) - F.coefficient l
        let θ : ℝ := g.clockRow c l / g.leadingCoeff c
        let p : ℝ → ℝ := fun v => θ *
          (Real.exp (-(∑ i : Fin m, νrow i * Real.exp (T.path.referenceLog i v))) *
            Real.exp (T.path.referenceBackground v l -
              T.path.referenceBackground v (g.leadingNode c)))
        have hp := (poleSweep_node_model_contDiff T.path νrow l (g.leadingNode c) θ).differentiable
          (by simp)
        have heq : f =ᶠ[𝓝 u] p := by
          filter_upwards [Ioi_mem_nhds hu] with v hv
          have hre := poleSweep_thetaNode_term_re g Φ κ ν hν hT hm hv c l j t hslot
            (by simpa [P] using hE)
          have hassoc : (θ * Real.exp (-(∑ i : Fin m, νrow i *
                Real.exp (T.path.referenceLog i v)))) *
              Real.exp (T.path.referenceBackground v l -
                T.path.referenceBackground v (g.leadingNode c)) = p v := by
            simp [p]
            ring
          calc f v = (θ * Real.exp (-(∑ i : Fin m, νrow i *
                  Real.exp (T.path.referenceLog i v)))) *
                Real.exp (T.path.referenceBackground v l -
                  T.path.referenceBackground v (g.leadingNode c)) := by
                simpa [f, θ, νrow] using hre
            _ = p v := hassoc
        exact (heq.differentiableAt_iff).mpr hp.differentiableAt
      · rw [hzero (by simp [hslot, hcc, fastThetaCoeff])]
        exact differentiableAt_const 0
    | thetaOrdinary c' =>
      by_cases hcc : c' = c
      · rw [hcc] at hslot
        let νrow : Space m := F.coefficient (g.leadingNode c)
        let θ : ℝ := (g.leadingCoeff c)⁻¹
        let r : ℝ → ℝ := fun v =>
          Real.exp (-(∑ i : Fin m, νrow i * Real.exp (T.path.referenceLog i v)))
        let β : ℝ → ℝ := fun v => Real.exp (-T.path.referenceBackground v (g.leadingNode c))
        let ρ : ℝ → ℝ := fun v =>
          (((fastChartData A).clock c).value (T.ordinary.value (v : ℂ))).re
        let q : ℝ → ℝ := fun v => θ * r v * β v
        let p : ℝ → ℝ := fun v => q v * ρ v
        have hq : Differentiable ℝ q := by
          have hr : ContDiff ℝ (⊤ : ℕ∞) r := by
            refine ContDiff.exp ?_
            refine ContDiff.neg ?_
            refine ContDiff.sum ?_
            intro i _
            exact (contDiff_const (c := νrow i)).mul ((T.path.referenceLog_smooth i).exp)
          have hβ : ContDiff ℝ (⊤ : ℕ∞) β := by
            refine ContDiff.exp ?_
            exact ((contDiff_pi.mp T.path.referenceBackground_smooth) (g.leadingNode c)).neg
          exact (((contDiff_const (c := θ)).mul hr).mul hβ).differentiable (by simp)
        have hρ := poleSweep_clock_hasDeriv g Φ κ hT hm hu c
        have heq : f =ᶠ[𝓝 u] p := by
          filter_upwards [Ioi_mem_nhds hu] with v hv
          have hre := poleSweep_thetaOrdinary_term_re g Φ κ ν hν hT hm hv c j t hslot
            (by simpa [P] using hE)
          simpa [f, p, q, r, β, ρ, θ, νrow] using hre
        exact (heq.differentiableAt_iff).mpr (hq.differentiableAt.mul hρ.differentiableAt)
      · rw [hzero (by simp [hslot, hcc, fastThetaCoeff])]
        exact differentiableAt_const 0
    | charge =>
      rw [hzero (by simp [hslot, fastThetaCoeff])]
      exact differentiableAt_const 0
    | shift =>
      rw [hzero (by simp [hslot, fastThetaCoeff])]
      exact differentiableAt_const 0
    | shiftNode l =>
      rw [hzero (by simp [hslot, fastThetaCoeff])]
      exact differentiableAt_const 0
    | shiftOrdinary =>
      rw [hzero (by simp [hslot, fastThetaCoeff])]
      exact differentiableAt_const 0
    | inverse =>
      rw [hzero (by simp [hslot, fastThetaCoeff])]
      exact differentiableAt_const 0
    | leadInverse c' =>
      rw [hzero (by simp [hslot, fastThetaCoeff])]
      exact differentiableAt_const 0

/-- One real correction slot is smaller than a prescribed tolerance past a gap and a logarithm
that depend only on that slot. -/
private theorem poleSweep_slot_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {M : ℝ} {pw : ℕ} (hM : 0 ≤ M) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) (j : ℕ)
    (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count) (η : ℝ)
    (hη : 0 < η) :
    ∃ G R : ℝ, 0 ≤ G ∧ 0 ≤ R ∧
      ∀ {W : PacketRequest m n k b} {εm : VanishingModulus} {T : PacketTest F n b W}
        (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
        (hm : 0 < m) {u : ℝ}, T.geometry.commonStart < u → εm.value u ≤ 1 →
        R ≤ T.path.referenceLog ⟨flagFirstIndex
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t),
          flagFirstIndex_lt_of_pos
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent_positive t)⟩ u →
        (∀ i : Fin m, flagFirstIndex
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t) < i.val →
          G ≤ T.path.referenceLog ⟨flagFirstIndex
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t),
            flagFirstIndex_lt_of_pos
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent_positive t)⟩ u -
            T.path.referenceLog i u) →
        let f : ℝ → ℝ := fun v =>
          (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j
              (T.input (v : ℂ))).1 t).re
        |f u| ≤ η ∧ |deriv f u| ≤ η ∧ |deriv (deriv f) u| ≤ η := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  have hdead (hzero : ∀ {W : PacketRequest m n k b} {T : PacketTest F n b W} (v : ℝ),
      (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        (P.pointAt j (T.input (v : ℂ))).1 t).re = 0) :
      ∃ G R : ℝ, 0 ≤ G ∧ 0 ≤ R ∧
        ∀ {W : PacketRequest m n k b} {εm : VanishingModulus} {T : PacketTest F n b W}
          (_hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos)
            κ.box M pw εm T) (_hm : 0 < m) {u : ℝ},
          T.geometry.commonStart < u → εm.value u ≤ 1 →
          R ≤ T.path.referenceLog ⟨flagFirstIndex (P.exponent t),
            flagFirstIndex_lt_of_pos (P.exponent_positive t)⟩ u →
          (∀ i : Fin m, flagFirstIndex (P.exponent t) < i.val →
            G ≤ T.path.referenceLog ⟨flagFirstIndex (P.exponent t),
              flagFirstIndex_lt_of_pos (P.exponent_positive t)⟩ u - T.path.referenceLog i u) →
          let f : ℝ → ℝ := fun v =>
            (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
              (P.pointAt j (T.input (v : ℂ))).1 t).re
          |f u| ≤ η ∧ |deriv f u| ≤ η ∧ |deriv (deriv f) u| ≤ η := by
    refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    intro W εm T _hT _hm u _hu _hε _hlog _hgap f
    have hf : f = fun _ : ℝ => 0 := by
      funext v
      simpa [f, P] using hzero (T := T) v
    have hdp : deriv f u = 0 := by
      rw [hf]
      simp
    have hd2 : deriv (deriv f) u = 0 := by
      have hfun : deriv f = fun _ : ℝ => 0 := by
        rw [hf]
        funext v
        simp
      rw [hfun]
      simp
    simp [hf, hdp, hd2, abs_zero, hη.le]
  by_cases hE : P.Early j t
  · exact hdead (fun {W} {T} v => by
      have hy : (P.pointAt j (T.input (v : ℂ))).1 t = 0 := by
        simp [FlagPresentation.pointAt, hE]
      rw [hy]
      simp [mul_zero, Complex.zero_re])
  · cases hslot : ((fastSlotEquiv g).symm t).1 with
    | thetaNode c' l =>
      by_cases hcc : c' = c
      · have hslot0 : ((fastSlotEquiv g).symm t).1 = FastSlot.thetaNode c' l := hslot
        rw [hcc] at hslot
        let νrow : Space m := F.coefficient (g.leadingNode c) - F.coefficient l
        have hexp : P.exponent t = νrow := by
          change fastSlotExponent g (fastOmega S) ν ((fastSlotEquiv g).symm t).1 = _
          rw [hslot]
          rfl
        have hpos : 0 < exponentOfCoordinates m νrow := by
          simpa [hexp] using P.exponent_positive t
        obtain ⟨G, hG0, htail⟩ := poleSweep_tail_gap νrow hpos
        obtain ⟨R, hjet⟩ := poleSweep_thetaNode_term_jet g Φ κ hM ν hν νrow hpos hG0 htail
          c l j t hslot (by simpa [P] using hE) rfl η hη
        refine ⟨G, max R 0, hG0, le_max_right _ _, ?_⟩
        intro W εm T hT hm u hu hε hlog hgap f
        have hidx : (⟨flagFirstIndex (P.exponent t),
            flagFirstIndex_lt_of_pos (P.exponent_positive t)⟩ : Fin m) =
            ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ := by
          simp [hexp]
        have hlog0 : max R 0 ≤ T.path.referenceLog ⟨flagFirstIndex νrow,
            flagFirstIndex_lt_of_pos hpos⟩ u := by
          rw [← hidx]
          exact hlog
        have hlogR : R ≤ T.path.referenceLog ⟨flagFirstIndex νrow,
            flagFirstIndex_lt_of_pos hpos⟩ u :=
          (le_max_left R 0).trans hlog0
        have hgapR : ∀ i : Fin m, flagFirstIndex νrow < i.val →
            G ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u -
              T.path.referenceLog i u := by
          intro i hi
          rw [← hexp] at hi
          have hgi := hgap i hi
          rw [hidx] at hgi
          exact hgi
        have hbounds := hjet hT hm hu hε hlogR hgapR
        dsimp only [f]
        rw [← hslot0]
        exact hbounds
      · simp only [← hslot]
        exact hdead (fun {W} {T} v => by
          simp [hslot, hcc, fastThetaCoeff, mul_zero, Complex.zero_re])
    | thetaOrdinary c' =>
      by_cases hcc : c' = c
      · have hslot0 : ((fastSlotEquiv g).symm t).1 = FastSlot.thetaOrdinary c' := hslot
        rw [hcc] at hslot
        let νrow : Space m := F.coefficient (g.leadingNode c)
        have hexp : P.exponent t = νrow := by
          change fastSlotExponent g (fastOmega S) ν ((fastSlotEquiv g).symm t).1 = _
          rw [hslot]
          rfl
        have hpos : 0 < exponentOfCoordinates m νrow := by
          simpa [hexp] using P.exponent_positive t
        obtain ⟨G, hG0, htail⟩ := poleSweep_tail_gap νrow hpos
        obtain ⟨R, hjet⟩ := poleSweep_thetaOrdinary_term_jet g Φ κ hM ν hν νrow hpos hG0 htail
          c j t hslot (by simpa [P] using hE) rfl η hη
        refine ⟨G, max R 0, hG0, le_max_right _ _, ?_⟩
        intro W εm T hT hm u hu hε hlog hgap f
        have hidx : (⟨flagFirstIndex (P.exponent t),
            flagFirstIndex_lt_of_pos (P.exponent_positive t)⟩ : Fin m) =
            ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ := by
          simp [hexp]
        have hlog0 : max R 0 ≤ T.path.referenceLog ⟨flagFirstIndex νrow,
            flagFirstIndex_lt_of_pos hpos⟩ u := by
          rw [← hidx]
          exact hlog
        have hlogR : R ≤ T.path.referenceLog ⟨flagFirstIndex νrow,
            flagFirstIndex_lt_of_pos hpos⟩ u :=
          (le_max_left R 0).trans hlog0
        have hgapR : ∀ i : Fin m, flagFirstIndex νrow < i.val →
            G ≤ T.path.referenceLog ⟨flagFirstIndex νrow, flagFirstIndex_lt_of_pos hpos⟩ u -
              T.path.referenceLog i u := by
          intro i hi
          rw [← hexp] at hi
          have hgi := hgap i hi
          rw [hidx] at hgi
          exact hgi
        have hbounds := hjet hT hm hu hε hlogR hgapR
        dsimp only [f]
        rw [← hslot0]
        exact hbounds
      · simp only [← hslot]
        exact hdead (fun {W} {T} v => by
          simp [hslot, hcc, fastThetaCoeff, mul_zero, Complex.zero_re])
    | charge =>
      simp only [← hslot]
      exact hdead (fun {W} {T} v => by simp [hslot, fastThetaCoeff, mul_zero, Complex.zero_re])
    | shift =>
      simp only [← hslot]
      exact hdead (fun {W} {T} v => by simp [hslot, fastThetaCoeff, mul_zero, Complex.zero_re])
    | shiftNode l =>
      simp only [← hslot]
      exact hdead (fun {W} {T} v => by simp [hslot, fastThetaCoeff, mul_zero, Complex.zero_re])
    | shiftOrdinary =>
      simp only [← hslot]
      exact hdead (fun {W} {T} v => by simp [hslot, fastThetaCoeff, mul_zero, Complex.zero_re])
    | inverse =>
      simp only [← hslot]
      exact hdead (fun {W} {T} v => by simp [hslot, fastThetaCoeff, mul_zero, Complex.zero_re])
    | leadInverse c' =>
      simp only [← hslot]
      exact hdead (fun {W} {T} v => by simp [hslot, fastThetaCoeff, mul_zero, Complex.zero_re])

/-- The real correction sum and its first two derivatives are smaller than a prescribed tolerance
past one gap and one logarithm that dominate every slot. -/
private theorem poleSweep_correction_sum_jet {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {M : ℝ} {pw : ℕ} (hM : 0 ≤ M) (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) (j : ℕ) (η : ℝ)
    (hη : 0 < η) :
    ∃ G R : ℝ, 0 ≤ G ∧ 0 ≤ R ∧
      ∀ {W : PacketRequest m n k b} {εm : VanishingModulus} {T : PacketTest F n b W}
        (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
        (hm : 0 < m) {u : ℝ}, T.geometry.commonStart < u → εm.value u ≤ 1 →
        (∀ t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count,
          R ≤ T.path.referenceLog ⟨flagFirstIndex
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t),
            flagFirstIndex_lt_of_pos
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent_positive t)⟩ u) →
        (∀ t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count,
          ∀ i : Fin m, flagFirstIndex
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t) < i.val →
            G ≤ T.path.referenceLog ⟨flagFirstIndex
                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent t),
              flagFirstIndex_lt_of_pos
                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent_positive t)⟩ u -
              T.path.referenceLog i u) →
        let S : ℝ → ℝ := fun v =>
          (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j
              (T.input (v : ℂ))).1 t).re
        |S u| ≤ η ∧ |deriv S u| ≤ η ∧ |deriv (deriv S) u| ≤ η := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  by_cases hcount : P.count = 0
  · refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    intro W εm T _hT _hm u _hu _hε _hlog _hgap Sfun
    have hS0 : Sfun = fun _ : ℝ => 0 := by
      funext v
      have hsum : (∑ t : Fin P.count, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j
            (T.input (v : ℂ))).1 t) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro t _
        exact False.elim (Fin.elim0 (Fin.cast hcount t))
      simp only [Sfun]
      exact congrArg Complex.re hsum
    have hdp : deriv Sfun u = 0 := by rw [hS0]; simp
    have hd2 : deriv (deriv Sfun) u = 0 := by
      have hfun : deriv Sfun = fun _ : ℝ => 0 := by rw [hS0]; funext v; simp
      rw [hfun]; simp
    simp [hS0, hdp, hd2, abs_zero, hη.le]
  · have hN : 0 < P.count := Nat.pos_of_ne_zero hcount
    let δ : ℝ := η / P.count
    have hδ : 0 < δ := div_pos hη (Nat.cast_pos.mpr hN)
    have hpack (t : Fin P.count) : ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        ∀ {W : PacketRequest m n k b} {εm : VanishingModulus} {T : PacketTest F n b W}
          (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos)
            κ.box M pw εm T) (hm : 0 < m) {u : ℝ},
          T.geometry.commonStart < u → εm.value u ≤ 1 →
          p.2 ≤ T.path.referenceLog ⟨flagFirstIndex (P.exponent t),
            flagFirstIndex_lt_of_pos (P.exponent_positive t)⟩ u →
          (∀ i : Fin m, flagFirstIndex (P.exponent t) < i.val →
            p.1 ≤ T.path.referenceLog ⟨flagFirstIndex (P.exponent t),
              flagFirstIndex_lt_of_pos (P.exponent_positive t)⟩ u - T.path.referenceLog i u) →
          let f : ℝ → ℝ := fun v =>
            (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
              (P.pointAt j (T.input (v : ℂ))).1 t).re
          |f u| ≤ δ ∧ |deriv f u| ≤ δ ∧ |deriv (deriv f) u| ≤ δ := by
      obtain ⟨G, R, hG, hR, h⟩ := poleSweep_slot_bound g Φ κ hM ν hν c j t δ hδ
      refine ⟨(G, R), hG, hR, ?_⟩
      intro W εm T hT hm u hu hε hlog hgap
      simpa using h hT hm hu hε hlog hgap
    let bound : Fin P.count → ℝ × ℝ := fun t => Classical.choose (hpack t)
    have hspec (t : Fin P.count) := Classical.choose_spec (hpack t)
    let Gbig : ℝ := ∑ t : Fin P.count, (bound t).1
    let Rbig : ℝ := ∑ t : Fin P.count, (bound t).2
    have hG0 : 0 ≤ Gbig := Finset.sum_nonneg fun t _ => (hspec t).1
    have hR0 : 0 ≤ Rbig := Finset.sum_nonneg fun t _ => (hspec t).2.1
    refine ⟨Gbig, Rbig, hG0, hR0, ?_⟩
    intro W εm T hT hm u hu hε hlog hgap Sfun
    let f : Fin P.count → ℝ → ℝ := fun t v =>
      (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        (P.pointAt j (T.input (v : ℂ))).1 t).re
    have hjet (t : Fin P.count) : |f t u| ≤ δ ∧ |deriv (f t) u| ≤ δ ∧
        |deriv (deriv (f t)) u| ≤ δ := by
      have hGt : (bound t).1 ≤ Gbig :=
        Finset.single_le_sum (fun s _ => (hspec s).1) (Finset.mem_univ t)
      have hRt : (bound t).2 ≤ Rbig :=
        Finset.single_le_sum (fun s _ => (hspec s).2.1) (Finset.mem_univ t)
      have hlogt := (hRt.trans (hlog t))
      have hgapt : ∀ i : Fin m, flagFirstIndex (P.exponent t) < i.val →
          (bound t).1 ≤ T.path.referenceLog ⟨flagFirstIndex (P.exponent t),
            flagFirstIndex_lt_of_pos (P.exponent_positive t)⟩ u - T.path.referenceLog i u := by
        intro i hi
        exact (hGt.trans (hgap t i hi))
      have hbounds := (hspec t).2.2 hT hm hu hε hlogt hgapt
      simpa [f, P] using hbounds
    have hsumδ : ∑ _t : Fin P.count, δ = η := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ η (Nat.cast_ne_zero.mpr hcount)
    have hSfun : Sfun = fun v => ∑ t, f t v := by
      funext v
      simp only [Sfun, f, P]
      exact Complex.re_sum (Finset.univ : Finset (Fin P.count)) fun t =>
        fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j
            (T.input (v : ℂ))).1 t
    have hdiff (v : ℝ) (hv : T.geometry.commonStart < v) (t : Fin P.count) :
        DifferentiableAt ℝ (f t) v := by
      simpa [f, P] using poleSweep_slot_diff g Φ κ ν hν hT hm hv c j t
    have hderiv2 (t : Fin P.count) : DifferentiableAt ℝ (deriv (f t)) u := by
      simpa [f, P] using (poleSweep_slot_twice g Φ κ ν hν hT hm hu hε c j t).2
    have hnear : deriv Sfun =ᶠ[𝓝 u] fun v => ∑ t, deriv (f t) v := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      rw [hSfun]
      exact deriv_fun_sum fun t _ => hdiff v hv t
    have hfirst : deriv Sfun u = ∑ t, deriv (f t) u := by
      rw [hSfun]
      exact deriv_fun_sum fun t _ => hdiff u hu t
    have hsecond : deriv (deriv Sfun) u = ∑ t, deriv (deriv (f t)) u := by
      refine hnear.deriv_eq.trans ?_
      exact deriv_fun_sum fun t _ => hderiv2 t
    have habs (t : Fin P.count) : |f t u| ≤ δ := (hjet t).1
    have hsum0 : |∑ t, f t u| ≤ ∑ t, |f t u| := by
      simpa [Real.norm_eq_abs] using norm_sum_le Finset.univ fun t => f t u
    have hsum1 : |∑ t, deriv (f t) u| ≤ ∑ t, |deriv (f t) u| := by
      simpa [Real.norm_eq_abs] using norm_sum_le Finset.univ fun t => deriv (f t) u
    have hsum2 : |∑ t, deriv (deriv (f t)) u| ≤ ∑ t, |deriv (deriv (f t)) u| := by
      simpa [Real.norm_eq_abs] using norm_sum_le Finset.univ fun t => deriv (deriv (f t)) u
    refine ⟨?_, ?_, ?_⟩
    · rw [hSfun]
      exact (hsum0.trans (Finset.sum_le_sum fun t _ => habs t)).trans (by simp [hsumδ])
    · rw [hfirst]
      exact (hsum1.trans (Finset.sum_le_sum fun t _ => (hjet t).2.1)).trans (by simp [hsumδ])
    · rw [hsecond]
      exact (hsum2.trans (Finset.sum_le_sum fun t _ => (hjet t).2.2)).trans (by simp [hsumδ])

/-- The logarithm of a real jet within `1/8` of `1` has first derivative at most `1/7` and second
derivative at most `10/49`. -/
private theorem poleSweep_log_near_one {f : ℝ → ℝ} {u : ℝ}
    (hnear : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ f v)
    (h2 : DifferentiableAt ℝ (deriv f) u)
    (h0 : |f u - 1| ≤ 1 / 8) (h1 : |deriv f u| ≤ 1 / 8)
    (h2b : |deriv (deriv f) u| ≤ 1 / 8) :
    DifferentiableAt ℝ (fun v => Real.log (f v)) u ∧
      DifferentiableAt ℝ (deriv (fun v => Real.log (f v))) u ∧
      |deriv (fun v => Real.log (f v)) u| ≤ 1 / 7 ∧
      |deriv (deriv (fun v => Real.log (f v))) u| ≤ 10 / 49 := by
  have h7 : 7 / 8 ≤ f u := by
    linarith [(abs_le.mp h0).1]
  have h9 : f u ≤ 9 / 8 := by
    linarith [(abs_le.mp h0).2]
  have hfpos : 0 < f u := by
    linarith
  have hcont : ContinuousAt f u := hnear.self_of_nhds.continuousAt
  have hpos : ∀ᶠ v in 𝓝 u, 0 < f v := by
    have hclose := (Metric.tendsto_nhds.mp hcont) (f u / 2) (by linarith : 0 < f u / 2)
    filter_upwards [hclose] with v hv
    rw [Real.dist_eq] at hv
    have hlow : f u / 2 < f v := by
      linarith [abs_lt.mp hv]
    linarith
  have hAt : HasDerivAt f (deriv f u) u := hnear.self_of_nhds.hasDerivAt
  have hlogAt := hAt.log hfpos.ne'
  have hderiv : deriv (fun v => Real.log (f v)) u = deriv f u / f u := hlogAt.deriv
  have hform : deriv (fun v => Real.log (f v)) =ᶠ[𝓝 u] fun v => deriv f v / f v := by
    filter_upwards [hnear, hpos] with v hv hfv
    exact (hv.hasDerivAt.log hfv.ne').deriv
  have hquot : HasDerivAt (fun v => deriv f v / f v)
      ((deriv (deriv f) u * f u - deriv f u * deriv f u) / f u ^ 2) u :=
    h2.hasDerivAt.div hAt hfpos.ne'
  have hsecondEq : deriv (deriv (fun v => Real.log (f v))) u =
      (deriv (deriv f) u * f u - deriv f u * deriv f u) / f u ^ 2 :=
    hform.deriv_eq.trans hquot.deriv
  refine ⟨hlogAt.differentiableAt, (hform.differentiableAt_iff).mpr hquot.differentiableAt, ?_, ?_⟩
  · rw [hderiv, abs_div, abs_of_pos hfpos]
    have hfrac : |deriv f u| / f u ≤ (1 / 8) / (7 / 8) := by
      rw [div_le_div_iff₀ hfpos (by norm_num : (0 : ℝ) < 7 / 8)]
      have hleft : |deriv f u| * (7 / 8) ≤ (1 / 8) * (7 / 8) :=
        mul_le_mul_of_nonneg_right h1 (by norm_num)
      have hright : (1 / 8) * (7 / 8) ≤ (1 / 8) * f u :=
        mul_le_mul_of_nonneg_left h7 (by norm_num)
      linarith
    have hval : (1 / 8) / (7 / 8) = (1 : ℝ) / 7 := by
      norm_num
    linarith
  · rw [hsecondEq, abs_div, abs_of_pos (pow_pos hfpos 2)]
    have hnum : |deriv (deriv f) u * f u - deriv f u * deriv f u| ≤ 10 / 64 := by
      have hsub : |deriv (deriv f) u * f u - deriv f u * deriv f u| ≤
          |deriv (deriv f) u| * |f u| + |deriv f u| ^ 2 := by
        calc |deriv (deriv f) u * f u - deriv f u * deriv f u|
            ≤ |deriv (deriv f) u * f u| + |deriv f u * deriv f u| := abs_sub _ _
          _ = |deriv (deriv f) u| * |f u| + |deriv f u| ^ 2 := by
              rw [abs_mul, abs_mul, ← pow_two]
      have hprod : |deriv (deriv f) u| * |f u| ≤ (1 / 8) * (9 / 8) := by
        exact mul_le_mul h2b (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
      have hsq : |deriv f u| ^ 2 ≤ (1 / 8) ^ 2 := by
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hsum : (1 / 8) * (9 / 8) + (1 / 8) ^ 2 = 10 / 64 := by
        norm_num
      linarith
    have hden : (7 / 8) ^ 2 ≤ f u ^ 2 := by
      exact pow_le_pow_left₀ (by norm_num) h7 2
    have hfrac : |deriv (deriv f) u * f u - deriv f u * deriv f u| / f u ^ 2 ≤
        (10 / 64) / (7 / 8) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hfpos 2) (by norm_num : (0 : ℝ) < (7 / 8) ^ 2)]
      have hleft : |deriv (deriv f) u * f u - deriv f u * deriv f u| * (7 / 8) ^ 2 ≤
          (10 / 64) * (7 / 8) ^ 2 :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      have hright : (10 / 64) * (7 / 8) ^ 2 ≤
          (10 / 64) * f u ^ 2 :=
        mul_le_mul_of_nonneg_left hden (by norm_num)
      linarith
    have hval : (10 / 64) / (7 / 8) ^ 2 = (10 : ℝ) / 49 := by
      norm_num
    linarith

/-- The logarithm of a quotient of two real jets within `1/8` of `1` has first and second
derivatives at most `1`. -/
private theorem poleSweep_log_quotient_jet {N D : ℝ → ℝ} {u : ℝ}
    (hNnear : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ N v)
    (hN2 : DifferentiableAt ℝ (deriv N) u)
    (hDnear : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ D v)
    (hD2 : DifferentiableAt ℝ (deriv D) u)
    (hN0 : |N u - 1| ≤ 1 / 8) (hN1 : |deriv N u| ≤ 1 / 8) (hN2b : |deriv (deriv N) u| ≤ 1 / 8)
    (hD0 : |D u - 1| ≤ 1 / 8) (hD1 : |deriv D u| ≤ 1 / 8) (hD2b : |deriv (deriv D) u| ≤ 1 / 8) :
    let Q : ℝ → ℝ := fun v => Real.log (N v) - Real.log (D v)
    DifferentiableAt ℝ Q u ∧ DifferentiableAt ℝ (deriv Q) u ∧
      |deriv Q u| ≤ 1 ∧ |deriv (deriv Q) u| ≤ 1 := by
  intro Q
  have hN := poleSweep_log_near_one hNnear hN2 hN0 hN1 hN2b
  have hD := poleSweep_log_near_one hDnear hD2 hD0 hD1 hD2b
  have hpair : (fun v => Real.log (N v)) - (fun v => Real.log (D v)) = Q := by
    funext v
    rfl
  have hfirst : deriv Q u = deriv (fun v => Real.log (N v)) u -
      deriv (fun v => Real.log (D v)) u := by
    have hsub := hN.1.hasDerivAt.sub hD.1.hasDerivAt
    rw [hpair] at hsub
    exact hsub.deriv
  have hnear : deriv Q =ᶠ[𝓝 u] fun v =>
      deriv (fun w => Real.log (N w)) v - deriv (fun w => Real.log (D w)) v := by
    filter_upwards [hNnear, hDnear, hNnear.self_of_nhds.continuousAt.tendsto.eventually
        (Ioi_mem_nhds (by
          have := (abs_le.mp hN0).1
          linarith : (0 : ℝ) < N u)),
        hDnear.self_of_nhds.continuousAt.tendsto.eventually
        (Ioi_mem_nhds (by
          have := (abs_le.mp hD0).1
          linarith : (0 : ℝ) < D u))] with v hNv hDv hNp hDp
    have hNL := (hNv.hasDerivAt.log hNp.ne').deriv
    have hDL := (hDv.hasDerivAt.log hDp.ne').deriv
    have hsub := (hNv.hasDerivAt.log hNp.ne').sub (hDv.hasDerivAt.log hDp.ne')
    rw [hpair] at hsub
    exact hsub.deriv.trans (by rw [← hNL, ← hDL])
  have hsecond : deriv (deriv Q) u =
      deriv (deriv (fun v => Real.log (N v))) u -
        deriv (deriv (fun v => Real.log (D v))) u := by
    have hstep := hnear.deriv_eq
    have hfun : (fun v => deriv (fun w => Real.log (N w)) v) -
        (fun v => deriv (fun w => Real.log (D w)) v) =
        fun v => deriv (fun w => Real.log (N w)) v - deriv (fun w => Real.log (D w)) v := by
      funext v
      rfl
    have hsub := hN.2.1.hasDerivAt.sub hD.2.1.hasDerivAt
    rw [hfun] at hsub
    exact hstep.trans hsub.deriv
  refine ⟨hN.1.sub hD.1, ?_, ?_, ?_⟩
  · have hdiff : DifferentiableAt ℝ (fun v =>
        deriv (fun w => Real.log (N w)) v - deriv (fun w => Real.log (D w)) v) u :=
      hN.2.1.sub hD.2.1
    exact (hnear.differentiableAt_iff).mpr hdiff
  · rw [hfirst]
    have habs : |deriv (fun v => Real.log (N v)) u - deriv (fun v => Real.log (D v)) u| ≤
        |deriv (fun v => Real.log (N v)) u| + |deriv (fun v => Real.log (D v)) u| :=
      abs_sub _ _
    have hsum : |deriv (fun v => Real.log (N v)) u| + |deriv (fun v => Real.log (D v)) u| ≤
        1 / 7 + 1 / 7 := add_le_add hN.2.2.1 hD.2.2.1
    have hval : (1 : ℝ) / 7 + 1 / 7 ≤ 1 := by norm_num
    linarith
  · rw [hsecond]
    have habs : |deriv (deriv (fun v => Real.log (N v))) u -
        deriv (deriv (fun v => Real.log (D v))) u| ≤
        |deriv (deriv (fun v => Real.log (N v))) u| +
          |deriv (deriv (fun v => Real.log (D v))) u| :=
      abs_sub _ _
    have hsum : |deriv (deriv (fun v => Real.log (N v))) u| +
        |deriv (deriv (fun v => Real.log (D v))) u| ≤ 10 / 49 + 10 / 49 :=
      add_le_add hN.2.2.2 hD.2.2.2
    have hval : (10 : ℝ) / 49 + 10 / 49 ≤ 1 := by norm_num
    linarith

/-- A large positive rate absorbs a bounded phase jet: if `Λ ≥ 2(3M+1)` and
`Λ² ≥ 8(3 G₂+1)`, while `|Λ'| ≤ Λ²/8`, `|γ'| ≤ 3M+1` and `|γ''| ≤ 3 G₂+1`, then
`f' = Λ+γ'` is at least `Λ/2` and `|f''| ≤ (f')²`. -/
private theorem poleSweep_curvature_arith {M G2 Λ dΛ γ' γ'' : ℝ} (hM : 0 ≤ M) (hG : 0 ≤ G2)
    (hΛ : 2 * (3 * M + 1) ≤ Λ) (hΛsq : 8 * (3 * G2 + 1) ≤ Λ ^ 2)
    (hdΛ : |dΛ| ≤ (1 / 8) * Λ ^ 2) (hγ' : |γ'| ≤ 3 * M + 1) (hγ'' : |γ''| ≤ 3 * G2 + 1) :
    Λ / 2 ≤ Λ + γ' ∧ |dΛ + γ''| ≤ (Λ + γ') ^ 2 := by
  have hphase : -(3 * M + 1) ≤ γ' := (abs_le.mp hγ').1
  have hlow : Λ / 2 ≤ Λ + γ' := by
    have hhalf : Λ / 2 ≤ Λ - (3 * M + 1) := by
      linarith
    linarith
  have hsq : (Λ / 2) ^ 2 ≤ (Λ + γ') ^ 2 := by
    have hnonneg : 0 ≤ Λ / 2 := by
      have hpos : 0 ≤ 3 * M + 1 := by
        linarith
      linarith
    exact pow_le_pow_left₀ hnonneg hlow 2
  have hsecond : |dΛ + γ''| ≤ (Λ / 2) ^ 2 := by
    have habs : |dΛ + γ''| ≤ |dΛ| + |γ''| := abs_add_le _ _
    have hroom : (1 / 8) * Λ ^ 2 + (3 * G2 + 1) ≤ (Λ / 2) ^ 2 := by
      have htail : 3 * G2 + 1 ≤ Λ ^ 2 / 8 :=
        (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr (by simpa [mul_comm] using hΛsq)
      have hpiece : (1 / 8) * Λ ^ 2 = Λ ^ 2 / 8 := by ring
      have hquart : Λ ^ 2 / 8 + Λ ^ 2 / 8 = (Λ / 2) ^ 2 := by ring
      linarith
    linarith
  exact ⟨hlow, hsecond.trans hsq⟩

/-- A reference logarithm at least `K * M` forces the reference rate to be at least `K`, because the
rate is at least the logarithm divided by the geometry constant and that constant is at most `M`. -/
private theorem poleSweep_rate_lower {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W} (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) (i : Fin m) {K : ℝ} (hM : 0 < M)
    (hK : K * M ≤ T.path.referenceLog i u) :
    K ≤ T.path.rate i u := by
  have hroom : (T.geometry.room true ⟨0, hm⟩).start < u := by
    rw [T.geometry.common_start]
    exact hu
  have hlow := (T.geometry.real_rate_bounds true ⟨0, hm⟩ i u hroom).1
  have hconst : T.geometry.constant ≤ M := hT.2.2.2.2.2.2.2.1
  have hcpos : 0 < T.geometry.constant := T.geometry.constant_positive
  have hlogpos : 0 < T.path.referenceLog i u := by
    have hpos := T.geometry.reference_positive true ⟨0, hm⟩ i u hroom
    linarith
  have hdiv : T.path.referenceLog i u / M ≤ T.path.referenceLog i u / T.geometry.constant :=
    div_le_div_of_nonneg_left hlogpos.le hcpos hconst
  have hKle : K ≤ T.path.referenceLog i u / M := (le_div_iff₀ hM).mpr hK
  exact hKle.trans (hdiv.trans hlow)

/-- Every strict pair of nodes appears in the uniform gap list. -/
private theorem poleSweep_gap_mem {a b : Fin m} (hab : a < b) (G : ℝ) :
    (gapExpression a b, G) ∈ allGapComparisons m G := by
  rw [allGapComparisons, List.mem_flatMap]
  refine ⟨a, List.mem_finRange a, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨b, List.mem_finRange b, ?_⟩
  rw [if_pos hab]

/-- On the real column each reference background is bounded by the chart's background bound. -/
private theorem poleSweep_background_abs {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (l : Fin m) :
    |T.path.referenceBackground u l| ≤ |κ.backgroundBound| := by
  have hmargin := poleSweep_column_margin g Φ κ hT hm hu
  have hself : T.ordinary.value (u : ℂ) ∈
      Metric.ball (T.ordinary.value (u : ℂ)) (κ.radius / 2) :=
    Metric.mem_ball_self (div_pos κ.radius_pos (by norm_num))
  have hbg := poleSweep_background_ofReal g Φ κ hT hm hu l
  have hle := hmargin.2 (T.ordinary.value (u : ℂ)) hself l
  rw [hbg, Complex.norm_real, Real.norm_eq_abs] at hle
  exact hle

/-- The real part of a chart clock, along the ordinary real column, is `C²` past the common start. -/
private theorem poleSweep_clock_re_contDiffOn {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) (c : Fin 2) :
    ContDiffOn ℝ 2
      (fun v : ℝ => (((fastChartData A).clock c).value (T.ordinary.value (v : ℂ))).re)
      (Set.Ioi T.geometry.commonStart) := by
  rw [isOpen_Ioi.contDiffOn_iff]
  intro v hv
  let γ : ℝ → ComplexSpace n := fun w => T.ordinary.value (w : ℂ)
  let gC : ComplexSpace n → ℂ := fun z => ((fastChartData A).clock c).value z
  have hγ : AnalyticAt ℝ γ v := by
    refine AnalyticAt.pi ?_
    intro i
    simpa [γ] using poleSweep_ordinary_coord_analytic hT hm hv i
  have hγball : γ v ∈ Metric.ball (fun j => (b j : ℂ)) (κ.radius / 2) := by
    simpa [γ] using κ.box_inner (chartControlledTest_realColumn hT hm hv).2.1
  have hwide : γ v ∈ Metric.ball (fun j => (b j : ℂ)) (4 * κ.radius) := by
    rw [Metric.mem_ball]
    exact lt_trans (Metric.mem_ball.mp hγball) (by nlinarith [κ.radius_pos])
  have hord : γ v ∈ (fastChartData A).ordinaryDomain := κ.ball_inside hwide
  have hdom : γ v ∈ ((fastChartData A).clock c).domain := by
    change γ v ∈ (fastExtension D).domain ∩ ((fastChartData A).clock 0).domain ∩
      ((fastChartData A).clock 1).domain ∩ ⋂ j, ((fastChartData A).bounded j).domain at hord
    fin_cases c
    · exact hord.1.1.2
    · exact hord.1.2
  have hg : AnalyticAt ℂ gC (γ v) := by
    simpa [gC] using ((fastChartData A).clock c).analytic (γ v) hdom
  have hgR : AnalyticAt ℝ gC (γ v) := hg.restrictScalars
  have hcomp : AnalyticAt ℝ (fun w => gC (γ w)) v := hgR.comp hγ
  have hre : AnalyticAt ℝ (fun w => (gC (γ w)).re) v := by
    have houter := AnalyticAt.comp (f := fun w => gC (γ w)) (x := v)
      (Complex.reCLM.analyticAt (gC (γ v))) hcomp
    simpa [Function.comp_def, Complex.reCLM_apply] using houter
  simpa [γ, gC] using hre.contDiffAt

/-- Each real correction sum is `C²` on the open ray past the common start. -/
private theorem poleSweep_correction_contDiffOn {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (ν : ℝ) (hν : 0 ≤ ν) {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) (c : Fin 2) (j : ℕ) :
    ContDiffOn ℝ 2
      (fun v : ℝ => (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j
            (T.input (v : ℂ))).1 t).re)
      (Set.Ioi T.geometry.commonStart) := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  let f : Fin P.count → ℝ → ℝ := fun t v =>
    (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
      (P.pointAt j (T.input (v : ℂ))).1 t).re
  have hslot (t : Fin P.count) :
      ContDiffOn ℝ 2 (f t) (Set.Ioi T.geometry.commonStart) := by
    have hzero (hθ : fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 = 0) :
        f t = fun _ : ℝ => 0 := by
      funext v
      simp [f, hθ]
    by_cases hE : P.Early j t
    · have hf : f t = fun _ : ℝ => 0 := by
        funext v
        have hy : (P.pointAt j (T.input (v : ℂ))).1 t = 0 := by
          simp [FlagPresentation.pointAt, hE]
        simp only [f]
        rw [hy]
        simp [mul_zero, Complex.zero_re]
      rw [hf]
      exact contDiffOn_const
    · cases hkind : ((fastSlotEquiv g).symm t).1 with
      | thetaNode c' l =>
        by_cases hcc : c' = c
        · rw [hcc] at hkind
          let νrow : Space m := F.coefficient (g.leadingNode c) - F.coefficient l
          let θ : ℝ := g.clockRow c l / g.leadingCoeff c
          let p : ℝ → ℝ := fun v => θ *
            (Real.exp (-(∑ i : Fin m, νrow i * Real.exp (T.path.referenceLog i v))) *
              Real.exp (T.path.referenceBackground v l -
                T.path.referenceBackground v (g.leadingNode c)))
          have hpC := poleSweep_node_model_contDiff T.path νrow l (g.leadingNode c) θ
          have hp2 : ContDiff ℝ 2 p :=
            hpC.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
          have heq : ∀ v, T.geometry.commonStart < v → f t v = p v := by
            intro v hv
            have hre := poleSweep_thetaNode_term_re g Φ κ ν hν hT hm hv c l j t hkind
              (by simpa [P] using hE)
            have hassoc : (θ * Real.exp (-(∑ i : Fin m, νrow i *
                  Real.exp (T.path.referenceLog i v)))) *
                Real.exp (T.path.referenceBackground v l -
                  T.path.referenceBackground v (g.leadingNode c)) = p v := by
              simp [p]
              ring
            calc f t v = (θ * Real.exp (-(∑ i : Fin m, νrow i *
                    Real.exp (T.path.referenceLog i v)))) *
                  Real.exp (T.path.referenceBackground v l -
                    T.path.referenceBackground v (g.leadingNode c)) := by
                  simpa [f, θ, νrow] using hre
              _ = p v := hassoc
          exact hp2.contDiffOn.congr fun v hv => heq v hv
        · rw [hzero (by simp [hkind, hcc, fastThetaCoeff])]
          exact contDiffOn_const
      | thetaOrdinary c' =>
        by_cases hcc : c' = c
        · rw [hcc] at hkind
          let νrow : Space m := F.coefficient (g.leadingNode c)
          let θ : ℝ := (g.leadingCoeff c)⁻¹
          let r : ℝ → ℝ := fun v =>
            Real.exp (-(∑ i : Fin m, νrow i * Real.exp (T.path.referenceLog i v)))
          let β : ℝ → ℝ := fun v => Real.exp (-T.path.referenceBackground v (g.leadingNode c))
          let ρ : ℝ → ℝ := fun v =>
            (((fastChartData A).clock c).value (T.ordinary.value (v : ℂ))).re
          let q : ℝ → ℝ := fun v => θ * r v * β v
          let p : ℝ → ℝ := fun v => q v * ρ v
          have hr : ContDiff ℝ (⊤ : ℕ∞) r := by
            refine ContDiff.exp ?_
            refine ContDiff.neg ?_
            refine ContDiff.sum ?_
            intro i _
            exact (contDiff_const (c := νrow i)).mul ((T.path.referenceLog_smooth i).exp)
          have hβ : ContDiff ℝ (⊤ : ℕ∞) β := by
            refine ContDiff.exp ?_
            exact ((contDiff_pi.mp T.path.referenceBackground_smooth) (g.leadingNode c)).neg
          have hq2 : ContDiff ℝ 2 q := by
            have hr2 : ContDiff ℝ 2 r :=
              hr.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
            have hβ2 : ContDiff ℝ 2 β :=
              hβ.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
            exact ((contDiff_const (c := θ)).mul hr2).mul hβ2
          have hp : ContDiffOn ℝ 2 p (Set.Ioi T.geometry.commonStart) :=
            hq2.contDiffOn.mul (poleSweep_clock_re_contDiffOn g Φ κ hT hm c)
          have heq : ∀ v, T.geometry.commonStart < v → f t v = p v := by
            intro v hv
            have hre := poleSweep_thetaOrdinary_term_re g Φ κ ν hν hT hm hv c j t hkind
              (by simpa [P] using hE)
            simpa [f, p, q, r, β, ρ, θ, νrow] using hre
          exact hp.congr fun v hv => heq v hv
        · rw [hzero (by simp [hkind, hcc, fastThetaCoeff])]
          exact contDiffOn_const
      | charge =>
        rw [hzero (by simp [hkind, fastThetaCoeff])]
        exact contDiffOn_const
      | shift =>
        rw [hzero (by simp [hkind, fastThetaCoeff])]
        exact contDiffOn_const
      | shiftNode l =>
        rw [hzero (by simp [hkind, fastThetaCoeff])]
        exact contDiffOn_const
      | shiftOrdinary =>
        rw [hzero (by simp [hkind, fastThetaCoeff])]
        exact contDiffOn_const
      | inverse =>
        rw [hzero (by simp [hkind, fastThetaCoeff])]
        exact contDiffOn_const
      | leadInverse c' =>
        rw [hzero (by simp [hkind, fastThetaCoeff])]
        exact contDiffOn_const
  have hsum : (fun v : ℝ => (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j
          (T.input (v : ℂ))).1 t).re) =
      fun v : ℝ => ∑ t, f t v := by
    funext v
    simp only [f, P]
    exact Complex.re_sum (Finset.univ : Finset (Fin P.count)) fun t =>
      fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j
          (T.input (v : ℂ))).1 t
  rw [hsum]
  exact ContDiffOn.sum fun t _ => hslot t

/-- Past the common start, a real correction sum is differentiable near the point, and its derivative
is differentiable under the ordinary jet bounds. -/
private theorem poleSweep_correction_twice {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (ν : ℝ) (hν : 0 ≤ ν) {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W}
    (hT : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T)
    (hm : 0 < m) {u : ℝ} (hu : T.geometry.commonStart < u) (hε : εm.value u ≤ 1)
    (c : Fin 2) (j : ℕ) :
    let corr : ℝ → ℝ := fun v : ℝ =>
      (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j
          (T.input (v : ℂ))).1 t).re
    (∀ᶠ v in 𝓝 u, DifferentiableAt ℝ corr v) ∧ DifferentiableAt ℝ (deriv corr) u := by
  classical
  intro corr
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  let f : Fin P.count → ℝ → ℝ := fun t v =>
    (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
      (P.pointAt j (T.input (v : ℂ))).1 t).re
  have hS : corr = fun v => ∑ t, f t v := by
    funext v
    simp only [corr, f, P]
    exact Complex.re_sum (Finset.univ : Finset (Fin P.count)) fun t =>
      fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j
          (T.input (v : ℂ))).1 t
  have hdiff (v : ℝ) (hv : T.geometry.commonStart < v) (t : Fin P.count) :
      DifferentiableAt ℝ (f t) v := by
    simpa [f, P] using poleSweep_slot_diff g Φ κ ν hν hT hm hv c j t
  have hderiv2 (t : Fin P.count) : DifferentiableAt ℝ (deriv (f t)) u := by
    simpa [f, P] using (poleSweep_slot_twice g Φ κ ν hν hT hm hu hε c j t).2
  have happly : (∑ t, f t) = fun v => ∑ t, f t v := by
    funext v
    simp [Finset.sum_apply]
  have hnearS : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ corr v := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [hS, ← happly]
    exact DifferentiableAt.sum fun t _ => hdiff v hv t
  have hderivEq : deriv corr =ᶠ[𝓝 u] fun v => ∑ t, deriv (f t) v := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [hS]
    exact deriv_fun_sum fun t _ => hdiff v hv t
  refine ⟨hnearS, ?_⟩
  have hsumFun : (∑ t, deriv (f t)) = fun v => ∑ t, deriv (f t) v := by
    funext v
    simp [Finset.sum_apply]
  have hsum : DifferentiableAt ℝ (fun v => ∑ t, deriv (f t) v) u := by
    rw [← hsumFun]
    exact DifferentiableAt.sum fun t _ => hderiv2 t
  exact (hderivEq.differentiableAt_iff).mpr hsum

/-- The logarithm floor coming from the leading-coefficient ratio, three background bounds, and the
correction quotient `7/9`. It is kept irreducible so later exponential comparisons do not unfold it. -/
@[irreducible] private def poleSweepFloor (c Bb : ℝ) : ℝ :=
  Real.log c - 3 * Bb + Real.log ((7 : ℝ) / 9)

/-- Adding a nonnegative amount to an exponent does not decrease the exponential. -/
private theorem poleSweep_exp_add_le {t a : ℝ} (ha : 0 ≤ a) : Real.exp t ≤ Real.exp (a + t) := by
  apply Real.exp_le_exp.mpr
  have h0 := add_le_add_right ha t
  rw [add_zero, add_comm] at h0
  exact h0

/-- If `a = b * c` and `c` is nonzero, then `a / c = b`. -/
private theorem poleSweep_div_after_mul {a b c : ℝ} (hc : c ≠ 0) (h : a = b * c) : a / c = b := by
  rw [h, mul_div_assoc, div_self hc, mul_one]

/-- Multiplication and division associate for a positive exponential weight. -/
private theorem poleSweep_exp_mul_div (t b c : ℝ) :
    Real.exp t * b / c = Real.exp t * (b / c) :=
  mul_div_assoc _ _ _

/-- `exp(t) exp(-t) = 1`. -/
private theorem poleSweep_exp_neg_mul (t : ℝ) : Real.exp t * Real.exp (-t) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Replace the unit and the two real correction factors in `b*c*(d/e)`. -/
private theorem poleSweep_re_chain {a b c d e f g h z : ℝ}
    (h1 : a = (b * c) * (d / e)) (hc : c = f) (hd : d = g) (he : e = h)
    (hz : (b * f) * (g / h) = z) : a = z := by
  rw [h1, hc, hd, he, hz]

set_option maxHeartbeats 4000000 in
/-- The real lattice sweeps: on every ready real window after the common start of the rooms of a controlled test, each fixed positive multiple of the real retained ratio is a twice differentiable sweep whose value and speed exceed any prescribed numbers beyond common thresholds, with a curvature constant chosen before those numbers. Source: `08-mixed.tex:611–631,1285–1297,1510–1528`; `02-flags.tex:879–899`. -/
theorem fastPreChart_pole_sweeps (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m),
      g.leadingNode 1 < j →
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
                              ∀ (i : Fin (fastPoleLattices S ν).count) (a_5 L : ℝ),
                                T.geometry.commonStart < a_5 →
                                  (∀ u ∈ Icc a_5 (a_5 + L), H.Ready T.path u) →
                                    ∃ (x : ℝ → ℝ),
                                      Differentiable ℝ x ∧
                                        Differentiable ℝ (deriv x) ∧
                                          ∀ u ∈ Icc a_5 (a_5 + L),
                                            x u =
                                                (fastPoleLattices S ν).multiple i *
                                                  ((fastPoleRatio g (fastExtension D)).value
                                                      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt
                                                        j.val (T.input (Complex.ofReal u)))).re ∧
                                              Xv ≤ x u ∧
                                                V ≤ deriv x u ∧ |deriv (deriv x) u / deriv x u ^ 2| ≤ Cs / x u := by
  intro ν hν j hjLead hjRatio W _hW _hJet M pw εm _Mj
  refine ⟨(2 : ℝ), by norm_num, ?_⟩
  intro Xv V
  by_cases hM : M ≤ 0
  · refine ⟨⟨[]⟩, ?_, ?_⟩
    · intro e he
      simp at he
    · intro T hT _hMj i a₅ L ha₅ _hready
      have hconst : T.geometry.constant ≤ M := hT.2.2.2.2.2.2.2.1
      exact absurd (lt_of_lt_of_le T.geometry.constant_positive hconst) (not_lt_of_ge hM)
  · push Not at hM
    have hm : 0 < m := by
      have := j.isLt
      omega
    obtain ⟨cε, hcε⟩ := poleSweep_log_forces_small εm (by norm_num : (0 : ℝ) < 1 / 8)
    obtain ⟨G1, R1, _, _, hjet1⟩ :=
      poleSweep_correction_sum_jet g Φ κ (pw := pw) hM.le ν hν (1 : Fin 2) j.val (1 / 8)
        (by norm_num)
    obtain ⟨G0, R0, _, _, hjet0⟩ :=
      poleSweep_correction_sum_jet g Φ κ (pw := pw) hM.le ν hν (0 : Fin 2) j.val (1 / 8)
        (by norm_num)
    let Ggap : ℝ := max G0 G1
    let Rslot : ℝ := max R0 R1
    let ccoeff : ℝ := g.leadingCoeff 1 / g.leadingCoeff 0
    have hccoeff : 0 < ccoeff := div_pos (g.leading_pos 1) (g.leading_pos 0)
    let Bb : ℝ := |κ.backgroundBound|
    let G2 : ℝ := 2 * Bb / (κ.radius / 4 / (|M| + 1)) ^ 2 + Bb / (κ.radius / 4 / (|M| + 1))
    have hG2 : 0 ≤ G2 := by
      have hden : 0 < κ.radius / 4 / (|M| + 1) := div_pos (div_pos κ.radius_pos (by norm_num)) (by positivity)
      exact add_nonneg (div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (sq_nonneg _))
        (div_nonneg (abs_nonneg _) hden.le)
    let floor : ℝ := poleSweepFloor ccoeff Bb
    have hfloor_eq : floor = Real.log ccoeff - 3 * Bb + Real.log ((7 : ℝ) / 9) := by
      simp only [floor]
      unfold poleSweepFloor
      rfl
    let Kcurv : ℝ := max (2 * (3 * M + 1)) (Real.sqrt (8 * (3 * G2 + 1)))
    let Rcurv : ℝ := M * Kcurv
    let Rx : ℝ := max 0 (Real.log (max Xv 1) - floor)
    let Rv : ℝ := max 0 (max V 0 * 2 * M * Real.exp (-floor))
    let Rbig : ℝ := max (max Rcurv Rx) Rv
    let last : Fin m := ⟨m - 1, by omega⟩
    let Ppres := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
    let slotLogs : List (RateExpression m × ℝ) :=
      (List.finRange Ppres.count).map fun t =>
        (RateExpression.logarithm ⟨flagFirstIndex (Ppres.exponent t),
          flagFirstIndex_lt_of_pos (Ppres.exponent_positive t)⟩, Rslot)
    let H : RateThreshold m :=
      ⟨[(RateExpression.logarithm g.ratioNode, Rbig), (RateExpression.logarithm last, cε)] ++
          slotLogs ++ allGapComparisons m Ggap⟩
    have hmemRatio : (RateExpression.logarithm g.ratioNode, Rbig) ∈ H.comparisons := by
      refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ?_)))
      exact List.mem_cons_self
    have hmemSmall : (RateExpression.logarithm last, cε) ∈ H.comparisons := by
      refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ?_)))
      exact List.mem_cons_of_mem (RateExpression.logarithm g.ratioNode, Rbig) List.mem_cons_self
    have hmemSlot (t : Fin Ppres.count) :
        (RateExpression.logarithm ⟨flagFirstIndex (Ppres.exponent t),
          flagFirstIndex_lt_of_pos (Ppres.exponent_positive t)⟩, Rslot) ∈ H.comparisons := by
      refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ?_)))
      exact List.mem_map.mpr ⟨t, List.mem_finRange _, rfl⟩
    have hmemGap {a b : Fin m} (hab : a < b) :
        (gapExpression a b, Ggap) ∈ H.comparisons := by
      exact List.mem_append.mpr (Or.inr (poleSweep_gap_mem hab Ggap))
    refine ⟨H, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact chartComparison_log _ _
          · exact chartComparison_log _ _
        · rw [List.mem_map] at he
          obtain ⟨t, _, rfl⟩ := he
          exact chartComparison_log _ _
      · exact chartComparison_mem_allGapComparisons he
    · intro T hT _hMj i a₅ L ha₅ hready
      by_cases hL : L < 0
      · refine ⟨fun _ => 1, differentiable_const _, ?_, ?_⟩
        · rw [show deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 by funext; simp]
          exact differentiable_const _
        · intro u hu
          have hmem : a₅ ≤ u ∧ u ≤ a₅ + L := by simpa [Set.mem_Icc] using hu
          linarith
      · push Not at hL
        have hab : a₅ ≤ a₅ + L := le_add_of_nonneg_right hL
        have hlast : T.path.smallestNode = last := by
          apply Fin.ext
          have hs := T.path.smallest_last
          simp [last]
          omega
        have hεOf (u : ℝ) (hu : u ∈ Icc a₅ (a₅ + L)) : εm.value u ≤ 1 / 8 := by
          have hu0 : T.geometry.commonStart < u :=
            lt_of_lt_of_le ha₅ (mem_Icc.mp hu).1
          have hlog := poleSweep_ready_log hmemSmall (hready u hu)
          have hexp : T.path.referenceLog last u = Real.exp u := by
            rw [← hlast]
            exact T.path.smallest_log u (lt_of_le_of_lt T.geometry.path_start hu0)
          exact hcε u (by simpa [hexp] using hlog)
        let S1 : ℝ → ℝ := fun v : ℝ =>
          (∑ t, fastThetaCoeff g (1 : Fin 2) ((fastSlotEquiv g).symm t).1 *
            (Ppres.pointAt j.val (T.input (v : ℂ))).1 t).re
        let S0 : ℝ → ℝ := fun v : ℝ =>
          (∑ t, fastThetaCoeff g (0 : Fin 2) ((fastSlotEquiv g).symm t).1 *
            (Ppres.pointAt j.val (T.input (v : ℂ))).1 t).re
        have hslotLog (u : ℝ) (hu : u ∈ Icc a₅ (a₅ + L)) :
            (∀ t : Fin Ppres.count,
              R1 ≤ T.path.referenceLog ⟨flagFirstIndex (Ppres.exponent t),
                flagFirstIndex_lt_of_pos (Ppres.exponent_positive t)⟩ u) ∧
            (∀ t : Fin Ppres.count,
              R0 ≤ T.path.referenceLog ⟨flagFirstIndex (Ppres.exponent t),
                flagFirstIndex_lt_of_pos (Ppres.exponent_positive t)⟩ u) ∧
            (∀ t : Fin Ppres.count, ∀ i : Fin m,
              flagFirstIndex (Ppres.exponent t) < i.val →
                G1 ≤ T.path.referenceLog ⟨flagFirstIndex (Ppres.exponent t),
                    flagFirstIndex_lt_of_pos (Ppres.exponent_positive t)⟩ u -
                  T.path.referenceLog i u) ∧
            (∀ t : Fin Ppres.count, ∀ i : Fin m,
              flagFirstIndex (Ppres.exponent t) < i.val →
                G0 ≤ T.path.referenceLog ⟨flagFirstIndex (Ppres.exponent t),
                    flagFirstIndex_lt_of_pos (Ppres.exponent_positive t)⟩ u -
                  T.path.referenceLog i u) := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro t
            exact (le_max_right R0 R1).trans
              (poleSweep_ready_log (hmemSlot t) (hready u hu))
          · intro t
            exact (le_max_left R0 R1).trans
              (poleSweep_ready_log (hmemSlot t) (hready u hu))
          · intro t i hi
            have hab : (⟨flagFirstIndex (Ppres.exponent t),
                flagFirstIndex_lt_of_pos (Ppres.exponent_positive t)⟩ : Fin m) < i := by
              simpa [Fin.lt_def] using hi
            exact (le_max_right G0 G1).trans
              (poleSweep_ready_gap (hmemGap hab) (hready u hu))
          · intro t i hi
            have hab : (⟨flagFirstIndex (Ppres.exponent t),
                flagFirstIndex_lt_of_pos (Ppres.exponent_positive t)⟩ : Fin m) < i := by
              simpa [Fin.lt_def] using hi
            exact (le_max_left G0 G1).trans
              (poleSweep_ready_gap (hmemGap hab) (hready u hu))
        have hS1jet (u : ℝ) (hu : u ∈ Icc a₅ (a₅ + L)) :
            |S1 u| ≤ 1 / 8 ∧ |deriv S1 u| ≤ 1 / 8 ∧ |deriv (deriv S1) u| ≤ 1 / 8 := by
          have hu0 : T.geometry.commonStart < u :=
            lt_of_lt_of_le ha₅ (mem_Icc.mp hu).1
          have hε1 : εm.value u ≤ 1 := (hεOf u hu).trans (by norm_num)
          have hlogs := (hslotLog u hu).1
          have hgaps := (hslotLog u hu).2.2.1
          simpa [S1, Ppres] using hjet1 hT hm hu0 hε1 hlogs hgaps
        have hS0jet (u : ℝ) (hu : u ∈ Icc a₅ (a₅ + L)) :
            |S0 u| ≤ 1 / 8 ∧ |deriv S0 u| ≤ 1 / 8 ∧ |deriv (deriv S0) u| ≤ 1 / 8 := by
          have hu0 : T.geometry.commonStart < u :=
            lt_of_lt_of_le ha₅ (mem_Icc.mp hu).1
          have hε1 : εm.value u ≤ 1 := (hεOf u hu).trans (by norm_num)
          have hlogs := (hslotLog u hu).2.1
          have hgaps := (hslotLog u hu).2.2.2
          simpa [S0, Ppres] using hjet0 hT hm hu0 hε1 hlogs hgaps
        have hS1C : ContDiffOn ℝ 2 S1 (Ioi T.geometry.commonStart) := by
          simpa [S1, Ppres] using
            poleSweep_correction_contDiffOn g Φ κ ν hν hT hm (1 : Fin 2) j.val
        have hS0C : ContDiffOn ℝ 2 S0 (Ioi T.geometry.commonStart) := by
          simpa [S0, Ppres] using
            poleSweep_correction_contDiffOn g Φ κ ν hν hT hm (0 : Fin 2) j.val
        let N : ℝ → ℝ := fun v => 1 + S1 v
        let Dfun : ℝ → ℝ := fun v => 1 + S0 v
        have hNC : ContDiffOn ℝ 2 N (Ioi T.geometry.commonStart) := by
          simpa [N, Pi.add_apply] using (contDiffOn_const (c := (1 : ℝ))).add hS1C
        have hDC : ContDiffOn ℝ 2 Dfun (Ioi T.geometry.commonStart) := by
          simpa [Dfun, Pi.add_apply] using (contDiffOn_const (c := (1 : ℝ))).add hS0C
        let ray : Set ℝ := Ioi T.geometry.commonStart
        let half : Set ℝ := Ioi ((1 : ℝ) / 2)
        let U : Set ℝ := (ray ∩ N ⁻¹' half) ∩ (ray ∩ Dfun ⁻¹' half)
        have hUopen : IsOpen U :=
          (hNC.continuousOn.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi).inter
            (hDC.continuousOn.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi)
        have hUray : U ⊆ ray := fun _ hv => hv.1.1
        have hNlo (u : ℝ) (hu : u ∈ Icc a₅ (a₅ + L)) : (7 : ℝ) / 8 ≤ N u := by
          have hlow := (abs_le.mp (hS1jet u hu).1).1
          dsimp [N]
          linarith
        have hNhi (u : ℝ) (hu : u ∈ Icc a₅ (a₅ + L)) : N u ≤ (9 : ℝ) / 8 := by
          have hup := (abs_le.mp (hS1jet u hu).1).2
          dsimp [N]
          linarith
        have hDlo (u : ℝ) (hu : u ∈ Icc a₅ (a₅ + L)) : (7 : ℝ) / 8 ≤ Dfun u := by
          have hlow := (abs_le.mp (hS0jet u hu).1).1
          dsimp [Dfun]
          linarith
        have hDhi (u : ℝ) (hu : u ∈ Icc a₅ (a₅ + L)) : Dfun u ≤ (9 : ℝ) / 8 := by
          have hup := (abs_le.mp (hS0jet u hu).1).2
          dsimp [Dfun]
          linarith
        have hNpos (u : ℝ) (hu : u ∈ Icc a₅ (a₅ + L)) : 0 < N u :=
          lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7 / 8) (hNlo u hu)
        have hDpos (u : ℝ) (hu : u ∈ Icc a₅ (a₅ + L)) : 0 < Dfun u :=
          lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7 / 8) (hDlo u hu)
        have hseg : Icc a₅ (a₅ + L) ⊆ U := by
          intro u hu
          have hu0 : T.geometry.commonStart < u :=
            lt_of_lt_of_le ha₅ (mem_Icc.mp hu).1
          refine ⟨⟨hu0, ?_⟩, ⟨hu0, ?_⟩⟩
          · change (1 : ℝ) / 2 < N u
            linarith [hNlo u hu]
          · change (1 : ℝ) / 2 < Dfun u
            linarith [hDlo u hu]
        have hNne : ∀ v ∈ U, N v ≠ 0 := by
          intro v hv
          have hlt : (1 : ℝ) / 2 < N v := hv.1.2
          linarith
        have hDne : ∀ v ∈ U, Dfun v ≠ 0 := by
          intro v hv
          have hlt : (1 : ℝ) / 2 < Dfun v := hv.2.2
          linarith
        let φ : ℝ → ℝ := fun v =>
          T.path.referenceBackground v (g.leadingNode 1) -
            T.path.referenceBackground v (g.leadingNode 0) -
            T.path.referenceBackground v g.ratioNode
        let Q : ℝ → ℝ := fun v => Real.log (N v) - Real.log (Dfun v)
        let Lfun : ℝ → ℝ := T.path.referenceLog g.ratioNode
        let f0 : ℝ → ℝ := fun v => Lfun v + Real.log ccoeff + φ v + Q v
        have hLC : ContDiff ℝ 2 Lfun :=
          (T.path.referenceLog_smooth g.ratioNode).of_le
            (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
        have hφC : ContDiff ℝ 2 φ := by
          have hB (l : Fin m) : ContDiff ℝ 2 (fun v => T.path.referenceBackground v l) :=
            ((contDiff_pi.mp T.path.referenceBackground_smooth) l).of_le
              (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
          simpa [φ] using
            ((hB (g.leadingNode 1)).sub (hB (g.leadingNode 0))).sub (hB g.ratioNode)
        have hNlog : ContDiffOn ℝ 2 (fun v => Real.log (N v)) U :=
          (hNC.mono hUray).log hNne
        have hDlog : ContDiffOn ℝ 2 (fun v => Real.log (Dfun v)) U :=
          (hDC.mono hUray).log hDne
        have hQC : ContDiffOn ℝ 2 Q U := by
          simpa [Q] using hNlog.sub hDlog
        have hfC : ContDiffOn ℝ 2 f0 U := by
          simpa [f0, Lfun, Q, φ] using
            (((hLC.contDiffOn.add (contDiffOn_const (c := Real.log ccoeff))).add
              hφC.contDiffOn).add hQC)
        obtain ⟨x0, hx0, hx0', hx0eq⟩ :=
          exists_twice_differentiable_extension hUopen hab hseg hfC
        let mult : ℝ := (fastPoleLattices S ν).multiple i
        have hmult : 0 < mult := (fastPoleLattices S ν).multiple_positive i
        have hmult1 : (1 : ℝ) ≤ mult := by
          simp only [mult, fastPoleLattices]
          have : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
          linarith
        let x : ℝ → ℝ := fun v => mult * Real.exp (x0 v)
        have hx : Differentiable ℝ x := fun v =>
          ((hx0 v).hasDerivAt.exp.const_mul mult).differentiableAt
        have hxformula : deriv x = fun v => mult * (Real.exp (x0 v) * deriv x0 v) :=
          funext fun v => ((hx0 v).hasDerivAt.exp.const_mul mult).deriv
        have hx' : Differentiable ℝ (deriv x) := by
          rw [hxformula]
          intro v
          exact (((hx0 v).hasDerivAt.exp.mul (hx0' v).hasDerivAt).const_mul mult).differentiableAt
        have hRbig0 : 0 ≤ Rbig := by
          have hKc : 0 ≤ Kcurv := by
            have : (0 : ℝ) ≤ 2 * (3 * M + 1) := by linarith
            exact le_trans this (le_max_left _ _)
          exact le_trans (mul_nonneg hM.le hKc)
            (le_trans (le_max_left Rcurv Rx) (le_max_left _ Rv))
        refine ⟨x, hx, hx', ?_⟩
        intro u hu
        have hu0 : T.geometry.commonStart < u :=
          lt_of_lt_of_le ha₅ (mem_Icc.mp hu).1
        have huU : u ∈ U := hseg hu
        have hε : εm.value u ≤ 1 / 8 := hεOf u hu
        have hε1 : εm.value u ≤ 1 := hε.trans (by norm_num)
        have hlogR : Rbig ≤ Lfun u := by
          simpa [Lfun] using poleSweep_ready_log hmemRatio (hready u hu)
        have hrateK : Kcurv ≤ T.path.rate g.ratioNode u :=
          poleSweep_rate_lower hT hm hu0 g.ratioNode hM (by
            calc Kcurv * M = Rcurv := by ring
              _ ≤ Rbig := le_trans (le_max_left Rcurv Rx) (le_max_left _ Rv)
              _ ≤ T.path.referenceLog g.ratioNode u := by simpa [Lfun] using hlogR)
        have hrateR : Rbig / M ≤ T.path.rate g.ratioNode u :=
          poleSweep_rate_lower hT hm hu0 g.ratioNode hM
            (by simpa [div_mul_cancel₀ _ hM.ne', Lfun] using hlogR)
        have hΛ1 : 2 * (3 * M + 1) ≤ T.path.rate g.ratioNode u :=
          (le_max_left _ _).trans hrateK
        have hΛsq : 8 * (3 * G2 + 1) ≤ (T.path.rate g.ratioNode u) ^ 2 := by
          have hsqrt : Real.sqrt (8 * (3 * G2 + 1)) ≤ T.path.rate g.ratioNode u :=
            (le_max_right _ _).trans hrateK
          have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
          have hnn : 0 ≤ 8 * (3 * G2 + 1) := by
            have : (0 : ℝ) ≤ 3 * G2 + 1 := by linarith
            nlinarith
          rw [← Real.sq_sqrt hnn]
          exact hpow
        have hdΛ : |deriv (T.path.rate g.ratioNode) u| ≤
            (1 / 8) * (T.path.rate g.ratioNode u) ^ 2 :=
          (poleSweep_rate_second_le hT hm hu0 g.ratioNode).trans
            (mul_le_mul_of_nonneg_right hε (sq_nonneg _))
        have hφjet := poleSweep_unitPhase_jet_le g Φ κ hT hm hu0 hε1
        have hφ2 : |deriv (deriv φ) u| ≤ 3 * G2 := by
          simpa [φ, G2, Bb] using hφjet.2
        have hφ1 : |deriv φ u| ≤ 3 * M := by
          simpa [φ] using hφjet.1
        have hS1twice :
            (∀ᶠ v in 𝓝 u, DifferentiableAt ℝ S1 v) ∧ DifferentiableAt ℝ (deriv S1) u := by
          simpa [S1, Ppres] using
            poleSweep_correction_twice g Φ κ ν hν hT hm hu0 hε1 (1 : Fin 2) j.val
        have hS0twice :
            (∀ᶠ v in 𝓝 u, DifferentiableAt ℝ S0 v) ∧ DifferentiableAt ℝ (deriv S0) u := by
          simpa [S0, Ppres] using
            poleSweep_correction_twice g Φ κ ν hν hT hm hu0 hε1 (0 : Fin 2) j.val
        have hNder : deriv N =ᶠ[𝓝 u] deriv S1 := by
          filter_upwards [hS1twice.1] with v hv
          have hfun : N = (fun _ : ℝ => (1 : ℝ)) + S1 := by
            funext w
            rfl
          rw [hfun, deriv_add (differentiableAt_const _) hv, deriv_const, zero_add]
        have hDder : deriv Dfun =ᶠ[𝓝 u] deriv S0 := by
          filter_upwards [hS0twice.1] with v hv
          have hfun : Dfun = (fun _ : ℝ => (1 : ℝ)) + S0 := by
            funext w
            rfl
          rw [hfun, deriv_add (differentiableAt_const _) hv, deriv_const, zero_add]
        have hNnear : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ N v := by
          filter_upwards [hS1twice.1] with v hv
          have hfun : N = (fun _ : ℝ => (1 : ℝ)) + S1 := by
            funext w
            rfl
          rw [hfun]
          exact (differentiableAt_const _).add hv
        have hDnear : ∀ᶠ v in 𝓝 u, DifferentiableAt ℝ Dfun v := by
          filter_upwards [hS0twice.1] with v hv
          have hfun : Dfun = (fun _ : ℝ => (1 : ℝ)) + S0 := by
            funext w
            rfl
          rw [hfun]
          exact (differentiableAt_const _).add hv
        have hN2 : DifferentiableAt ℝ (deriv N) u :=
          (hNder.differentiableAt_iff).mpr hS1twice.2
        have hD2 : DifferentiableAt ℝ (deriv Dfun) u :=
          (hDder.differentiableAt_iff).mpr hS0twice.2
        have hN0 : |N u - 1| ≤ 1 / 8 := by
          simpa [N] using (hS1jet u hu).1
        have hD0 : |Dfun u - 1| ≤ 1 / 8 := by
          simpa [Dfun] using (hS0jet u hu).1
        have hN1b : |deriv N u| ≤ 1 / 8 := by
          rw [hNder.self_of_nhds]
          exact (hS1jet u hu).2.1
        have hD1b : |deriv Dfun u| ≤ 1 / 8 := by
          rw [hDder.self_of_nhds]
          exact (hS0jet u hu).2.1
        have hN2b : |deriv (deriv N) u| ≤ 1 / 8 := by
          rw [hNder.deriv_eq]
          exact (hS1jet u hu).2.2
        have hD2b : |deriv (deriv Dfun) u| ≤ 1 / 8 := by
          rw [hDder.deriv_eq]
          exact (hS0jet u hu).2.2
        have hQjet := poleSweep_log_quotient_jet hNnear hN2 hDnear hD2 hN0 hN1b hN2b hD0 hD1b hD2b
        have hQ1 : |deriv Q u| ≤ 1 := by
          simpa [Q] using hQjet.2.2.1
        have hQ2 : |deriv (deriv Q) u| ≤ 1 := by
          simpa [Q] using hQjet.2.2.2
        have hQdiff : DifferentiableAt ℝ Q u := by
          simpa [Q] using hQjet.1
        have hQdiff2 : DifferentiableAt ℝ (deriv Q) u := by
          simpa [Q] using hQjet.2.1
        have hγ' : |deriv φ u + deriv Q u| ≤ 3 * M + 1 := by
          have habs := abs_add_le (deriv φ u) (deriv Q u)
          linarith [hφ1, hQ1]
        have hγ'' : |deriv (deriv φ) u + deriv (deriv Q) u| ≤ 3 * G2 + 1 := by
          have habs := abs_add_le (deriv (deriv φ) u) (deriv (deriv Q) u)
          linarith [hφ2, hQ2]
        have harith := poleSweep_curvature_arith hM.le hG2 hΛ1 hΛsq hdΛ hγ' hγ''
        have hLdiff : Differentiable ℝ Lfun := hLC.differentiable (by simp)
        have hφdiff : Differentiable ℝ φ := hφC.differentiable (by simp)
        have hQon : DifferentiableOn ℝ Q U := hQC.differentiableOn (by simp)
        have hf0deriv (v : ℝ) (hv : v ∈ U) :
            deriv f0 v = T.path.rate g.ratioNode v + deriv φ v + deriv Q v := by
          have hQd : DifferentiableAt ℝ Q v :=
            (hQon v hv).differentiableAt (hUopen.mem_nhds hv)
          have hLd := hLdiff.differentiableAt (x := v)
          have hφd := hφdiff.differentiableAt (x := v)
          have hcd : DifferentiableAt ℝ (fun _ : ℝ => Real.log ccoeff) v := differentiableAt_const _
          have hfun : f0 = ((Lfun + fun _ : ℝ => Real.log ccoeff) + φ) + Q := by
            funext w
            rfl
          rw [hfun, deriv_add ((hLd.add hcd).add hφd) hQd, deriv_add (hLd.add hcd) hφd,
            deriv_add hLd hcd, deriv_const, add_zero]
          have hrate : deriv Lfun v = T.path.rate g.ratioNode v := by
            simp [Lfun, FreePath.rate]
          rw [hrate]
        have hnearF : deriv f0 =ᶠ[𝓝 u] fun v =>
            T.path.rate g.ratioNode v + deriv φ v + deriv Q v := by
          filter_upwards [hUopen.mem_nhds huU] with v hv
          exact hf0deriv v hv
        have hf0' : deriv f0 u = T.path.rate g.ratioNode u + deriv φ u + deriv Q u :=
          hf0deriv u huU
        have hrateD : DifferentiableAt ℝ (T.path.rate g.ratioNode) u := by
          have hD : DifferentiableAt ℝ (deriv Lfun) u :=
            hLC.differentiable_deriv_two.differentiableAt
          have hfun : deriv Lfun = T.path.rate g.ratioNode := by
            funext v
            simp [Lfun, FreePath.rate]
          exact hfun ▸ hD
        have hφD : DifferentiableAt ℝ (deriv φ) u :=
          hφC.differentiable_deriv_two.differentiableAt
        have hf0'' : deriv (deriv f0) u =
            deriv (T.path.rate g.ratioNode) u + deriv (deriv φ) u + deriv (deriv Q) u := by
          have hstep := hnearF.deriv_eq
          have hfun : (fun v => T.path.rate g.ratioNode v + deriv φ v + deriv Q v) =
              (T.path.rate g.ratioNode + deriv φ) + deriv Q := by
            funext v
            rfl
          have hrhs : deriv (fun v => T.path.rate g.ratioNode v + deriv φ v + deriv Q v) u =
              deriv (T.path.rate g.ratioNode) u + deriv (deriv φ) u + deriv (deriv Q) u := by
            rw [hfun, deriv_add (hrateD.add hφD) hQdiff2, deriv_add hrateD hφD]
          exact hstep.trans hrhs
        have hlow' : T.path.rate g.ratioNode u / 2 ≤ deriv f0 u := by
          rw [hf0']
          simpa [add_assoc] using harith.1
        have hsecond_le : |deriv (deriv f0) u| ≤ deriv f0 u ^ 2 := by
          rw [hf0'', hf0']
          simpa [add_assoc] using harith.2
        have hx0u : x0 u = f0 u := (hx0eq u hu).1
        have hx0d : deriv x0 u = deriv f0 u := (hx0eq u hu).2.1
        have hx0dd : deriv (deriv x0) u = deriv (deriv f0) u := (hx0eq u hu).2.2
        have hne : deriv x0 u ≠ 0 := by
          rw [hx0d]
          have hpos : 0 < T.path.rate g.ratioNode u / 2 := by
            have hratepos : 0 < T.path.rate g.ratioNode u :=
              (poleSweep_rate_le hT hm hu0 g.ratioNode).1
            linarith
          linarith
        have hbound : |deriv (deriv x0) u| ≤ (2 - 1) * deriv x0 u ^ 2 := by
          rw [hx0dd, hx0d]
          have hcoe : (2 - 1) * deriv f0 u ^ 2 = deriv f0 u ^ 2 := by ring
          rw [hcoe]
          exact hsecond_le
        have hcurv := sweep_curvature_of_exp mult hmult x0 hx0 hx0' u (2 : ℝ) hne hbound
        have hφabs : |φ u| ≤ 3 * Bb := by
          have h1 := poleSweep_background_abs g Φ κ hT hm hu0 (g.leadingNode 1)
          have h0b := poleSweep_background_abs g Φ κ hT hm hu0 (g.leadingNode 0)
          have hr := poleSweep_background_abs g Φ κ hT hm hu0 g.ratioNode
          have habs : |φ u| ≤ |T.path.referenceBackground u (g.leadingNode 1)| +
              |T.path.referenceBackground u (g.leadingNode 0)| +
              |T.path.referenceBackground u g.ratioNode| := by
            simp only [φ]
            calc |T.path.referenceBackground u (g.leadingNode 1) -
                  T.path.referenceBackground u (g.leadingNode 0) -
                  T.path.referenceBackground u g.ratioNode|
                ≤ |T.path.referenceBackground u (g.leadingNode 1) -
                    T.path.referenceBackground u (g.leadingNode 0)| +
                  |T.path.referenceBackground u g.ratioNode| := abs_sub _ _
              _ ≤ |T.path.referenceBackground u (g.leadingNode 1)| +
                  |T.path.referenceBackground u (g.leadingNode 0)| +
                  |T.path.referenceBackground u g.ratioNode| := by
                  gcongr
                  exact abs_sub _ _
          have h1' : |T.path.referenceBackground u (g.leadingNode 1)| ≤ Bb := by
            simpa [Bb] using h1
          have h0' : |T.path.referenceBackground u (g.leadingNode 0)| ≤ Bb := by
            simpa [Bb] using h0b
          have hr' : |T.path.referenceBackground u g.ratioNode| ≤ Bb := by
            simpa [Bb] using hr
          linarith
        have hφlo : -3 * Bb ≤ φ u := by
          simpa [neg_mul] using (abs_le.mp hφabs).1
        have hquot : (7 : ℝ) / 9 ≤ N u / Dfun u := by
          have hDpos : 0 < Dfun u := by linarith [hDlo u hu]
          have hleft : (7 : ℝ) / 8 / Dfun u ≤ N u / Dfun u :=
            div_le_div_of_nonneg_right (by linarith [hNlo u hu]) hDpos.le
          have hright : (7 : ℝ) / 8 / ((9 : ℝ) / 8) ≤ (7 : ℝ) / 8 / Dfun u :=
            div_le_div_of_nonneg_left (by norm_num) hDpos (by linarith [hDhi u hu])
          have h79 : (7 : ℝ) / 9 = (7 : ℝ) / 8 / ((9 : ℝ) / 8) := by norm_num
          linarith
        have hlogQ : Real.log ((7 : ℝ) / 9) ≤ Real.log (N u) - Real.log (Dfun u) := by
          have hNp : 0 < N u := hNpos u hu
          have hDp : 0 < Dfun u := hDpos u hu
          rw [← Real.log_div hNp.ne' hDp.ne']
          exact Real.log_le_log (by norm_num) hquot
        have hflo : Lfun u + floor ≤ f0 u := by
          have hrest : floor ≤ Real.log ccoeff + φ u + (Real.log (N u) - Real.log (Dfun u)) := by
            rw [hfloor_eq]
            linarith [hφlo, hlogQ]
          simp only [f0, Q]
          linarith
        have hXv : Xv ≤ x u := by
          have hmax : (0 : ℝ) < max Xv 1 :=
            lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
          have hlogle : Real.log (max Xv 1) ≤ Rbig + floor := by
            have hsub : Real.log (max Xv 1) - floor ≤ Rbig :=
              (le_max_right (0 : ℝ) (Real.log (max Xv 1) - floor)).trans
                (le_trans (le_max_right Rcurv Rx) (le_max_left _ Rv))
            have h := add_le_add_right hsub floor
            rw [add_comm floor (Real.log (max Xv 1) - floor), sub_add_cancel,
              add_comm floor Rbig] at h
            exact h
          have hshift : Rbig + floor ≤ Lfun u + floor := by
            have h := add_le_add_right hlogR floor
            rwa [add_comm floor Rbig, add_comm floor (Lfun u)] at h
          have hexpge : max Xv 1 ≤ Real.exp (f0 u) := by
            rw [← Real.exp_log hmax]
            exact Real.exp_le_exp.mpr (hlogle.trans (hshift.trans hflo))
          have hmulge : Real.exp (f0 u) ≤ x u := by
            have hform : x u = mult * Real.exp (f0 u) := by
              have hxdef : x u = mult * Real.exp (x0 u) := rfl
              rw [hxdef, hx0u]
            rw [hform]
            exact le_mul_of_one_le_left (Real.exp_nonneg _) hmult1
          exact (le_max_left Xv 1).trans (hexpge.trans hmulge)
        have hV : V ≤ deriv x u := by
          have hhalf : Rbig / (2 * M) ≤ deriv f0 u := by
            have hcmp : Rbig / M / 2 ≤ T.path.rate g.ratioNode u / 2 :=
              div_le_div_of_nonneg_right hrateR (by norm_num)
            have hform : Rbig / M / 2 = Rbig / (2 * M) := by
              rw [div_div, mul_comm]
            rw [← hform]
            exact hcmp.trans hlow'
          have hxform : deriv x u = x u * deriv f0 u := by
            rw [hxformula]
            show mult * (Real.exp (x0 u) * deriv x0 u) = x u * deriv f0 u
            rw [hx0u, hx0d]
            have hxdef : x u = mult * Real.exp (f0 u) := by
              have h0 : x u = mult * Real.exp (x0 u) := rfl
              rw [h0, hx0u]
            rw [hxdef, mul_assoc]
          have hxge : Real.exp (f0 u) ≤ x u := by
            have hform : x u = mult * Real.exp (f0 u) := by
              have hxdef : x u = mult * Real.exp (x0 u) := rfl
              rw [hxdef, hx0u]
            rw [hform]
            exact le_mul_of_one_le_left (Real.exp_nonneg _) hmult1
          have hnonneg : 0 ≤ Rbig / (2 * M) :=
            div_nonneg hRbig0 (mul_nonneg (by norm_num) hM.le)
          have hff : Real.exp (Rbig + floor) ≤ Real.exp (f0 u) := by
            have hshift : Rbig + floor ≤ Lfun u + floor := by
              have h := add_le_add_right hlogR floor
              rwa [add_comm floor Rbig, add_comm floor (Lfun u)] at h
            exact Real.exp_le_exp.mpr (hshift.trans hflo)
          have hprod : Real.exp (Rbig + floor) * (Rbig / (2 * M)) ≤ deriv x u := by
            have hleft : Real.exp (Rbig + floor) * (Rbig / (2 * M)) ≤
                Real.exp (f0 u) * (Rbig / (2 * M)) :=
              mul_le_mul_of_nonneg_right hff hnonneg
            have hxpos : 0 ≤ x u := by
              have hxdef : x u = mult * Real.exp (x0 u) := rfl
              rw [hxdef]
              exact mul_nonneg hmult.le (Real.exp_nonneg _)
            have hright : Real.exp (f0 u) * (Rbig / (2 * M)) ≤ x u * deriv f0 u :=
              mul_le_mul hxge hhalf hnonneg hxpos
            exact le_of_le_of_eq (hleft.trans hright) hxform.symm
          have hfloorge : max V 0 ≤ Real.exp (Rbig + floor) * (Rbig / (2 * M)) := by
            have hP : max V 0 * 2 * M * Real.exp (-floor) ≤ Rbig := by
              have hRv : max V 0 * 2 * M * Real.exp (-floor) ≤ Rv := by
                dsimp [Rv]
                exact le_max_right 0 _
              exact hRv.trans (le_max_right _ _)
            have hE : Real.exp floor * Real.exp (-floor) = 1 :=
              poleSweep_exp_neg_mul floor
            have hcancel : Real.exp floor * (max V 0 * 2 * M * Real.exp (-floor)) =
                max V 0 * (2 * M) := by
              calc Real.exp floor * (max V 0 * 2 * M * Real.exp (-floor))
                  = max V 0 * (2 * M) * (Real.exp floor * Real.exp (-floor)) := by ring
                _ = max V 0 * (2 * M) := by rw [hE, mul_one]
            have hcmp : Real.exp floor * (max V 0 * 2 * M * Real.exp (-floor)) / (2 * M) ≤
                Real.exp floor * Rbig / (2 * M) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hP (Real.exp_nonneg _)) (mul_nonneg (by norm_num) hM.le)
            have heq : Real.exp floor * (max V 0 * 2 * M * Real.exp (-floor)) / (2 * M) =
                max V 0 :=
              poleSweep_div_after_mul (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hM.ne') hcancel
            have hge : Real.exp floor ≤ Real.exp (Rbig + floor) :=
              poleSweep_exp_add_le hRbig0
            have hbase := mul_le_mul_of_nonneg_right hge hnonneg
            have hshape := poleSweep_exp_mul_div floor Rbig (2 * M)
            have h1 := (heq.symm.trans_le hcmp)
            have h2 := hshape.trans_le hbase
            exact h1.trans h2
          exact (le_max_left V 0).trans (hfloorge.trans hprod)
        have hden : 1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
            (Ppres.pointAt j.val (T.input (u : ℂ))).1 t ≠ 0 := by
          intro hz
          have hre : (1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
              (Ppres.pointAt j.val (T.input (u : ℂ))).1 t).re = Dfun u := by
            rw [Complex.add_re, Complex.one_re]
          have hzero : Dfun u = 0 := by
            rw [← hre, hz, Complex.zero_re]
          exact (by norm_num : ¬ ((7 : ℝ) / 8 ≤ 0)) (hzero ▸ hDlo u hu)
        have hval := poleSweep_value_re g Φ κ ν hν j hjRatio hT hm hu0 hden
        have hunit := poleSweep_unit_re_eq g Φ κ hT hm hu0
        have hNu : (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 *
            (Ppres.pointAt j.val (T.input (u : ℂ))).1 t).re = N u := by
          rw [Complex.add_re, Complex.one_re]
        have hDu : (1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
            (Ppres.pointAt j.val (T.input (u : ℂ))).1 t).re = Dfun u := by
          rw [Complex.add_re, Complex.one_re]
        have hexp_f : Real.exp (f0 u) =
            Real.exp (Lfun u) * ccoeff * Real.exp (φ u) * (N u / Dfun u) := by
          have hNp : 0 < N u := hNpos u hu
          have hDp : 0 < Dfun u := hDpos u hu
          have hdivp : 0 < N u / Dfun u := div_pos hNp hDp
          have hform : f0 u = Lfun u + Real.log ccoeff + φ u + Real.log (N u / Dfun u) := by
            rw [show f0 u = Lfun u + Real.log ccoeff + φ u +
                (Real.log (N u) - Real.log (Dfun u)) by rfl, Real.log_div hNp.ne' hDp.ne']
          rw [hform, Real.exp_add, Real.exp_log hdivp, Real.exp_add, Real.exp_add,
            Real.exp_log hccoeff]
        have hexp_grp : Real.exp (Lfun u) * (ccoeff * Real.exp (φ u)) * (N u / Dfun u) =
            Real.exp (f0 u) := by
          have hinner : Real.exp (Lfun u) * (ccoeff * Real.exp (φ u)) =
              Real.exp (Lfun u) * ccoeff * Real.exp (φ u) := by
            rw [← mul_assoc]
          rw [hinner, hexp_f]
        have hre_eq := poleSweep_re_chain hval hunit hNu hDu hexp_grp
        have hxdef : x u = mult * Real.exp (x0 u) := rfl
        have hx_eq :=
          (hxdef.trans (congrArg (fun t => mult * Real.exp t) hx0u)).trans
            (congrArg (fun t => mult * t) hre_eq.symm)
        refine ⟨?_, hXv, hV, ?_⟩
        · exact hx_eq
        · exact hcurv

end Hilbert16.MixedLayers
