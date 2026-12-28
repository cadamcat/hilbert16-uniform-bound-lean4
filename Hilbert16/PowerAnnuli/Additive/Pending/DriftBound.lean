import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.DriftConstants
import Hilbert16.PowerAnnuli.Additive.Pending.ActionDeriv
import Hilbert16.PowerAnnuli.Additive.Pending.ResidualDeriv
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualLemmas
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.AnnularDiagonal
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.PowerAnnuli.Pending.LogPowerDynamics
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.L3Schwarz
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Integration of the residual drift
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC mkArg mkArgC)
open scoped Topology

private theorem nzSign_mul {x : ℝ} (hx : x ≠ 0) :
    (if 0 < x then (1 : ℝ) else -1) * x = |x| := by
  by_cases hp : 0 < x
  · simp [hp, abs_of_pos hp]
  · have hlt : x < 0 := lt_of_le_of_ne (le_of_not_gt hp) hx
    simp [hp, abs_of_neg hlt]

private theorem exists_gt_on_right {f : ℝ → ℝ} {f' a b : ℝ}
    (hf : HasDerivAt f f' a) (hp : 0 < f') (hab : a < b) :
    ∃ x ∈ Ioo a b, f a < f x := by
  have hhalf : 0 < f' / 2 := half_pos hp
  have hcmp : f' / 2 < f' := half_lt_self hp
  have hright : Tendsto (slope f a) (𝓝[>] a) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
  have hev : ∀ᶠ x in 𝓝[>] a, f' / 2 < slope f a x :=
    hright.eventually (eventually_gt_nhds hcmp)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hgap : 0 < b - a := sub_pos.mpr hab
  set δ : ℝ := min ε (b - a)
  have hδ : 0 < δ := lt_min hε hgap
  refine ⟨a + δ / 2, ?_, ?_⟩
  · constructor <;> linarith [min_le_right ε (b - a)]
  · have hdist : dist (a + δ / 2) a < ε := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith [min_le_left ε (b - a)]
    have hI : a + δ / 2 ∈ Ioi a := by
      rw [mem_Ioi]; linarith
    have hs : f' / 2 < slope f a (a + δ / 2) := hball hdist hI
    rw [slope_def_field] at hs
    have hden : 0 < a + δ / 2 - a := by linarith
    have hdiv : 0 < (f (a + δ / 2) - f a) / (a + δ / 2 - a) := lt_trans hhalf hs
    have hnum : 0 < f (a + δ / 2) - f a := by
      have hmul := mul_pos hdiv hden
      rwa [div_mul_cancel₀ _ hden.ne'] at hmul
    linarith

private theorem exists_gt_on_left {f : ℝ → ℝ} {f' a b : ℝ}
    (hf : HasDerivAt f f' b) (hn : f' < 0) (hab : a < b) :
    ∃ x ∈ Ioo a b, f b < f x := by
  have hhalf : f' / 2 < 0 := by linarith
  have hcmp : f' < f' / 2 := by linarith
  have hleft : Tendsto (slope f b) (𝓝[<] b) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1
  have hev : ∀ᶠ x in 𝓝[<] b, slope f b x < f' / 2 :=
    hleft.eventually (eventually_lt_nhds hcmp)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hgap : 0 < b - a := sub_pos.mpr hab
  set δ : ℝ := min ε (b - a)
  have hδ : 0 < δ := lt_min hε hgap
  refine ⟨b - δ / 2, ?_, ?_⟩
  · constructor <;> linarith [min_le_right ε (b - a)]
  · have hdist : dist (b - δ / 2) b < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [min_le_left ε (b - a)]
    have hI : b - δ / 2 ∈ Iio b := by
      rw [mem_Iio]; linarith
    have hs : slope f b (b - δ / 2) < f' / 2 := hball hdist hI
    rw [slope_def_field] at hs
    have hden : b - δ / 2 - b < 0 := by linarith
    have hdiv : (f (b - δ / 2) - f b) / (b - δ / 2 - b) < 0 := lt_trans hs hhalf
    have hnum : 0 < f (b - δ / 2) - f b := by
      have hmul := mul_pos_of_neg_of_neg hdiv hden
      rwa [div_mul_cancel₀ _ (ne_of_lt hden)] at hmul
    linarith

private theorem exists_lt_on_right {f : ℝ → ℝ} {f' a b : ℝ}
    (hf : HasDerivAt f f' a) (hn : f' < 0) (hab : a < b) :
    ∃ x ∈ Ioo a b, f x < f a := by
  obtain ⟨x, hx, hgt⟩ := exists_gt_on_right (f := fun t => -f t) (f' := -f')
    hf.neg (neg_pos.mpr hn) hab
  exact ⟨x, hx, by simpa using hgt⟩

private theorem exists_lt_on_left {f : ℝ → ℝ} {f' a b : ℝ}
    (hf : HasDerivAt f f' b) (hp : 0 < f') (hab : a < b) :
    ∃ x ∈ Ioo a b, f x < f b := by
  have hn : -f' < 0 := by linarith
  obtain ⟨x, hx, hgt⟩ := exists_gt_on_left (f := fun t => -f t) (f' := -f')
    hf.neg hn hab
  exact ⟨x, hx, by simpa using hgt⟩

private theorem deriv_same_sign_le {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hne : ∀ t ∈ Icc a b, f' t ≠ 0)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    0 < f' x * f' y := by
  by_contra hbad
  have hlt : f' x * f' y < 0 :=
    lt_of_le_of_ne (le_of_not_gt hbad) (mul_ne_zero (hne x hx) (hne y hy))
  have hxy' : x < y := by
    rcases hxy.eq_or_lt with rfl | h
    · exact absurd hlt (by nlinarith [sq_pos_of_ne_zero (hne x hx)])
    · exact h
  have hcont : ContinuousOn f (Icc x y) :=
    fun t ht => (hf t (Icc_subset_Icc hx.1 hy.2 ht)).continuousAt.continuousWithinAt
  by_cases hpos : 0 < f' x
  · have hyneg : f' y < 0 := by nlinarith
    obtain ⟨m, hm, hmax⟩ :=
      (isCompact_Icc : IsCompact (Icc x y)).exists_isMaxOn
        (nonempty_Icc.mpr hxy'.le) hcont
    have hnotx : m ≠ x := by
      intro hmxx
      obtain ⟨t, ht, htg⟩ := exists_gt_on_right (hf x hx) hpos hxy'
      have hle := (isMaxOn_iff.mp hmax) t ⟨ht.1.le, ht.2.le⟩
      have hgt : f m < f t := by simpa [hmxx] using htg
      exact not_le_of_gt hgt hle
    have hnoty : m ≠ y := by
      intro hmyy
      obtain ⟨t, ht, htg⟩ := exists_gt_on_left (hf y hy) hyneg hxy'
      have hle := (isMaxOn_iff.mp hmax) t ⟨ht.1.le, ht.2.le⟩
      have hgt : f m < f t := by simpa [hmyy] using htg
      exact not_le_of_gt hgt hle
    have hm_oo : m ∈ Ioo x y :=
      ⟨lt_of_le_of_ne hm.1 (Ne.symm hnotx), lt_of_le_of_ne hm.2 hnoty⟩
    have hloc : IsLocalMax f m :=
      hmax.isLocalMax (mem_interior_iff_mem_nhds.mp (by rwa [interior_Icc]))
    exact hne m (Icc_subset_Icc hx.1 hy.2 (Ioo_subset_Icc_self hm_oo))
      (hloc.hasDerivAt_eq_zero (hf m (Icc_subset_Icc hx.1 hy.2 (Ioo_subset_Icc_self hm_oo))))
  · have hxneg : f' x < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (hne x hx)
    have hypos : 0 < f' y := by nlinarith
    obtain ⟨m, hm, hmin⟩ :=
      (isCompact_Icc : IsCompact (Icc x y)).exists_isMinOn
        (nonempty_Icc.mpr hxy'.le) hcont
    have hnotx : m ≠ x := by
      intro hmxx
      obtain ⟨t, ht, htg⟩ := exists_lt_on_right (hf x hx) hxneg hxy'
      have hge := (isMinOn_iff.mp hmin) t ⟨ht.1.le, ht.2.le⟩
      have hlt : f t < f m := by simpa [hmxx] using htg
      exact not_le_of_gt hlt hge
    have hnoty : m ≠ y := by
      intro hmyy
      obtain ⟨t, ht, htg⟩ := exists_lt_on_left (hf y hy) hypos hxy'
      have hge := (isMinOn_iff.mp hmin) t ⟨ht.1.le, ht.2.le⟩
      have hlt : f t < f m := by simpa [hmyy] using htg
      exact not_le_of_gt hlt hge
    have hm_oo : m ∈ Ioo x y :=
      ⟨lt_of_le_of_ne hm.1 (Ne.symm hnotx), lt_of_le_of_ne hm.2 hnoty⟩
    have hloc : IsLocalMin f m :=
      hmin.isLocalMin (mem_interior_iff_mem_nhds.mp (by rwa [interior_Icc]))
    exact hne m (Icc_subset_Icc hx.1 hy.2 (Ioo_subset_Icc_self hm_oo))
      (hloc.hasDerivAt_eq_zero (hf m (Icc_subset_Icc hx.1 hy.2 (Ioo_subset_Icc_self hm_oo))))

/-- A derivative that never vanishes on a compact interval keeps a constant sign. -/
private theorem deriv_same_sign {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hne : ∀ t ∈ Icc a b, f' t ≠ 0)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    0 < f' x * f' y := by
  rcases le_total x y with hxy | hyx
  · exact deriv_same_sign_le hf hne hx hy hxy
  · have hswap := deriv_same_sign_le hf hne hy hx hyx
    linarith

private theorem append3_ord {k r : ℕ} (ω : Space k) (X : Space r) (z : ℝ) (j : Fin k) :
    (Fin.append (Fin.append ω X) (fun _ : Fin 1 => z))
      (Fin.castAdd 1 (Fin.castAdd r j)) = ω j := by
  rw [Fin.append_left, Fin.append_left]

private theorem append3_prof {k r : ℕ} (ω : Space k) (X : Space r) (z : ℝ) (j : Fin r) :
    (Fin.append (Fin.append ω X) (fun _ : Fin 1 => z))
      (Fin.castAdd 1 (Fin.natAdd k j)) = X j := by
  rw [Fin.append_left, Fin.append_right]

private theorem append3_last {k r : ℕ} (ω : Space k) (X : Space r) (z : ℝ) :
    (Fin.append (Fin.append ω X) (fun _ : Fin 1 => z))
      (Fin.natAdd (k + r) (0 : Fin 1)) = z := by
  rw [Fin.append_right]

private theorem factorAt_of_last_zero {k r : ℕ} {f : ComplexSpace (k + r + 1) → ℂ}
    {w : ComplexSpace (k + r + 1)} (h : w (Fin.last _) = 0) : factorAt f w = f w := by
  unfold factorAt
  rw [← h, mkArgC_eta]

/-- The parenthesis `a/T + b A F` keeps the sign of `b A` and stays at least
`bmin |A| / 2` when the weight is at least `Cw` and the factor is within `1/4` of `1`. -/
private theorem fast_paren_lower (F : TerminalAnalyticFrame) {T A₀ Fv aP bP : ℝ}
    (hT : 0 < T) (hA : A₀ ≠ 0) (hF : |Fv - 1| < 1 / 4) (ha : |aP| ≤ frameAmax F)
    (hw : frameCw F ≤ |A₀| * T) (hb : frameBmin F ≤ |bP|) (hb0 : bP ≠ 0) :
    (if 0 < bP * A₀ then (1 : ℝ) else -1) * (aP / T + bP * A₀ * Fv) =
        |aP / T + bP * A₀ * Fv| ∧
      frameBmin F / 2 * |A₀| ≤ |aP / T + bP * A₀ * Fv| := by
  have hB := frameBmin_pos F
  have hC := frameCw_pos F
  have hAabs : 0 < |A₀| := abs_pos.mpr hA
  have hFv : 3 / 4 < Fv := by
    rcases abs_lt.mp hF with ⟨hl, hr⟩
    linarith
  have hFv0 : 0 < Fv := by linarith
  have hBAF : (3 / 4) * frameBmin F * |A₀| < |bP| * |A₀| * Fv := by
    have hpos : 0 < |bP| * |A₀| := mul_pos (abs_pos.mpr hb0) hAabs
    calc
      (3 / 4) * frameBmin F * |A₀| ≤ (3 / 4) * |bP| * |A₀| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hb (by norm_num)) hAabs.le
      _ = (|bP| * |A₀|) * (3 / 4) := by ring
      _ < (|bP| * |A₀|) * Fv := mul_lt_mul_of_pos_left hFv hpos
      _ = |bP| * |A₀| * Fv := by ring
  have hBAFabs : |bP * A₀ * Fv| = |bP| * |A₀| * Fv := by
    rw [abs_mul, abs_mul, abs_of_pos hFv0]
  have hratio : frameAmax F / frameCw F < frameBmin F / 8 := by
    rw [div_lt_div_iff₀ hC (by norm_num : (0 : ℝ) < 8)]
    have hId : frameBmin F * frameCw F = 8 * frameAmax F + frameBmin F := by
      unfold frameCw
      field_simp [hB.ne']
    linarith
  have h1T : 1 / T ≤ |A₀| / frameCw F := by
    rw [div_le_div_iff₀ hT hC]
    simpa [mul_comm] using hw
  have hsmall : |aP / T| < frameBmin F / 8 * |A₀| := by
    calc
      |aP / T| = |aP| / T := by rw [abs_div, abs_of_pos hT]
      _ ≤ frameAmax F / T := div_le_div_of_nonneg_right ha hT.le
      _ = frameAmax F * (1 / T) := by ring
      _ ≤ frameAmax F * (|A₀| / frameCw F) :=
        mul_le_mul_of_nonneg_left h1T (frameAmax_nonneg F)
      _ = (frameAmax F / frameCw F) * |A₀| := by ring
      _ < (frameBmin F / 8) * |A₀| := mul_lt_mul_of_pos_right hratio hAabs
  have htri : |bP * A₀ * Fv| - |aP / T| ≤ |aP / T + bP * A₀ * Fv| := by
    have h := abs_add_le (aP / T + bP * A₀ * Fv) (-(aP / T))
    have h' : |bP * A₀ * Fv| ≤ |aP / T + bP * A₀ * Fv| + |aP / T| := by
      simpa [abs_neg, sub_eq_add_neg] using h
    linarith
  have hlow : frameBmin F / 2 * |A₀| ≤ |aP / T + bP * A₀ * Fv| := by
    have hgt : frameBmin F / 2 * |A₀| < |bP * A₀ * Fv| - |aP / T| := by
      have hleft : (3 / 4) * frameBmin F * |A₀| < |bP * A₀ * Fv| := by
        rw [hBAFabs]; exact hBAF
      have hhalf : frameBmin F / 2 * |A₀| <
          (3 / 4) * frameBmin F * |A₀| - frameBmin F / 8 * |A₀| := by
        nlinarith [hB, hAabs]
      linarith
    linarith
  have habslt : |aP / T| < |bP * A₀ * Fv| := by
    calc
      |aP / T| < frameBmin F / 8 * |A₀| := hsmall
      _ ≤ (3 / 4) * frameBmin F * |A₀| := by
        apply mul_le_mul_of_nonneg_right _ hAabs.le
        nlinarith [hB.le]
      _ < |bP * A₀ * Fv| := by rw [hBAFabs]; exact hBAF
  refine ⟨?_, hlow⟩
  by_cases hp : 0 < bP * A₀
  · have hBAFpos : 0 < bP * A₀ * Fv := mul_pos hp hFv0
    have hparen : 0 < aP / T + bP * A₀ * Fv := by
      rcases abs_lt.mp habslt with ⟨hl, _⟩
      rw [abs_of_pos hBAFpos] at hl
      linarith
    simp [hp, abs_of_pos hparen]
  · have hlt : bP * A₀ < 0 := lt_of_le_of_ne (le_of_not_gt hp) (mul_ne_zero hb0 hA)
    have hBAFneg : bP * A₀ * Fv < 0 := mul_neg_of_neg_of_pos hlt hFv0
    have hparen : aP / T + bP * A₀ * Fv < 0 := by
      rcases abs_lt.mp habslt with ⟨_, hr⟩
      rw [abs_of_neg hBAFneg] at hr
      linarith
    simp [hp, abs_of_neg hparen]

private theorem hasDerivAt_abs_pathProf
    {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusData P ε) (hc : N.clockPower = 1) (hm : N.statePower = 1)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {s : ℝ}
    (hV : V.DegreeLE d) (hsol : HasDerivAt curve (V.toFun (curve s)) s)
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region)
    (j : Fin N.profiles.count) :
    HasDerivAt (fun t => |pathProf N V curve t j|)
      (|pathProf N V curve s j| *
        ((N.profiles.clockPower j : ℝ) *
            (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
              (chartAlong P V curve s).1) +
          (N.profiles.statePower j : ℝ) *
            N.amplitude (A.parameter V) *
            N.factor.value (A.parameter V) (pathProf N V curve s) 0 *
            P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s)))))
      s := by
  set T : ℝ → ℝ := fun t => (chartAlong P V curve t).1
  set u : ℝ → ℝ := fun t => (chartAlong P V curve t).2
  set aP : ℝ := (N.profiles.clockPower j : ℝ)
  set bP : ℝ := (N.profiles.statePower j : ℝ)
  set χ : ℝ := N.profiles.coefficient j (A.parameter V)
  set A₀ : ℝ := N.amplitude (A.parameter V)
  set Fv : ℝ := N.factor.value (A.parameter V) (pathProf N V curve s) 0
  set τ' : ℝ := P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s)))
  set L : ℝ → ℝ := fun t => aP * Real.log (T t) + bP * Real.log (u t)
  obtain ⟨hτd, hud⟩ := chartAlong_hasDerivAt P V hV curve s hsol hs
  have hτd' : HasDerivAt T τ' s := by simpa [T, τ'] using hτd
  have hud' : HasDerivAt u
      (fderiv ℝ (fun w : Plane => (P.coordinate (Fin.append (A.parameter V)
        (planeCoordinates w))).2) (curve s) (V.toFun (curve s))) s := by
    simpa [u] using hud
  have hTpos : 0 < T s := by
    simpa [T, chartAlong] using P.positive_clock _ hs
  have hupos : 0 < u s := by
    simpa [u, chartAlong] using N.positive_state _ hs
  have hlogT : HasDerivAt (fun t => Real.log (T t)) (τ' / T s) s := hτd'.log hTpos.ne'
  have hlogu : HasDerivAt (fun t => Real.log (u t)) (A₀ * Fv * τ') s := by
    have hd := (log_power_dynamics N hc hm V hV curve s hsol hs).2
    simpa [u, stateAt, clockAt, chartAlong, pathProf, A₀, Fv, τ'] using hd
  have hL : HasDerivAt L (aP * (τ' / T s) + bP * (A₀ * Fv * τ')) s :=
    (hlogT.const_mul aP).add (hlogu.const_mul bP)
  have habs := hL.exp.const_mul |χ|
  have hTev : ∀ᶠ t in 𝓝 s, 0 < T t :=
    hτd'.continuousAt.eventually (eventually_gt_nhds hTpos)
  have huev : ∀ᶠ t in 𝓝 s, 0 < u t :=
    hud'.continuousAt.eventually (eventually_gt_nhds hupos)
  have heq : (fun t => |pathProf N V curve t j|) =ᶠ[𝓝 s] fun t => |χ| * Real.exp (L t) := by
    filter_upwards [hTev, huev] with t hTt hut
    have hv := profiles_value_eq_exp N.profiles (A.parameter V) (T t) (u t) hTt hut j
    simp only [pathProf, T, u]
    rw [hv]
    dsimp [χ, L, aP, bP]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (habs.congr_of_eventuallyEq heq).congr_deriv ?_
  have hv := profiles_value_eq_exp N.profiles (A.parameter V) (T s) (u s) hTpos hupos j
  simp only [pathProf, T, u, hv, χ, L, aP, bP, Fv, A₀, τ',
    abs_mul, abs_of_pos (Real.exp_pos _)]
  ring

private theorem wAt_pos_of_region
    {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
    {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
    (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) {V : PolynomialVectorField} {curve : ℝ → Plane} {s : ℝ}
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region)
    (hbox : argAt N V curve s ∈ baseBoxC (complexify ω₀) ρ₁) :
    0 < Rd.wAt V curve s := by
  have hρ : 0 < ρ₁ := lt_of_le_of_lt (norm_nonneg _) hbox.2
  have hzero := zeroProfA_mem hρ hbox
  have hAne : N.amplitude (A.parameter V) ≠ 0 := by
    simpa [append_castAdd_param] using N.amplitude_nonzero _ hs
  have hAabs : 0 < |N.amplitude (A.parameter V)| := abs_pos.mpr hAne
  have hT : 0 < (chartAlong P V curve s).1 := P.positive_clock _ hs
  have hpot : 0 < (Rd.pot (zeroProfA (argAt N V curve s))).re := by
    have hbase := Rd.base_eq (argAt N V curve s) hbox
    have hbnd := Rd.diag_near (zeroProfA (argAt N V curve s)) hzero
    have habs : |(Rd.pot (zeroProfA (argAt N V curve s))).re - 1| ≤ 1 / 2 := by
      rw [hbase]
      calc
        |(diagInput N.factor.field.value N.profiles.statePower
            (zeroProfA (argAt N V curve s))).re - 1|
            = |(diagInput N.factor.field.value N.profiles.statePower
                (zeroProfA (argAt N V curve s)) - 1).re| := by simp
        _ ≤ ‖diagInput N.factor.field.value N.profiles.statePower
              (zeroProfA (argAt N V curve s)) - 1‖ := Complex.abs_re_le_norm _
        _ ≤ 1 / 2 := hbnd
    rcases abs_le.mp habs with ⟨hl, _⟩
    linarith
  have hshift : 0 < (Rd.shift (argAt N V curve s)).re := by
    have hbnd := Rd.shift_near (argAt N V curve s) hbox
    have habs : |(Rd.shift (argAt N V curve s)).re - 1| ≤ 1 / 2 := by
      calc
        |(Rd.shift (argAt N V curve s)).re - 1|
            = |(Rd.shift (argAt N V curve s) - 1).re| := by simp
        _ ≤ ‖Rd.shift (argAt N V curve s) - 1‖ := Complex.abs_re_le_norm _
        _ ≤ 1 / 2 := hbnd
    rcases abs_le.mp habs with ⟨hl, _⟩
    linarith
  dsimp [AnnularResidual.wAt]
  exact mul_pos (mul_pos (mul_pos hAabs hT) hpot) hshift

set_option maxHeartbeats 2000000 in
private theorem factor_gap_le (F : TerminalAnalyticFrame) {d a : ℕ}
    {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusData P ε) (hfit : N.FitsFrame F) (hε : ε ≤ frameEta0 F)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ)
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) :
    |factorRe N V curve s - diagRe N V curve s| ≤ frameL F * fastMass N V curve s := by
  let k := N.factor.ordinaryCount
  let r := N.profiles.count
  let p : Space a := A.parameter V
  let prof : Space r := pathProf N V curve s
  let b : Fin r → ℚ := N.profiles.statePower
  let ω : Space k := N.factor.ordinary p
  let R : ℝ := N.factor.radius
  let argR : Space (k + r + 1) := N.factor.arguments p prof 0
  let profMask : Space r := fun j => if b j = 0 then prof j else 0
  let argM : Space (k + r + 1) := N.factor.arguments p profMask 0
  let cellReal : Space (k + r + 1) :=
    Fin.append (Fin.append ω (0 : Space r)) (fun _ : Fin 1 => (0 : ℝ))
  set w : ComplexSpace (k + r + 1) := argAt N V curve s
  set w0 : ComplexSpace (k + r + 1) := pureMask b w
  set c : ComplexSpace (k + r + 1) := cellCenter (r := r) ω
  have hRpos : 0 < R := N.factor.radius_positive
  have hroom : F.room ≤ R := hfit.2.1.2.2
  have hBound : N.factor.field.bound ≤ F.analyticBound := hfit.2.1.2.1
  have hw : w = complexify argR := by
    simp only [w, argAt, annArgC, argR, p, prof, pathProf, chartAlong]
    rfl
  have hlastIdx : (Fin.last (k + r) : Fin (k + r + 1)) = Fin.natAdd (k + r) (0 : Fin 1) := rfl
  have hlast : w (Fin.last _) = 0 := by
    rw [hw, hlastIdx]
    change (argR (Fin.natAdd (k + r) (0 : Fin 1)) : ℂ) = 0
    have harg : argR = Fin.append (Fin.append ω prof) (fun _ : Fin 1 => (0 : ℝ)) := rfl
    rw [harg, append3_last]
    simp
  have hlast0 : w0 (Fin.last _) = 0 := by
    rw [show w0 = pureMask b w from rfl, lastA_pureMask]
    exact hlast
  have hweq : factorAt N.factor.field.value w = N.factor.field.value w :=
    factorAt_of_last_zero hlast
  have hw0eq : factorAt N.factor.field.value w0 = N.factor.field.value w0 :=
    factorAt_of_last_zero hlast0
  have hfactor : factorRe N V curve s = (N.factor.field.value w).re := by
    simp only [factorRe]
    rw [show argAt N V curve s = w from rfl, hweq]
  have hdiag : diagRe N V curve s = (N.factor.field.value w0).re := by
    simp only [diagRe, diagInput]
    rw [show argAt N V curve s = w from rfl, show pureMask b w = w0 from rfl, hw0eq]
  have hball : complexify argR ∈ ball c R := by
    have hb := (N.bounds _ hs).2.1
    simpa [argR, prof, p, pathProf, chartAlong, c, ω, R, append_castAdd_param] using hb
  have hwc : ‖w - c‖ < R := by
    rw [hw]
    simpa [mem_ball, dist_eq_norm] using hball
  have hXlt : ∀ j, |prof j| < R := by
    intro j
    have hXe : |prof j| < ε := by
      have h := (N.bounds _ hs).1 j
      rw [append_castAdd_param] at h
      simpa [prof, pathProf, chartAlong] using h
    have hη : ε ≤ F.room / 4 := le_trans hε (min_le_right _ _)
    have hεR : ε ≤ R / 4 := by
      exact le_trans hη (div_le_div_of_nonneg_right hroom (by norm_num))
    have hquarter : R / 4 ≤ R := by nlinarith [hRpos.le]
    exact lt_of_lt_of_le hXe (le_trans hεR hquarter)
  have hmask : w0 = complexify argM := by
    have hOrd : argOrdC w = complexify ω := by
      rw [hw]
      funext i
      change (argR (Fin.castAdd 1 (Fin.castAdd r i)) : ℂ) = (ω i : ℂ)
      have harg : argR = Fin.append (Fin.append ω prof) (fun _ : Fin 1 => (0 : ℝ)) := rfl
      rw [harg, append3_ord]
    have hProf : argProfC w = complexify prof := by
      rw [hw]
      funext j
      change (argR (Fin.castAdd 1 (Fin.natAdd k j)) : ℂ) = (prof j : ℂ)
      have harg : argR = Fin.append (Fin.append ω prof) (fun _ : Fin 1 => (0 : ℝ)) := rfl
      rw [harg, append3_prof]
    have hmaskProf : maskProf b (complexify prof) = complexify profMask := by
      funext j
      by_cases hj : b j = 0
      · simp [maskProf, profMask, complexify, hj]
      · simp [maskProf, profMask, complexify, hj]
    rw [show w0 = pureMask b w from rfl, pureMask_eq, hOrd, hProf, hlast, hmaskProf]
    have hM : argM = mkArg ω profMask 0 := rfl
    rw [hM]
    funext i
    refine Fin.addCases (fun m => ?_) (fun n => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) m <;>
        simp [mkArg, mkArgC, complexify]
    · simp [mkArg, mkArgC, complexify]
  have hcoord_le : ∀ i, ‖(argR - argM) i‖ ≤ ‖(argR - cellReal) i‖ := by
    intro i
    refine Fin.addCases (fun m => ?_) (fun n => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) m
      · have harg : argR = Fin.append (Fin.append ω prof) (fun _ : Fin 1 => (0 : ℝ)) := rfl
        have hM : argM = Fin.append (Fin.append ω profMask) (fun _ : Fin 1 => (0 : ℝ)) := rfl
        have hcR : cellReal = Fin.append (Fin.append ω (0 : Space r)) (fun _ : Fin 1 => (0 : ℝ)) := rfl
        simp [harg, hM, hcR, Pi.sub_apply, append3_ord]
      · have harg : argR = Fin.append (Fin.append ω prof) (fun _ : Fin 1 => (0 : ℝ)) := rfl
        have hM : argM = Fin.append (Fin.append ω profMask) (fun _ : Fin 1 => (0 : ℝ)) := rfl
        have hcR : cellReal = Fin.append (Fin.append ω (0 : Space r)) (fun _ : Fin 1 => (0 : ℝ)) := rfl
        by_cases hj : b j = 0
        · simp [harg, hM, hcR, Pi.sub_apply, append3_prof, profMask, hj, abs_nonneg]
        · simp [harg, hM, hcR, Pi.sub_apply, append3_prof, profMask, hj]
    · have hn : n = 0 := Subsingleton.elim _ _
      subst hn
      have harg : argR = Fin.append (Fin.append ω prof) (fun _ : Fin 1 => (0 : ℝ)) := rfl
      have hM : argM = Fin.append (Fin.append ω profMask) (fun _ : Fin 1 => (0 : ℝ)) := rfl
      have hcR : cellReal = Fin.append (Fin.append ω (0 : Space r)) (fun _ : Fin 1 => (0 : ℝ)) := rfl
      simp [harg, hM, hcR, Pi.sub_apply, hlastIdx, append3_last]
  have hdiff_le : ‖argR - argM‖ ≤ ‖argR - cellReal‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    exact (hcoord_le i).trans (norm_le_pi_norm (argR - cellReal) i)
  have hwdiff : ‖w - w0‖ = ‖argR - argM‖ := by
    have hsub : w - w0 = complexify (argR - argM) := by
      ext i
      simp [hw, hmask, complexify, Pi.sub_apply]
    rw [hsub, norm_complexify]
  have hcell : ‖w - c‖ = ‖argR - cellReal‖ := by
    have hcdef : c = complexify cellReal := rfl
    have hsub : w - c = complexify (argR - cellReal) := by
      ext i
      simp [hw, hcdef, complexify, Pi.sub_apply]
    rw [hsub, norm_complexify]
  set δ : ℝ := ‖w - w0‖
  have hδle : δ ≤ ‖w - c‖ := by
    rw [hwdiff, hcell]
    exact hdiff_le
  have hδR : δ < R := lt_of_le_of_lt hδle hwc
  have hfm0 : 0 ≤ fastMass N V curve s := by
    unfold fastMass
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hfast_le (j : Fin r) (hj : b j ≠ 0) : |prof j| ≤ δ := by
    have hle := norm_le_pi_norm (w - w0) (Fin.castAdd 1 (Fin.natAdd k j))
    have hcoord : (w - w0) (Fin.castAdd 1 (Fin.natAdd k j)) = (prof j : ℂ) := by
      have hwj : w (Fin.castAdd 1 (Fin.natAdd k j)) = (prof j : ℂ) := by
        rw [hw]
        change (argR (Fin.castAdd 1 (Fin.natAdd k j)) : ℂ) = _
        have harg : argR = Fin.append (Fin.append ω prof) (fun _ : Fin 1 => (0 : ℝ)) := rfl
        rw [harg, append3_prof]
      have hw0j : w0 (Fin.castAdd 1 (Fin.natAdd k j)) = 0 := by
        rw [hmask]
        change (argM (Fin.castAdd 1 (Fin.natAdd k j)) : ℂ) = 0
        have hM : argM = Fin.append (Fin.append ω profMask) (fun _ : Fin 1 => (0 : ℝ)) := rfl
        rw [hM, append3_prof]
        simp [profMask, hj]
      simp [Pi.sub_apply, hwj, hw0j]
    rw [hcoord, Complex.norm_real] at hle
    simpa [δ] using hle
  have hδfm : δ ≤ fastMass N V curve s := by
    rw [hwdiff, pi_norm_le_iff_of_nonneg hfm0]
    intro i
    refine Fin.addCases (fun m => ?_) (fun n => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) m
      · have harg : argR = Fin.append (Fin.append ω prof) (fun _ : Fin 1 => (0 : ℝ)) := rfl
        have hM : argM = Fin.append (Fin.append ω profMask) (fun _ : Fin 1 => (0 : ℝ)) := rfl
        have hz : ‖(argR - argM) (Fin.castAdd 1 (Fin.castAdd r j))‖ = 0 := by
          simp [harg, hM, Pi.sub_apply, append3_ord, Real.norm_eq_abs]
        rw [hz]; exact hfm0
      · by_cases hj : b j = 0
        · have harg : argR = Fin.append (Fin.append ω prof) (fun _ : Fin 1 => (0 : ℝ)) := rfl
          have hM : argM = Fin.append (Fin.append ω profMask) (fun _ : Fin 1 => (0 : ℝ)) := rfl
          have hz : ‖(argR - argM) (Fin.castAdd 1 (Fin.natAdd k j))‖ = 0 := by
            simp [harg, hM, Pi.sub_apply, append3_prof, profMask, hj, Real.norm_eq_abs]
          rw [hz]; exact hfm0
        · have harg : argR = Fin.append (Fin.append ω prof) (fun _ : Fin 1 => (0 : ℝ)) := rfl
          have hM : argM = Fin.append (Fin.append ω profMask) (fun _ : Fin 1 => (0 : ℝ)) := rfl
          have hcoord : ‖(argR - argM) (Fin.castAdd 1 (Fin.natAdd k j))‖ = |prof j| := by
            simp [harg, hM, Pi.sub_apply, append3_prof, profMask, hj, Real.norm_eq_abs]
          rw [hcoord]
          unfold fastMass
          rw [show |prof j| = |pathProf N V curve s j| from rfl]
          have hj' : N.profiles.statePower j ≠ 0 := by simpa [b] using hj
          have hmem : |pathProf N V curve s j| =
              (if N.profiles.statePower j ≠ 0 then |pathProf N V curve s j| else 0) := by
            simp [hj']
          rw [hmem]
          refine Finset.single_le_sum
            (f := fun i => if N.profiles.statePower i ≠ 0 then |pathProf N V curve s i| else 0)
            (fun _ _ => ?_) (Finset.mem_univ j)
          split_ifs <;> positivity
    · have hn : n = 0 := Subsingleton.elim _ _
      subst hn
      have harg : argR = Fin.append (Fin.append ω prof) (fun _ : Fin 1 => (0 : ℝ)) := rfl
      have hM : argM = Fin.append (Fin.append ω profMask) (fun _ : Fin 1 => (0 : ℝ)) := rfl
      have hz : ‖(argR - argM) (Fin.natAdd (k + r) (0 : Fin 1))‖ = 0 := by
        simp [harg, hM, Pi.sub_apply, append3_last, Real.norm_eq_abs]
      rw [hz]; exact hfm0
  have hre_le : |factorRe N V curve s - diagRe N V curve s| ≤
      ‖N.factor.field.value w - N.factor.field.value w0‖ := by
    rw [hfactor, hdiag]
    calc
      |(N.factor.field.value w).re - (N.factor.field.value w0).re|
          = |(N.factor.field.value w - N.factor.field.value w0).re| := by simp
      _ ≤ ‖N.factor.field.value w - N.factor.field.value w0‖ := Complex.abs_re_le_norm _
  by_cases hδ0 : δ = 0
  · have hwzero : w - w0 = 0 := by
      apply norm_eq_zero.mp
      simpa [δ] using hδ0
    have hww : w = w0 := sub_eq_zero.mp hwzero
    have h0 : |factorRe N V curve s - diagRe N V curve s| = 0 := by
      rw [hfactor, hdiag, hww, sub_self, abs_zero]
    rw [h0]
    exact mul_nonneg (frameL_pos F).le hfm0
  · have hδpos : 0 < δ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hδ0)
    have hdomBall : ball c (2 * R) ⊆ N.factor.field.domain := by
      simpa [c, ω, R, append_castAdd_param] using N.room _ hs
    have hline (μ : ℂ) (hμ : ‖μ‖ < R / δ) :
        w0 + μ • (w - w0) ∈ ball c (2 * R) := by
      rw [mem_ball, dist_eq_norm]
      have hlt : ‖w0 + μ • (w - w0) - c‖ < R := by
        rw [pi_norm_lt_iff hRpos]
        intro i
        refine Fin.addCases (fun m => ?_) (fun n => ?_) i
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) m
          · have hval : (w0 + μ • (w - w0) - c) (Fin.castAdd 1 (Fin.castAdd r j)) = 0 := by
              have hωw : w (Fin.castAdd 1 (Fin.castAdd r j)) = (ω j : ℂ) := by
                rw [hw]
                change (argR _ : ℂ) = _
                have harg : argR = Fin.append (Fin.append ω prof) (fun _ : Fin 1 => (0 : ℝ)) := rfl
                rw [harg, append3_ord]
              have hω0 : w0 (Fin.castAdd 1 (Fin.castAdd r j)) = (ω j : ℂ) := by
                rw [hmask]
                change (argM _ : ℂ) = _
                have hM : argM = Fin.append (Fin.append ω profMask) (fun _ : Fin 1 => (0 : ℝ)) := rfl
                rw [hM, append3_ord]
              have hωc : c (Fin.castAdd 1 (Fin.castAdd r j)) = (ω j : ℂ) := by
                have hcdef : c = complexify cellReal := rfl
                rw [hcdef]
                change (cellReal _ : ℂ) = _
                have hcR : cellReal =
                    Fin.append (Fin.append ω (0 : Space r)) (fun _ : Fin 1 => (0 : ℝ)) := rfl
                rw [hcR, append3_ord]
              simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, hωw, hω0, hωc]
            simp [hval, hRpos]
          · by_cases hj : b j = 0
            · have hval : (w0 + μ • (w - w0) - c)
                  (Fin.castAdd 1 (Fin.natAdd k j)) = (prof j : ℂ) := by
                have hwj : w (Fin.castAdd 1 (Fin.natAdd k j)) = (prof j : ℂ) := by
                  rw [hw]
                  change (argR _ : ℂ) = _
                  have harg : argR =
                      Fin.append (Fin.append ω prof) (fun _ : Fin 1 => (0 : ℝ)) := rfl
                  rw [harg, append3_prof]
                have hw0j : w0 (Fin.castAdd 1 (Fin.natAdd k j)) = (prof j : ℂ) := by
                  rw [hmask]
                  change (argM _ : ℂ) = _
                  have hM : argM =
                      Fin.append (Fin.append ω profMask) (fun _ : Fin 1 => (0 : ℝ)) := rfl
                  rw [hM, append3_prof]
                  simp [profMask, hj]
                have hcj : c (Fin.castAdd 1 (Fin.natAdd k j)) = 0 := by
                  have hcdef : c = complexify cellReal := rfl
                  rw [hcdef]
                  change (cellReal _ : ℂ) = 0
                  have hcR : cellReal =
                      Fin.append (Fin.append ω (0 : Space r)) (fun _ : Fin 1 => (0 : ℝ)) := rfl
                  rw [hcR, append3_prof]
                  simp
                simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, hwj, hw0j, hcj]
              rw [hval, Complex.norm_real]
              exact hXlt j
            · have hval : (w0 + μ • (w - w0) - c)
                  (Fin.castAdd 1 (Fin.natAdd k j)) = μ * (prof j : ℂ) := by
                have hwj : w (Fin.castAdd 1 (Fin.natAdd k j)) = (prof j : ℂ) := by
                  rw [hw]
                  change (argR _ : ℂ) = _
                  have harg : argR =
                      Fin.append (Fin.append ω prof) (fun _ : Fin 1 => (0 : ℝ)) := rfl
                  rw [harg, append3_prof]
                have hw0j : w0 (Fin.castAdd 1 (Fin.natAdd k j)) = 0 := by
                  rw [hmask]
                  change (argM _ : ℂ) = 0
                  have hM : argM =
                      Fin.append (Fin.append ω profMask) (fun _ : Fin 1 => (0 : ℝ)) := rfl
                  rw [hM, append3_prof]
                  simp [profMask, hj]
                have hcj : c (Fin.castAdd 1 (Fin.natAdd k j)) = 0 := by
                  have hcdef : c = complexify cellReal := rfl
                  rw [hcdef]
                  change (cellReal _ : ℂ) = 0
                  have hcR : cellReal =
                      Fin.append (Fin.append ω (0 : Space r)) (fun _ : Fin 1 => (0 : ℝ)) := rfl
                  rw [hcR, append3_prof]
                  simp
                simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, hwj, hw0j, hcj]
              rw [hval, norm_mul, Complex.norm_real]
              have hmul : ‖μ‖ * |prof j| ≤ ‖μ‖ * δ :=
                mul_le_mul_of_nonneg_left (hfast_le j hj) (norm_nonneg _)
              have hδμ : ‖μ‖ * δ < R := by
                have hcmp : ‖μ‖ * δ < (R / δ) * δ := mul_lt_mul_of_pos_right hμ hδpos
                rwa [div_mul_cancel₀ _ hδpos.ne'] at hcmp
              exact lt_of_le_of_lt hmul hδμ
        · have hn : n = 0 := Subsingleton.elim _ _
          subst hn
          have hval : (w0 + μ • (w - w0) - c) (Fin.natAdd (k + r) (0 : Fin 1)) = 0 := by
            have hwj : w (Fin.natAdd (k + r) (0 : Fin 1)) = 0 := by
              rw [hlastIdx] at hlast
              simpa using hlast
            have hw0j : w0 (Fin.natAdd (k + r) (0 : Fin 1)) = 0 := by
              rw [hlastIdx] at hlast0
              simpa using hlast0
            have hcj : c (Fin.natAdd (k + r) (0 : Fin 1)) = 0 := by
              have hcdef : c = complexify cellReal := rfl
              rw [hcdef]
              change (cellReal _ : ℂ) = 0
              have hcR : cellReal =
                  Fin.append (Fin.append ω (0 : Space r)) (fun _ : Fin 1 => (0 : ℝ)) := rfl
              rw [hcR, append3_last]
              simp
            simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, hwj, hw0j, hcj]
          simp [hval, hRpos]
      exact lt_of_lt_of_le hlt (by nlinarith [hRpos.le])
    have hμ1 : ‖(1 : ℂ)‖ < R / δ := by
      rw [norm_one, lt_div_iff₀ hδpos]
      simpa using hδR
    have hsch := schwarz_line N.factor.field.value N.factor.field.domain
      N.factor.field.analytic w0 (w - w0) (R / δ) (2 * N.factor.field.bound)
      (fun μ hμ => hdomBall (hline μ hμ))
      (fun μ hμ => by
        have hz := hdomBall (hline μ hμ)
        have hw0d : w0 ∈ N.factor.field.domain := by
          have hw0ball : w0 ∈ ball c R := by
            rw [mem_ball, dist_eq_norm]
            calc
              ‖w0 - c‖ ≤ ‖w - c‖ := by
                have hsub0 : ‖w0 - c‖ ≤ ‖w - c‖ := by
                  have hcoord : ∀ i, ‖(argM - cellReal) i‖ ≤ ‖(argR - cellReal) i‖ := by
                    intro i
                    refine Fin.addCases (fun m => ?_) (fun n => ?_) i
                    · refine Fin.addCases (fun j => ?_) (fun j => ?_) m
                      · have hM : argM =
                            Fin.append (Fin.append ω profMask) (fun _ : Fin 1 => (0 : ℝ)) := rfl
                        have hcR : cellReal =
                            Fin.append (Fin.append ω (0 : Space r))
                              (fun _ : Fin 1 => (0 : ℝ)) := rfl
                        have harg : argR =
                            Fin.append (Fin.append ω prof) (fun _ : Fin 1 => (0 : ℝ)) := rfl
                        simp [hM, hcR, harg, Pi.sub_apply, append3_ord]
                      · have hM : argM =
                            Fin.append (Fin.append ω profMask) (fun _ : Fin 1 => (0 : ℝ)) := rfl
                        have hcR : cellReal =
                            Fin.append (Fin.append ω (0 : Space r))
                              (fun _ : Fin 1 => (0 : ℝ)) := rfl
                        have harg : argR =
                            Fin.append (Fin.append ω prof) (fun _ : Fin 1 => (0 : ℝ)) := rfl
                        by_cases hj : b j = 0
                        · simp [hM, hcR, harg, Pi.sub_apply, append3_prof, profMask, hj,
                            abs_nonneg]
                        · simp [hM, hcR, harg, Pi.sub_apply, append3_prof, profMask, hj, abs_nonneg]
                    · have hn : n = 0 := Subsingleton.elim _ _
                      subst hn
                      have hM : argM =
                          Fin.append (Fin.append ω profMask) (fun _ : Fin 1 => (0 : ℝ)) := rfl
                      have hcR : cellReal =
                          Fin.append (Fin.append ω (0 : Space r)) (fun _ : Fin 1 => (0 : ℝ)) := rfl
                      have harg : argR =
                          Fin.append (Fin.append ω prof) (fun _ : Fin 1 => (0 : ℝ)) := rfl
                      simp [hM, hcR, harg, Pi.sub_apply, append3_last]
                  have hpi : ‖argM - cellReal‖ ≤ ‖argR - cellReal‖ := by
                    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
                    intro i
                    exact (hcoord i).trans (norm_le_pi_norm (argR - cellReal) i)
                  have h0 : ‖w0 - c‖ = ‖argM - cellReal‖ := by
                    have hcdef : c = complexify cellReal := rfl
                    have hsub : w0 - c = complexify (argM - cellReal) := by
                      ext i
                      simp [hmask, hcdef, complexify, Pi.sub_apply]
                    rw [hsub, norm_complexify]
                  rw [h0, hcell]
                  exact hpi
                exact hsub0
              _ < R := hwc
          exact hdomBall (ball_subset_ball (by nlinarith [hRpos.le]) hw0ball)
        calc
          ‖N.factor.field.value (w0 + μ • (w - w0)) - N.factor.field.value w0‖
              ≤ ‖N.factor.field.value (w0 + μ • (w - w0))‖ + ‖N.factor.field.value w0‖ :=
                norm_sub_le _ _
          _ ≤ N.factor.field.bound + N.factor.field.bound :=
                add_le_add (N.factor.field.bounded _ hz) (N.factor.field.bounded _ hw0d)
          _ = 2 * N.factor.field.bound := by ring)
      (1 : ℂ) hμ1
    have hpt : w0 + (1 : ℂ) • (w - w0) = w := by
      simp [one_smul, add_sub_cancel]
    have hschW : ‖N.factor.field.value w - N.factor.field.value w0‖ ≤
        (2 * N.factor.field.bound) / (R / δ) * ‖(1 : ℂ)‖ := by
      simpa [hpt] using hsch
    have hlip : 2 * N.factor.field.bound * δ / R ≤ frameL F * δ := by
      have h1 : 2 * N.factor.field.bound / R ≤ 2 * F.analyticBound / R := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBound (by norm_num)) hRpos.le
      have h2 : 2 * F.analyticBound / R ≤ 2 * F.analyticBound / F.room := by
        exact div_le_div_of_nonneg_left
          (mul_nonneg (by norm_num) F.analyticBound_positive.le) F.room_positive hroom
      have h3 : 2 * F.analyticBound / F.room ≤ frameL F := by
        unfold frameL
        exact div_le_div_of_nonneg_right (by nlinarith [F.analyticBound_positive.le]) F.room_positive.le
      have hcoef : 2 * N.factor.field.bound / R ≤ frameL F := h1.trans (h2.trans h3)
      calc
        2 * N.factor.field.bound * δ / R = (2 * N.factor.field.bound / R) * δ := by ring
        _ ≤ frameL F * δ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    calc
      |factorRe N V curve s - diagRe N V curve s|
          ≤ ‖N.factor.field.value w - N.factor.field.value w0‖ := hre_le
      _ ≤ (2 * N.factor.field.bound) / (R / δ) * ‖(1 : ℂ)‖ := hschW
      _ = 2 * N.factor.field.bound * δ / R := by
        rw [norm_one, mul_one, div_div_eq_mul_div]
      _ ≤ frameL F * δ := hlip
      _ ≤ frameL F * fastMass N V curve s :=
        mul_le_mul_of_nonneg_left hδfm (frameL_pos F).le

/- The residual derivative is `κ |A| τ' (F - F⁰)`. The gap is at most `L` times the fast mass.
Each fast modulus has slope `|X| τ' (a/T + b A F)`, and `a/T + b A F` keeps the sign of `b A`
with size at least `bmin |A| / 2`. The majorant `Φ = L (2 / bmin) Σ_fast σ |X|` therefore
dominates `|z'|`. Both `Φ - z` and `Φ + z` are monotone, and `z(s₀) = 0`, so the change of `z`
is at most the change of `Φ`, which is at most `frameKz ε`. -/
/-- Along an actual residual path with weights above `Cw` the residual stays below
`Kz ε`. Source: 10-terminal.tex:96-130,486-495. -/
theorem residual_drift_bound (F : TerminalAnalyticFrame)
    {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusData P ε) (hfit : N.FitsFrame F) (hc : N.clockPower = 1) (hm : N.statePower = 1)
    (hε0 : 0 < ε) (hεη : ε ≤ frameEta0 F)
    {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ} (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (hpath : ResidualPath Rd V curve start finish)
    (hweight : ∀ s ∈ Icc start finish, frameCw F ≤ weightAt N V (curve s))
    (s₀ : ℝ) (hs₀ : s₀ ∈ Icc start finish) (s : ℝ) (hs : s ∈ Icc start finish) :
    |Rd.zAt V curve s₀ s| ≤ frameKz F * ε := by
  set A₀ : ℝ := N.amplitude (A.parameter V)
  have hAne : A₀ ≠ 0 := by
    simpa [A₀, append_castAdd_param] using N.amplitude_nonzero _ (hpath.region s₀ hs₀)
  set τvel : ℝ → ℝ := fun t =>
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve t)))
  have hclock : ∀ t ∈ Icc start finish, ∀ u ∈ Icc start finish, 0 < τvel t * τvel u := by
    intro t ht u hu
    refine deriv_same_sign (f := fun q => (chartAlong P V curve q).1) (f' := τvel) ?_ ?_ ht hu
    · intro q hq
      simpa [τvel] using
        (chartAlong_hasDerivAt P V hpath.degree curve q (hpath.solution q hq)
          (hpath.region q hq)).1
    · intro q hq
      simpa [τvel] using P.clock_nonzero _ (hpath.region q hq)
  set στ : ℝ := if 0 < τvel s₀ then 1 else -1
  have hστ {t : ℝ} (ht : t ∈ Icc start finish) : στ * τvel t = |τvel t| := by
    have hprod : 0 < τvel t * τvel s₀ := hclock t ht s₀ hs₀
    have hne0 : τvel s₀ ≠ 0 := by
      simpa [τvel] using P.clock_nonzero _ (hpath.region s₀ hs₀)
    by_cases hp : 0 < τvel s₀
    · have hτ : 0 < τvel t := by nlinarith
      simp [στ, hp, abs_of_pos hτ]
    · have hlt : τvel s₀ < 0 := lt_of_le_of_ne (le_of_not_gt hp) hne0
      have hτ : τvel t < 0 := by nlinarith
      simp [στ, hp, abs_of_neg hτ]
  set σ : Fin N.profiles.count → ℝ := fun j =>
    (if 0 < (N.profiles.statePower j : ℝ) * A₀ then (1 : ℝ) else -1) * στ
  have hσabs (j : Fin N.profiles.count) : |σ j| = 1 := by
    dsimp [σ, στ]
    rw [abs_mul]
    split_ifs <;> simp
  set CΦ : ℝ := frameL F * (2 / frameBmin F)
  have hCpos : 0 < CΦ := by
    dsimp [CΦ]
    exact mul_pos (frameL_pos F) (div_pos (by norm_num) (frameBmin_pos F))
  let Φ : ℝ → ℝ := fun t =>
    CΦ * ∑ j, if N.profiles.statePower j ≠ 0 then σ j * |pathProf N V curve t j| else 0
  let z : ℝ → ℝ := Rd.zAt V curve s₀
  have hz0 : z s₀ = 0 := by
    dsimp [z]
    exact zAt_self N Rd s₀ (wAt_pos_of_region Rd (hpath.region s₀ hs₀) (hpath.box s₀ hs₀)).ne'
  have hXe {t : ℝ} (ht : t ∈ Icc start finish) (j : Fin N.profiles.count) :
      |pathProf N V curve t j| < ε := by
    have h := (N.bounds _ (hpath.region t ht)).1 j
    rw [append_castAdd_param] at h
    simpa [pathProf, chartAlong] using h
  have hΦdiff : |Φ s - Φ s₀| ≤ frameKz F * ε := by
    let Δ : Fin N.profiles.count → ℝ := fun j =>
      |pathProf N V curve s j| - |pathProf N V curve s₀ j|
    have hsub :
        (∑ j, if N.profiles.statePower j ≠ 0 then σ j * |pathProf N V curve s j| else 0) -
          (∑ j, if N.profiles.statePower j ≠ 0 then σ j * |pathProf N V curve s₀ j| else 0) =
          ∑ j, if N.profiles.statePower j ≠ 0 then σ j * Δ j else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : N.profiles.statePower j ≠ 0
      · simp [hj, Δ, mul_sub]
      · simp [hj]
    have habsSum :
        |∑ j, if N.profiles.statePower j ≠ 0 then σ j * Δ j else 0| ≤
          ∑ j, if N.profiles.statePower j ≠ 0 then |Δ j| else 0 := by
      calc
        |∑ j, if N.profiles.statePower j ≠ 0 then σ j * Δ j else 0|
            = ‖∑ j, if N.profiles.statePower j ≠ 0 then σ j * Δ j else 0‖ :=
              (Real.norm_eq_abs _).symm
        _ ≤ ∑ j, ‖if N.profiles.statePower j ≠ 0 then σ j * Δ j else 0‖ := norm_sum_le _ _
        _ = ∑ j, |if N.profiles.statePower j ≠ 0 then σ j * Δ j else 0| := by
          refine Finset.sum_congr rfl fun j _ => Real.norm_eq_abs _
        _ = ∑ j, if N.profiles.statePower j ≠ 0 then |Δ j| else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : N.profiles.statePower j ≠ 0
          · simp [hj, abs_mul, hσabs j]
          · simp [hj]
    have hΔle : (∑ j, if N.profiles.statePower j ≠ 0 then |Δ j| else 0) ≤
        (N.profiles.count : ℝ) * (2 * ε) := by
      have hstep : (∑ j, if N.profiles.statePower j ≠ 0 then |Δ j| else 0) ≤
          (∑ j : Fin N.profiles.count, 2 * ε) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : N.profiles.statePower j ≠ 0
        · rw [if_pos hj]
          have hle : |Δ j| ≤ |pathProf N V curve s j| + |pathProf N V curve s₀ j| := by
            simpa [Δ, abs_abs] using
              abs_sub (|pathProf N V curve s j|) (|pathProf N V curve s₀ j|)
          exact le_of_lt (lt_of_le_of_lt hle (by linarith [hXe hs j, hXe hs₀ j]))
        · rw [if_neg hj]
          exact mul_nonneg (by norm_num) hε0.le
      have hconst : (∑ j : Fin N.profiles.count, 2 * ε) = (N.profiles.count : ℝ) * (2 * ε) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact hstep.trans (le_of_eq hconst)
    have hKz : frameKz F * ε =
        8 * frameL F * ((F.profileCountBound : ℝ) + 1) * ε / frameBmin F + ε := by
      unfold frameKz
      field_simp [(frameBmin_pos F).ne']
    have hcount : (N.profiles.count : ℝ) ≤ F.profileCountBound := by exact_mod_cast hfit.1.1
    have hslack : 4 * frameL F * (N.profiles.count : ℝ) ≤
        8 * frameL F * ((F.profileCountBound : ℝ) + 1) := by
      nlinarith [(frameL_pos F).le, hcount]
    have hnum : 4 * frameL F * (N.profiles.count : ℝ) * ε / frameBmin F ≤
        8 * frameL F * ((F.profileCountBound : ℝ) + 1) * ε / frameBmin F := by
      apply div_le_div_of_nonneg_right _ (frameBmin_pos F).le
      exact mul_le_mul_of_nonneg_right hslack hε0.le
    have htop : 8 * frameL F * ((F.profileCountBound : ℝ) + 1) * ε / frameBmin F ≤
        frameKz F * ε := by
      rw [hKz]
      linarith [hε0.le]
    have hfour : CΦ * ((N.profiles.count : ℝ) * (2 * ε)) =
        4 * frameL F * (N.profiles.count : ℝ) * ε / frameBmin F := by
      dsimp [CΦ]
      field_simp [(frameBmin_pos F).ne']
      ring
    dsimp [Φ]
    rw [← mul_sub, hsub, abs_mul, abs_of_pos hCpos]
    calc
      CΦ * |∑ j, if N.profiles.statePower j ≠ 0 then σ j * Δ j else 0|
          ≤ CΦ * ((N.profiles.count : ℝ) * (2 * ε)) :=
            mul_le_mul_of_nonneg_left (habsSum.trans hΔle) hCpos.le
      _ = 4 * frameL F * (N.profiles.count : ℝ) * ε / frameBmin F := hfour
      _ ≤ 8 * frameL F * ((F.profileCountBound : ℝ) + 1) * ε / frameBmin F := hnum
      _ ≤ frameKz F * ε := htop
  let term : ℝ → Fin N.profiles.count → ℝ := fun t j =>
    if N.profiles.statePower j ≠ 0 then
      σ j * (|pathProf N V curve t j| *
        ((N.profiles.clockPower j : ℝ) * (τvel t / (chartAlong P V curve t).1) +
          (N.profiles.statePower j : ℝ) * A₀ *
            N.factor.value (A.parameter V) (pathProf N V curve t) 0 * τvel t))
    else 0
  let Φ' : ℝ → ℝ := fun t => CΦ * ∑ j, term t j
  let z' : ℝ → ℝ := fun t =>
    ampSign N V * |A₀| * τvel t * (factorRe N V curve t - diagRe N V curve t)
  have hΦder (t : ℝ) (ht : t ∈ Icc start finish) : HasDerivAt Φ (Φ' t) t := by
    have hterm (j : Fin N.profiles.count) : HasDerivAt
        (fun q => if N.profiles.statePower j ≠ 0 then σ j * |pathProf N V curve q j| else 0)
        (term t j) t := by
      by_cases hj : N.profiles.statePower j ≠ 0
      · have hg := hasDerivAt_abs_pathProf N hc hm hpath.degree (hpath.solution t ht)
          (hpath.region t ht) j
        have hmul := hg.const_mul (σ j)
        have heq : (fun q => if N.profiles.statePower j ≠ 0 then
            σ j * |pathProf N V curve q j| else 0) =
            fun q => σ j * |pathProf N V curve q j| := by
          funext q; simp [hj]
        exact (hmul.congr_of_eventuallyEq (EventuallyEq.of_eq heq)).congr_deriv
          (by simp [term, hj, τvel, A₀])
      · have heq : (fun q => if N.profiles.statePower j ≠ 0 then
            σ j * |pathProf N V curve q j| else 0) = fun _ => 0 := by
          funext q; simp [hj]
        exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (EventuallyEq.of_eq heq)).congr_deriv (by simp [term, hj])
    have hsum := HasDerivAt.fun_sum
      (u := (Finset.univ : Finset (Fin N.profiles.count))) (fun j _ => hterm j)
    simpa [Φ, Φ'] using hsum.const_mul CΦ
  have hzder (t : ℝ) (ht : t ∈ Icc start finish) : HasDerivAt z (z' t) t := by
    simpa [z, z', A₀, τvel] using Rd.residual_deriv hc hm hpath hs₀ t ht
  have hκ : |ampSign N V| = 1 := by
    unfold ampSign
    split_ifs <;> simp
  have hge (t : ℝ) (ht : t ∈ Icc start finish) : |z' t| ≤ Φ' t := by
    have hgap := factor_gap_le F N hfit hεη V curve t (hpath.region t ht)
    have hTpos : 0 < (chartAlong P V curve t).1 := P.positive_clock _ (hpath.region t ht)
    have hweight' : frameCw F ≤ |A₀| * (chartAlong P V curve t).1 := by
      have hw := hweight t ht
      unfold weightAt logPowerWeight at hw
      rw [append_castAdd_param] at hw
      simpa [A₀, chartAlong] using hw
    have hFε : |N.factor.value (A.parameter V) (pathProf N V curve t) 0 - 1| < ε := by
      have h := (N.bounds _ (hpath.region t ht)).2.2
      rw [append_castAdd_param] at h
      simpa [pathProf, chartAlong] using h
    have hF14 : |N.factor.value (A.parameter V) (pathProf N V curve t) 0 - 1| < 1 / 4 :=
      lt_of_lt_of_le hFε (le_trans hεη (min_le_left _ _))
    have hterm_ge (j : Fin N.profiles.count) :
        (if N.profiles.statePower j ≠ 0 then
          (frameBmin F / 2) * |A₀| * |τvel t| * |pathProf N V curve t j| else 0) ≤ term t j := by
      by_cases hj : N.profiles.statePower j ≠ 0
      · rw [if_pos hj]
        obtain ⟨hsign, hlow⟩ := fast_paren_lower F hTpos hAne hF14
          (abs_clockPower_le_frameAmax N hfit j) hweight'
          (frameBmin_le_abs_statePower N hfit j hj) (by exact_mod_cast hj)
        set paren : ℝ := (N.profiles.clockPower j : ℝ) / (chartAlong P V curve t).1 +
          (N.profiles.statePower j : ℝ) * A₀ *
            N.factor.value (A.parameter V) (pathProf N V curve t) 0
        have halg : |pathProf N V curve t j| *
            ((N.profiles.clockPower j : ℝ) * (τvel t / (chartAlong P V curve t).1) +
              (N.profiles.statePower j : ℝ) * A₀ *
                N.factor.value (A.parameter V) (pathProf N V curve t) 0 * τvel t) =
            |pathProf N V curve t j| * (τvel t * paren) := by
          dsimp [paren]; ring
        dsimp [term]
        rw [if_pos hj, halg]
        have hmul : σ j * (|pathProf N V curve t j| * (τvel t * paren)) =
            |pathProf N V curve t j| * |τvel t| * |paren| := by
          have hσ : σ j =
              (if 0 < (N.profiles.statePower j : ℝ) * A₀ then (1 : ℝ) else -1) * στ := rfl
          calc
            σ j * (|pathProf N V curve t j| * (τvel t * paren))
                = |pathProf N V curve t j| * (στ * τvel t) *
                    ((if 0 < (N.profiles.statePower j : ℝ) * A₀ then (1 : ℝ) else -1) * paren) := by
                  rw [hσ]; ring
            _ = |pathProf N V curve t j| * |τvel t| * |paren| := by
              rw [hστ ht, hsign]
        rw [hmul]
        have hnonneg : 0 ≤ |pathProf N V curve t j| * |τvel t| :=
          mul_nonneg (abs_nonneg _) (abs_nonneg _)
        calc
          (frameBmin F / 2) * |A₀| * |τvel t| * |pathProf N V curve t j|
              = ((frameBmin F / 2) * |A₀|) * (|pathProf N V curve t j| * |τvel t|) := by ring
          _ ≤ |paren| * (|pathProf N V curve t j| * |τvel t|) :=
            mul_le_mul_of_nonneg_right hlow hnonneg
          _ = |pathProf N V curve t j| * |τvel t| * |paren| := by ring
      · simp only [term, if_neg hj]
        exact le_rfl
    have hsumge : (frameBmin F / 2) * |A₀| * |τvel t| * fastMass N V curve t ≤ ∑ j, term t j := by
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm_ge j
      have hleft : ∑ j, (if N.profiles.statePower j ≠ 0 then
          (frameBmin F / 2) * |A₀| * |τvel t| * |pathProf N V curve t j| else 0) =
          (frameBmin F / 2) * |A₀| * |τvel t| * fastMass N V curve t := by
        unfold fastMass
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : N.profiles.statePower j ≠ 0
        · simp [hj]
        · simp [hj]
      exact hleft.symm.trans_le hsum
    have hcancel : CΦ * ((frameBmin F / 2) * |A₀| * |τvel t| * fastMass N V curve t) =
        frameL F * |A₀| * |τvel t| * fastMass N V curve t := by
      dsimp [CΦ]
      field_simp [(frameBmin_pos F).ne']
    have hΦlow : frameL F * |A₀| * |τvel t| * fastMass N V curve t ≤ Φ' t := by
      dsimp [Φ']
      rw [← hcancel]
      exact mul_le_mul_of_nonneg_left hsumge hCpos.le
    have hzabs : |z' t| ≤ frameL F * |A₀| * |τvel t| * fastMass N V curve t := by
      dsimp [z']
      rw [abs_mul, abs_mul, abs_mul, hκ, abs_of_nonneg (abs_nonneg A₀), one_mul]
      calc
        |A₀| * |τvel t| * |factorRe N V curve t - diagRe N V curve t|
            ≤ |A₀| * |τvel t| * (frameL F * fastMass N V curve t) :=
              mul_le_mul_of_nonneg_left hgap (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = frameL F * |A₀| * |τvel t| * fastMass N V curve t := by ring
    exact hzabs.trans hΦlow
  have hmonSub : MonotoneOn (fun t => Φ t - z t) (Icc start finish) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro t ht
      exact ((hΦder t ht).sub (hzder t ht)).continuousAt.continuousWithinAt
    · intro t ht
      exact ((hΦder t (interior_subset ht)).sub
        (hzder t (interior_subset ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      have hd : HasDerivAt (fun u => Φ u - z u) (Φ' t - z' t) t :=
        (hΦder t (interior_subset ht)).sub (hzder t (interior_subset ht))
      rw [hd.deriv]
      have hcmp := hge t (interior_subset ht)
      linarith [le_abs_self (z' t)]
  have hmonAdd : MonotoneOn (fun t => Φ t + z t) (Icc start finish) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro t ht
      exact ((hΦder t ht).add (hzder t ht)).continuousAt.continuousWithinAt
    · intro t ht
      exact ((hΦder t (interior_subset ht)).add
        (hzder t (interior_subset ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      have hd : HasDerivAt (fun u => Φ u + z u) (Φ' t + z' t) t :=
        (hΦder t (interior_subset ht)).add (hzder t (interior_subset ht))
      rw [hd.deriv]
      have hcmp := hge t (interior_subset ht)
      have hneg : -(z' t) ≤ |z' t| := by simpa [abs_neg] using le_abs_self (-(z' t))
      linarith [hneg]
  have hchange : |z s| ≤ |Φ s - Φ s₀| := by
    rcases le_total s₀ s with hle | hge
    · have hsub := hmonSub (a := s₀) (b := s) hs₀ hs hle
      have hadd := hmonAdd (a := s₀) (b := s) hs₀ hs hle
      have habs : |z s| ≤ Φ s - Φ s₀ := by
        apply abs_le.mpr
        constructor
        · linarith [hz0]
        · linarith [hz0]
      exact habs.trans (le_abs_self _)
    · have hsub := hmonSub (a := s) (b := s₀) hs hs₀ hge
      have hadd := hmonAdd (a := s) (b := s₀) hs hs₀ hge
      have habs : |z s| ≤ Φ s₀ - Φ s := by
        apply abs_le.mpr
        constructor
        · linarith [hz0]
        · linarith [hz0]
      have hnonneg : Φ s₀ - Φ s ≤ |Φ s₀ - Φ s| := le_abs_self _
      exact habs.trans (hnonneg.trans_eq (abs_sub_comm (Φ s₀) (Φ s)))
  simpa [z] using hchange.trans hΦdiff

end Hilbert16.PowerAnnuli
