import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FringeSine
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.LaterVerticalScale
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.VerticalDecrease
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.VerticalScale
import Hilbert16.Separation.GoodPhase
/-! # Outward decrease of real primary clock combinations -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation
open scoped Topology

/-- A sufficiently small later derivative mass preserves half of a negative leading term. -/
theorem primary_derivative_sum_le {m : ℕ} (c d : Fin m → ℝ) (j : Fin m) {D q : ℝ}
    (hD : 0 ≤ D) (hq : 0 ≤ q) (hc : 0 ≤ c j)
    (hzero : ∀ l, l < j → c l = 0) (hlead : d j ≤ -D / 4)
    (hlater : ∀ l, j < l → |d l| ≤ q * D)
    (hsmall : q * (∑ l, |c l|) ≤ c j / 8) :
    (∑ l, c l * d l) ≤ -(c j * D) / 8 := by
  classical
  have hqD := mul_nonneg hq hD
  have hterm (l : Fin m) : c l * d l ≤
      (q * D) * |c l| + (if l = j then -(c j * D) / 4 else 0) := by
    rcases lt_trichotomy l j with hl | hl | hl
    · simp [hzero l hl, ne_of_lt hl]
    · subst l
      have hmain := mul_le_mul_of_nonneg_left hlead hc
      have hextra := mul_nonneg hqD (abs_nonneg (c j))
      simp only [ite_true]
      nlinarith
    · simp only [ne_of_gt hl, ite_false, add_zero]
      calc
        c l * d l ≤ |c l * d l| := le_abs_self _
        _ = |c l| * |d l| := abs_mul _ _
        _ ≤ |c l| * (q * D) := mul_le_mul_of_nonneg_left (hlater l hl) (abs_nonneg _)
        _ = _ := mul_comm _ _
  have hsum := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hterm l)
  have hsum' : (∑ l, c l * d l) ≤ (q * D) * (∑ l, |c l|) - (c j * D) / 4 := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, sub_eq_add_neg, neg_div] using hsum
  have hpay := mul_le_mul_of_nonneg_right hsmall hD
  nlinarith

/-- Every fixed coefficient vector with positive leading coefficient admits a fixed
logarithmic gap paying for the whole later derivative mass. -/
theorem exists_primary_derivative_gap {m : ℕ} (c : Fin m → ℝ) (j : Fin m)
    (hc : 0 < c j) :
    ∃ gap₀ : ℝ, 0 ≤ gap₀ ∧ ∀ gap, gap₀ ≤ gap →
      (36 / 25 * Real.exp (-gap)) * (∑ l, |c l|) ≤ c j / 8 := by
  have hlim : Tendsto (fun gap : ℝ => (36 / 25 * Real.exp (-gap)) * (∑ l, |c l|))
      atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (36 / 25)).mul_const
      (∑ l, |c l|)
  have hev := (tendsto_order.1 hlim).2 (c j / 8) (by linarith)
  obtain ⟨gap₀, hgap₀⟩ := eventually_atTop.1 hev
  exact ⟨max 0 gap₀, le_max_left _ _, fun gap hgap =>
    (hgap₀ gap ((le_max_right _ _).trans hgap)).le⟩

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The primary real clock formed with fixed real coefficients. -/
def primaryRealScale (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    (c : Fin m → ℝ) (z : ℂ) : ℝ :=
  ∑ l, c l * ((G.determination sign j).scale l z).re

theorem primaryRealScale_hasDerivAt (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    (c : Fin m → ℝ) {u t : ℝ} (ht : atHeight sign u t ∈ (G.room sign j).domain) :
    HasDerivAt (fun s : ℝ => primaryRealScale G sign j c (atHeight sign u s))
      (∑ l, c l * verticalScaleDerivative G sign j l (atHeight sign u t)) t := by
  unfold primaryRealScale
  convert HasDerivAt.sum (fun l (_ : l ∈ Finset.univ) =>
    (scale_re_hasDerivAt (l := l) G ht).const_mul (c l)) using 1
  funext s
  simp [Finset.sum_apply]

/-- The leading decrease dominates any fixed real linear combination of later scales once
the common logarithmic gaps pay for its coefficient mass. -/
theorem primary_scale_vertical_decrease (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    (c : Fin m → ℝ) (hc : 0 < c j) (hzero : ∀ l, l < j → c l = 0)
    {u a b gap : ℝ} (hab : a ≤ b)
    (hseg : ∀ t ∈ Icc a b, atHeight sign u t ∈ (G.room sign j).domain)
    (hheight : (G.room sign j).good u - (G.room sign j).collarWidth u < a)
    (he : G.error.value u ≤ 1 / 10)
    (herr : G.error.value u * G.constant ≤ 1 / 100)
    (heps : G.epsilon j / P.rate j u ≤ 1 / 10)
    (hgap : ∀ l, j < l → P.referenceLog l u ≤ P.referenceLog j u - gap)
    (hsmall : (36 / 25 * Real.exp (-gap)) * (∑ l, |c l|) ≤ c j / 8) :
    (c j / 8 * Real.exp (P.referenceLog j u) * P.rate j u) * (b - a) ≤
      primaryRealScale G sign j c (atHeight sign u a) -
        primaryRealScale G sign j c (atHeight sign u b) := by
  let D := Real.exp (P.referenceLog j u) * P.rate j u
  let q := 36 / 25 * Real.exp (-gap)
  have hu : (G.room sign j).start < u := by
    simpa only [atHeight_re] using (hseg a (left_mem_Icc.mpr hab)).1
  have hD : 0 ≤ D := mul_nonneg (Real.exp_pos _).le (G.rates_positive sign j u hu).le
  apply decrease_of_hasDerivAt hab (fun t ht => primaryRealScale_hasDerivAt G c (hseg t ht))
  intro t ht
  have hsin := owning_sine_ge_half G (hseg t ht) (hheight.trans_le ht.1) he herr heps
  have hlead : verticalScaleDerivative G sign j j (atHeight sign u t) ≤ -D / 4 := by
    have h := owning_verticalScaleDerivative_le G (hseg t ht) he hsin
    dsimp only [D]
    nlinarith
  have hlater : ∀ l, j < l → |verticalScaleDerivative G sign j l (atHeight sign u t)| ≤ q * D := by
    intro l hl
    have h := later_verticalScaleDerivative_le G hl (hseg t ht)
      (by simpa only [atHeight_re] using he) (by simpa only [atHeight_re] using hgap l hl)
    simpa only [atHeight_re, q, D, mul_assoc] using h
  have h := primary_derivative_sum_le c
    (fun l => verticalScaleDerivative G sign j l (atHeight sign u t)) j hD
    (show 0 ≤ q by dsimp [q]; positivity) hc.le hzero hlead hlater hsmall
  dsimp only [D] at h
  nlinarith

/-- A bounded ordinary offset costs at most twice its bound in an endpoint comparison. -/
theorem endpoint_margin_of_bounded_offset {f₀ f₁ o₀ o₁ D w M : ℝ}
    (hdecrease : D * w ≤ f₀ - f₁) (ho₀ : |o₀| ≤ M) (ho₁ : |o₁| ≤ M)
    (hpositive : 0 < f₁ + o₁) :
    D * w - 2 * M < f₀ + o₀ := by
  linarith [(abs_le.mp ho₀).1, (abs_le.mp ho₁).2]

/-- Positivity of both signed detunings after an outward decrease gives the inner real
detuning margin at the original point. -/
theorem detuning_margin_of_two_sided_bounds {L H δ margin : ℝ}
    (hplus : margin < δ * L + H) (hminus : margin < δ * L - H) :
    margin < δ * L - |H| := by
  rcases le_total 0 H with hH | hH
  · simpa only [abs_of_nonneg hH] using hminus
  · rw [abs_of_nonpos hH]
    linarith

end Hilbert16.MixedLayers.ChargeLeadTransition
