import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.TransformAnchorWide
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Neighbouring outer moduli at points of modulus up to the anchor -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- A lateral transform is bounded by twice the state radius on the state disc. -/
private lemma innerAnchor_transform_norm_le {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) (q R : ℝ) (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    (x : AdditiveLateralPoint S)
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    (u : ℂ) (hu : ‖u‖ < L.stateRadius) :
    ‖L.transform upper q R x u‖ ≤ 2 * L.stateRadius := by
  have hconv := L.converges upper q R x u hq hR hx hu
  have hshift := (hasSum_nat_add_iff' 2).mpr hconv
  have hsum : ∑ i ∈ Finset.range 2, L.coefficient upper q R x i * u ^ i =
      L.graph upper q R x + u := by
    simp [Finset.sum_range_succ, L.zero_coefficient, L.linear_coefficient]
  rw [hsum] at hshift
  have hbound : ∀ n : ℕ, ‖L.coefficient upper q R x (n + 2) * u ^ (n + 2)‖ ≤
      L.majorant (n + 2) * L.stateRadius ^ (n + 2) := by
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_mul (L.majorizes upper q R x (n + 2) hq hR hx (by omega))
      (pow_le_pow_left₀ (norm_nonneg u) hu.le _) (by positivity) (L.majorant_nonnegative _)
  have htail := hshift.norm_le_of_bounded L.majorant_summable.hasSum hbound
  have hgraph := L.graph_small upper q R x hq hR hx
  have hsmall := L.majorant_small
  have h1 := norm_add_le (L.transform upper q R x u - (L.graph upper q R x + u))
    (L.graph upper q R x + u)
  rw [sub_add_cancel] at h1
  have h2 := norm_add_le (L.graph upper q R x) u
  linarith [L.stateRadius_positive]

/-- The transform is analytic in the state variable on the state disc. -/
private lemma innerAnchor_transform_analytic {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) (q R : ℝ) (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    (x : AdditiveLateralPoint S)
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R) :
    AnalyticOnNhd ℂ (fun u => L.transform upper q R x u) (Metric.ball 0 L.stateRadius) := by
  have hA := L.transform_analytic upper q R hq hR
  have hg : AnalyticOnNhd ℂ (fun u : ℂ => (x, u)) (Metric.ball 0 L.stateRadius) :=
    fun u _ => AnalyticAt.prod analyticAt_const analyticAt_id
  refine hA.comp hg ?_
  intro u hu
  exact ⟨hx, by simpa using hu⟩

/-- A point of the parameter domain at modulus `R₁` with `‖w‖ ≤ R₁` lies in the polygon, not in a vertex disc. -/
private lemma innerAnchor_polygon_of_domain {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) (q R : ℝ) (hR : 1 < R) (w : ℂ) (hw : w ∈ L.geometry.domain upper q R)
    (hnorm : ‖w‖ ≤ R) :
    w ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q R upper := by
  have hf := L.geometry.factor_large
  have hv := L.geometry.vertexRadius_small
  have hv0 := L.geometry.vertexRadius_positive
  have key : ∀ t : ℝ, |t| = L.geometry.factor * R →
      w ∈ Metric.ball (t : ℂ) L.geometry.vertexRadius → False := by
    intro t ht hball
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hball
    have h1 : ‖(t : ℂ)‖ - ‖w‖ ≤ ‖(t : ℂ) - w‖ := norm_sub_norm_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs, ht] at h1
    nlinarith
  have hw' : w ∈ additiveExtendedPolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt L.geometry.vertexRadius q R upper := hw
  have hpos : (0 : ℝ) < L.geometry.factor * R := by nlinarith
  rcases hw' with (h | h) | h
  · exact h
  · exact (key (-(L.geometry.factor * R)) (by rw [abs_neg, abs_of_pos hpos])
      (by rw [Complex.ofReal_neg]; exact h)).elim
  · exact (key _ (by rw [abs_of_pos hpos]) h).elim

/-- The polygon grows with the outer modulus. -/
private lemma innerAnchor_polygon_mono (G : AdditiveLateralGeometry) (upper : Bool) (q : ℝ)
    {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) {w : ℂ}
    (hw : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R₁ upper) :
    w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R₂ upper := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hf := G.factor_large
  have hs := G.slope_large
  have hfR : G.factor * R₁ ≤ G.factor * R₂ := mul_le_mul_of_nonneg_left hR (by linarith)
  refine ⟨by nlinarith, by nlinarith, ?_, h4⟩
  calc |w.im| < G.slope * (G.factor * R₁ - |w.re|) := h3
    _ ≤ G.slope * (G.factor * R₂ - |w.re|) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- The parameter domain at the smaller outer modulus is contained in the one at the larger modulus,
when the polygon point has norm at most the smaller modulus. -/
private lemma innerAnchor_parameter_mono {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) (q R₁ R₂ : ℝ) (hR : R₁ ≤ R₂) (hR₁ : 1 < R₁) (x : AdditiveLateralPoint S)
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R₁)
    (hnorm : ‖x.2.1‖ ≤ R₁)
    (hbox : x.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      L.profileRadius L.parameterRadius R₂) :
    x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R₂ := by
  obtain ⟨hz, hw, -⟩ := hx
  obtain ⟨hzp, hz1, hz2⟩ := hz
  refine ⟨⟨innerAnchor_polygon_mono L.geometry upper q hR hzp, hz1, hz2⟩, ?_, hbox⟩
  have hp := innerAnchor_polygon_of_domain L upper q R₁ hR₁ x.2.1 hw hnorm
  exact Set.mem_union_left _ (Set.mem_union_left _ (innerAnchor_polygon_mono L.geometry upper q hR hp))

/-- Choice of the cut point for the Taylor splitting: two power inequalities. -/
private lemma innerAnchor_power_bounds {q p ε β lam α : ℝ} (hq1 : 1 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlam : lam = -Real.log p / Real.log q)
    (hα : α = 1 / (1 + lam)) (hβ : β = 1 - α) (hlam0 : 0 < lam) :
    ∃ K : ℕ, ε * q ^ K ≤ q * ε ^ β ∧ p ^ K ≤ ε ^ β := by
  have hq0 : 0 < q := by linarith
  have hLq : 0 < Real.log q := Real.log_pos hq1
  have hLq0 : Real.log q ≠ 0 := hLq.ne'
  have hLε : Real.log ε ≤ 0 := Real.log_nonpos hε0.le hε1
  have hLp : Real.log p = -(lam * Real.log q) := by
    rw [hlam]; field_simp
  have hα0 : 0 < α := by rw [hα]; exact div_pos one_pos (by linarith)
  have hlamα : lam * α = β := by
    have h1 : (1 + lam) ≠ 0 := by linarith
    rw [hβ, hα]; field_simp; ring
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = α * (-Real.log ε) / Real.log q := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by
    rw [hy]; exact div_nonneg (mul_nonneg hα0.le (by linarith)) hLq.le
  have hK2 : y ≤ ((⌈y⌉₊ : ℕ) : ℝ) := Nat.le_ceil y
  have hK1 : ((⌈y⌉₊ : ℕ) : ℝ) ≤ y + 1 := (Nat.ceil_lt_add_one hy0).le
  refine ⟨⌈y⌉₊, ?_, ?_⟩
  · have hqy : q ^ ((⌈y⌉₊ : ℕ) : ℝ) ≤ q ^ (y + 1) :=
      Real.rpow_le_rpow_of_exponent_le hq1.le hK1
    rw [Real.rpow_natCast] at hqy
    have hqy1 : q ^ (y + 1) = q ^ y * q := Real.rpow_add_one hq0.ne' y
    have hyprod : Real.log q * y = α * (-Real.log ε) := by
      rw [hy]; field_simp
    have hε_eq : ε * q ^ y = ε ^ β := by
      rw [Real.rpow_def_of_pos hq0 y, Real.rpow_def_of_pos hε0 β]
      calc ε * Real.exp (Real.log q * y) = Real.exp (Real.log ε) * Real.exp (Real.log q * y) := by
            rw [Real.exp_log hε0]
        _ = Real.exp (Real.log ε + Real.log q * y) := (Real.exp_add _ _).symm
        _ = Real.exp (Real.log ε * β) := by
            congr 1; rw [hyprod, hβ]; ring
    calc ε * q ^ ⌈y⌉₊ ≤ ε * (q ^ y * q) :=
          mul_le_mul_of_nonneg_left (hqy.trans_eq hqy1) hε0.le
      _ = q * (ε * q ^ y) := by ring
      _ = q * ε ^ β := by rw [hε_eq]
  · have hpK : p ^ ((⌈y⌉₊ : ℕ) : ℝ) ≤ p ^ y :=
      Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le hK2
    rw [Real.rpow_natCast] at hpK
    refine hpK.trans ?_
    have hpy : Real.log p * y = β * Real.log ε := by
      rw [hLp, hy, ← hlamα]; field_simp
    rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hε0]
    apply le_of_eq
    congr 1
    rw [hpy]; ring

/-- Analytic on a larger disc gives differentiable on the closure of a smaller disc. -/
private lemma innerAnchor_diffContOnCl_ball {s R : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 s)) (hRs : R < s) :
    DiffContOnCl ℂ f (Metric.ball 0 R) :=
  DifferentiableOn.diffContOnCl (hf.differentiableOn.mono
    (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hRs)))

/-- Cauchy estimate for the Taylor coefficients of a function bounded on a sphere. -/
private lemma innerAnchor_iter_bound {s R C : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 s)) (hR : 0 < R) (hRs : R < s)
    (hC : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ C) (n : ℕ) :
    ‖iteratedDeriv n f 0‖ ≤ (n.factorial : ℝ) * C / R ^ n :=
  Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    (innerAnchor_diffContOnCl_ball hf hRs) hC

/-- Splitting the Taylor series of a function at a point of the inner disc: a finite geometric sum
with ratio `r / ρ₀` plus a geometric tail with ratio `r / ρ'`. -/
private lemma innerAnchor_taylor_split {s ρ₀ r ρ' M ε : ℝ} {f : ℂ → ℂ} (K : ℕ)
    (h₀ : 0 < ρ₀) (h₀r : ρ₀ < r) (hr : 0 < r) (hrρ : r < ρ') (hρs : ρ' < s)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 s))
    (hfM : ∀ u ∈ Metric.ball (0 : ℂ) s, ‖f u‖ ≤ M)
    (hfε : ∀ u ∈ Metric.closedBall (0 : ℂ) ρ₀, ‖f u‖ ≤ ε)
    (u : ℂ) (hu : ‖u‖ ≤ r) :
    ‖f u‖ ≤ (∑ i ∈ Finset.range K, ε * (r / ρ₀) ^ i) +
      M * (r / ρ') ^ K * (1 - r / ρ')⁻¹ := by
  have hρ0 : 0 < ρ' := lt_trans hr hrρ
  have hp0 : 0 < r / ρ' := div_pos hr hρ0
  have hp1 : r / ρ' < 1 := (div_lt_one hρ0).mpr hrρ
  have hρ₀s : ρ₀ < s := lt_trans h₀r (lt_trans hrρ hρs)
  have hrs : r < s := lt_trans hrρ hρs
  have hcε : ∀ n : ℕ, ‖iteratedDeriv n f 0‖ ≤ (n.factorial : ℝ) * ε / ρ₀ ^ n := by
    intro n
    refine innerAnchor_iter_bound hf h₀ hρ₀s ?_ n
    intro z hz
    exact hfε z (Metric.sphere_subset_closedBall hz)
  have hcM : ∀ n : ℕ, ‖iteratedDeriv n f 0‖ ≤ (n.factorial : ℝ) * M / ρ' ^ n := by
    intro n
    refine innerAnchor_iter_bound hf hρ0 hρs ?_ n
    intro z hz
    exact hfM z (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hρs) hz)
  have hz : u ∈ Metric.ball (0 : ℂ) s := by
    rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hu hrs
  have hT := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hz
  have hterm : ∀ n : ℕ, ‖((n.factorial : ℂ))⁻¹ • (u - 0) ^ n • iteratedDeriv n f 0‖ =
      (n.factorial : ℝ)⁻¹ * (‖u‖ ^ n * ‖iteratedDeriv n f 0‖) := by
    intro n
    rw [norm_smul, norm_smul, norm_inv, Complex.norm_natCast, norm_pow, sub_zero]
  have hnf : ∀ n : ℕ, (n.factorial : ℝ) ≠ 0 := fun n => by
    exact_mod_cast (Nat.factorial_ne_zero n)
  have hA : ∀ n : ℕ, ‖((n.factorial : ℂ))⁻¹ • (u - 0) ^ n • iteratedDeriv n f 0‖ ≤
      ε * (r / ρ₀) ^ n := by
    intro n
    rw [hterm n]
    have hpow : ‖u‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg u) hu n
    calc (n.factorial : ℝ)⁻¹ * (‖u‖ ^ n * ‖iteratedDeriv n f 0‖)
        ≤ (n.factorial : ℝ)⁻¹ * (r ^ n * ((n.factorial : ℝ) * ε / ρ₀ ^ n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hpow (hcε n) (norm_nonneg _)
            (pow_nonneg hr.le n)) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ε * (r / ρ₀) ^ n := by
          have hρn : ρ₀ ^ n ≠ 0 := pow_ne_zero n h₀.ne'
          rw [div_pow]
          field_simp [hnf n]
  have hB : ∀ n : ℕ, ‖((n.factorial : ℂ))⁻¹ • (u - 0) ^ n • iteratedDeriv n f 0‖ ≤
      M * (r / ρ') ^ n := by
    intro n
    rw [hterm n]
    have hpow : ‖u‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg u) hu n
    calc (n.factorial : ℝ)⁻¹ * (‖u‖ ^ n * ‖iteratedDeriv n f 0‖)
        ≤ (n.factorial : ℝ)⁻¹ * (r ^ n * ((n.factorial : ℝ) * M / ρ' ^ n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hpow (hcM n) (norm_nonneg _)
            (pow_nonneg hr.le n)) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = M * (r / ρ') ^ n := by
          have hρn : ρ' ^ n ≠ 0 := pow_ne_zero n hρ0.ne'
          rw [div_pow]
          field_simp [hnf n]
  have hsh := (hasSum_nat_add_iff' K).mpr hT
  have hgeo := (hasSum_geometric_of_lt_one hp0.le hp1).mul_left (M * (r / ρ') ^ K)
  have hbound : ∀ n : ℕ, ‖((((n + K).factorial : ℕ) : ℂ))⁻¹ • (u - 0) ^ (n + K) •
      iteratedDeriv (n + K) f 0‖ ≤ M * (r / ρ') ^ K * (r / ρ') ^ n := by
    intro n
    calc _ ≤ M * (r / ρ') ^ (n + K) := hB (n + K)
      _ = M * (r / ρ') ^ K * (r / ρ') ^ n := by rw [pow_add]; ring
  have htail := hsh.norm_le_of_bounded hgeo hbound
  have hsum : ‖∑ i ∈ Finset.range K, ((i.factorial : ℂ))⁻¹ • (u - 0) ^ i •
      iteratedDeriv i f 0‖ ≤ ∑ i ∈ Finset.range K, ε * (r / ρ₀) ^ i :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hA i)
  calc ‖f u‖ = ‖(∑ i ∈ Finset.range K, ((i.factorial : ℂ))⁻¹ • (u - 0) ^ i • iteratedDeriv i f 0) +
        (f u - ∑ i ∈ Finset.range K, ((i.factorial : ℂ))⁻¹ • (u - 0) ^ i • iteratedDeriv i f 0)‖ := by
        congr 1; ring
    _ ≤ ‖∑ i ∈ Finset.range K, ((i.factorial : ℂ))⁻¹ • (u - 0) ^ i • iteratedDeriv i f 0‖ +
        ‖f u - ∑ i ∈ Finset.range K, ((i.factorial : ℂ))⁻¹ • (u - 0) ^ i • iteratedDeriv i f 0‖ :=
        norm_add_le _ _
    _ ≤ (∑ i ∈ Finset.range K, ε * (r / ρ₀) ^ i) + M * (r / ρ') ^ K * (1 - r / ρ')⁻¹ :=
        add_le_add hsum htail

/-- Uniform Hölder bound: an analytic function bounded on the state disc and at most `ε` on a smaller
disc is at most `C (M + 1) ε ^ β` on the middle disc, where `C` and `β` depend only on the radii. -/
private lemma innerAnchor_small_disc_bound {s ρ₀ r : ℝ} (h₀ : 0 < ρ₀) (h₀r : ρ₀ < r) (hrs : r < s) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ (f : ℂ → ℂ) (M ε : ℝ), 0 ≤ M → 0 < ε →
      AnalyticOnNhd ℂ f (Metric.ball 0 s) → (∀ u ∈ Metric.ball (0 : ℂ) s, ‖f u‖ ≤ M) →
      (∀ u ∈ Metric.closedBall (0 : ℂ) ρ₀, ‖f u‖ ≤ ε) →
      ∀ u ∈ Metric.closedBall (0 : ℂ) r, ‖f u‖ ≤ C * (M + 1) * ε ^ β := by
  have hr : 0 < r := lt_trans h₀ h₀r
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : ℝ, ρ' = (r + s) / 2 := ⟨_, rfl⟩
  have hrρ : r < ρ' := by rw [hρ']; linarith
  have hρs : ρ' < s := by rw [hρ']; linarith
  have hρ0 : 0 < ρ' := lt_trans hr hrρ
  have hq1 : 1 < r / ρ₀ := (one_lt_div h₀).mpr h₀r
  have hp0 : 0 < r / ρ' := div_pos hr hρ0
  have hp1 : r / ρ' < 1 := (div_lt_one hρ0).mpr hrρ
  have hLq : 0 < Real.log (r / ρ₀) := Real.log_pos hq1
  have hLp : Real.log (r / ρ') < 0 := Real.log_neg hp0 hp1
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = -Real.log (r / ρ') / Real.log (r / ρ₀) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by
    rw [hlam]; exact div_pos (by linarith) hLq
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 1 / (1 + lam) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 - α := ⟨_, rfl⟩
  have hβ0 : 0 < β := by
    have h1 : (1 + lam) ≠ 0 := by linarith
    have hβeq : β = lam / (1 + lam) := by
      rw [hβ, hα]; field_simp; ring
    rw [hβeq]; exact div_pos hlam0 (by linarith)
  have hq0 : 0 < r / ρ₀ - 1 := by linarith
  have hp0' : 0 < 1 - r / ρ' := by linarith
  have hC1 : 1 ≤ r / ρ₀ / (r / ρ₀ - 1) := by
    rw [le_div_iff₀ hq0]; linarith
  have hinvp : 0 < 1 / (1 - r / ρ') := div_pos one_pos hp0'
  have hC0 : 0 < r / ρ₀ / (r / ρ₀ - 1) + 1 / (1 - r / ρ') := by
    have h1 : 0 < r / ρ₀ / (r / ρ₀ - 1) := div_pos (by linarith) hq0
    linarith
  refine ⟨r / ρ₀ / (r / ρ₀ - 1) + 1 / (1 - r / ρ'), β, hC0, hβ0, ?_⟩
  intro f M ε hM hε hf hfM hfε u hu
  have hur : ‖u‖ ≤ r := mem_closedBall_zero_iff.mp hu
  have hεβ0 : 0 ≤ ε ^ β := Real.rpow_nonneg hε.le β
  by_cases hε1 : 1 < ε
  · have hεβ : 1 ≤ ε ^ β := Real.one_le_rpow hε1.le hβ0.le
    have hfu : ‖f u‖ ≤ M := hfM u (mem_ball_zero_iff.mpr (lt_of_le_of_lt hur hrs))
    have hCge : 1 ≤ r / ρ₀ / (r / ρ₀ - 1) + 1 / (1 - r / ρ') := by linarith
    have h1 : M ≤ (r / ρ₀ / (r / ρ₀ - 1) + 1 / (1 - r / ρ')) * (M + 1) := by nlinarith
    have h2 : (r / ρ₀ / (r / ρ₀ - 1) + 1 / (1 - r / ρ')) * (M + 1) ≤
        (r / ρ₀ / (r / ρ₀ - 1) + 1 / (1 - r / ρ')) * (M + 1) * ε ^ β :=
      le_mul_of_one_le_right (by nlinarith) hεβ
    linarith
  · rw [not_lt] at hε1
    obtain ⟨K, hK1, hK2⟩ := innerAnchor_power_bounds hq1 hp0 hp1 hε hε1 hlam hα hβ hlam0
    have hsplit := innerAnchor_taylor_split (s := s) (ρ₀ := ρ₀) (r := r) (ρ' := ρ') (M := M)
      (ε := ε) K h₀ h₀r hr hrρ hρs hf hfM hfε u hur
    have hgeom : (∑ i ∈ Finset.range K, ε * (r / ρ₀) ^ i) ≤
        ε * (r / ρ₀) ^ K / (r / ρ₀ - 1) := by
      rw [← Finset.mul_sum, geom_sum_eq (ne_of_gt hq1), mul_div_assoc']
      have hqK : 0 ≤ (r / ρ₀) ^ K := pow_nonneg (by linarith) K
      have hm : ε * ((r / ρ₀) ^ K - 1) ≤ ε * (r / ρ₀) ^ K := by nlinarith
      exact div_le_div_of_nonneg_right hm hq0.le
    have h1 : ε * (r / ρ₀) ^ K / (r / ρ₀ - 1) ≤ r / ρ₀ * ε ^ β / (r / ρ₀ - 1) :=
      div_le_div_of_nonneg_right hK1 hq0.le
    have h2 : M * (r / ρ') ^ K * (1 - r / ρ')⁻¹ ≤ M * ε ^ β * (1 - r / ρ')⁻¹ := by
      have hinv : 0 ≤ (1 - r / ρ')⁻¹ := inv_nonneg.mpr hp0'.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK2 hM) hinv
    have hq' : 0 ≤ r / ρ₀ / (r / ρ₀ - 1) := div_nonneg (by linarith) hq0.le
    have ha : 0 ≤ r / ρ₀ / (r / ρ₀ - 1) * M * ε ^ β :=
      mul_nonneg (mul_nonneg hq' hM) hεβ0
    have hb : 0 ≤ 1 / (1 - r / ρ') * ε ^ β := mul_nonneg hinvp.le hεβ0
    have hfin : r / ρ₀ * ε ^ β / (r / ρ₀ - 1) + M * ε ^ β * (1 - r / ρ')⁻¹ ≤
        (r / ρ₀ / (r / ρ₀ - 1) + 1 / (1 - r / ρ')) * (M + 1) * ε ^ β := by
      have hid : r / ρ₀ * ε ^ β / (r / ρ₀ - 1) = r / ρ₀ / (r / ρ₀ - 1) * ε ^ β := by
        ring
      rw [hid]
      have hinv_eq : (1 - r / ρ')⁻¹ = 1 / (1 - r / ρ') := by ring
      rw [hinv_eq]
      nlinarith [ha, hb]
    calc ‖f u‖ ≤ (∑ i ∈ Finset.range K, ε * (r / ρ₀) ^ i) + M * (r / ρ') ^ K * (1 - r / ρ')⁻¹ :=
          hsplit
      _ ≤ ε * (r / ρ₀) ^ K / (r / ρ₀ - 1) + M * ε ^ β * (1 - r / ρ')⁻¹ := add_le_add hgeom h2
      _ ≤ r / ρ₀ * ε ^ β / (r / ρ₀ - 1) + M * ε ^ β * (1 - r / ρ')⁻¹ := add_le_add h1 le_rfl
      _ ≤ (r / ρ₀ / (r / ρ₀ - 1) + 1 / (1 - r / ρ')) * (M + 1) * ε ^ β := hfin

/-- The power `β` of the anchor bound splits into the constant, the polynomial and the exponential factors. -/
private lemma innerAnchor_rpow_split {Kn₀ c₀ P₀ R β : ℝ} (hK : 0 < Kn₀) (hR : 0 ≤ 1 + R) :
    (Kn₀ * (1 + R) ^ P₀ * Real.exp (-c₀ * R)) ^ β =
      Kn₀ ^ β * (1 + R) ^ (P₀ * β) * Real.exp (-(c₀ * β) * R) := by
  have he : Real.exp (-c₀ * R) ^ β = Real.exp (-(c₀ * β) * R) := by
    rw [← Real.exp_mul]; congr 1; ring
  rw [Real.mul_rpow (mul_nonneg hK.le (Real.rpow_nonneg hR P₀)) (Real.exp_pos _).le,
    Real.mul_rpow hK.le (Real.rpow_nonneg hR P₀), he, ← Real.rpow_mul hR]

/-- Outer moduli `R₁ ≤ R₂ ≤ 16 R₁` change the lateral fiber coefficients and the inverse fiber change by `e^{-c R₁}` with
a fixed polynomial loss, at every point of the right half of the polygon of modulus at most `R₁`.
Proof sketch. Let `ε := Kn (1 + R₁)^P e^{-c R₁}` from `lateral_transform_anchor_wide` (states `‖u‖ ≤ ρf stateRadius`;
`x = (z, w, a)`: `z ∈ innerRoom`, `w ∈ polygon` from the parameter domain — if `w` is only in a vertex disk, `0 < re w`, `‖w‖ ≤ R₁ <
factor R₁ - 1/8` rule this out). `D(u) := T_{R₁}(u) - T_{R₂}(u)` is analytic on `ball 0 stateRadius` (`transform_analytic`; `x` is in the
parameter domain of `R₂` since the polygon and inner room grow with the outer modulus) and bounded by `M := 3 stateRadius`
(`converges`, `zero_coefficient`, `linear_coefficient`, `majorizes`, `majorant_small`, `graph_small`). `norm_le_of_small_on_ball`
(`ρ₀ = ρf stateRadius`, `ρ₁ = stateRadius / 2`, `ρ₂ = stateRadius`) gives `‖D‖ ≤ C (M+1) min(ε,1)^λ` on `‖u‖ ≤ stateRadius / 2`.
Inverse: `u_i := T_i⁻¹ v`, `‖u_i‖ < stateRadius / 2` (`inverse_room`), `‖u₁ - u₂‖ ≤ (4/3) ‖T₂ u₁ - T₂ u₂‖ = (4/3) ‖D(u₁)‖`
(`regular`, as in `lateral_moduli_congr`). Coefficients: `coefficient m = iteratedDeriv m T 0 / m!` (`taylor_coefficient`) and the
Cauchy estimate on `‖u‖ = stateRadius / 2`. Finally `min(ε,1)^λ ≤ max(Kn,1)^λ (1 + R₁)^{P λ} e^{-c λ R₁}`. Direct argument. The complex comparisons of `NeighborEntries.lean` need `R₁ ≥ 16 max (‖w‖, q₀)` because their path
(the arc of the circle through `w`) costs `e^{5 ‖w‖}`. Use instead a path monotone in `Re ζ`: for the graph (vertex
`-factor R₁` for the damping sign `-1`) along the real axis from the vertex to `-obstacle q₀ / tilt`, up to height
`2 obstacle q₀` above the obstacle line, right to `Re w`, then vertically to `w` (each vertical line meets the polygon in an
interval); along it the real part of the diagonal primitive `μ` (`sign (ζ + δ q log ζ)`, as in NeighborCore.lean) changes
by `-(factor R₁ + Re w)` up to `O(q₀ + log R₁)`, and the `C/‖ζ‖` term integrates to `O(log R₁ + 1/obstacle)`
(`PathTransport` along each leg, `pathTransport_ray`, `pathTransport_short`). The initial difference at the smaller vertex is
at most `stateRadius / 8` (one graph is `0` there, the other bounded), so the graph difference is
`≤ C R₁^P e^{-(factor - 1) R₁}`; the same for the opposite vertex and the fiber change along the characteristics (as in
`neighbor_transform_complex`, with the monotone path), for small `u`, and on the half disk by Hadamard's three circles for the
analytic difference in `u` (bounded by `stateRadius` on the disk); coefficients by Cauchy in `u`; inverses by `inverse_right`
and `regular` (`‖T₁⁻¹ v - T₂⁻¹ v‖ ≤ (4/3) ‖T₁(u₂) - T₂(u₂)‖`). Alternatively: the real-slice comparison
`A.formal.neighbor_comparison` and the two-constants theorem in the inner clock. Source: `06-additive.tex:696–726`. -/
theorem lateral_inner_anchor {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (inv : Bool) (m : ℕ) :
    ∃ Kn c P : ℝ, 0 < Kn ∧ 0 < c ∧ 0 < P ∧ ∀ (upper : Bool) (q₀ R₁ R₂ : ℝ) (x : AdditiveLateralPoint S) (v : ℂ),
      L.geometry.threshold < q₀ → 4 * q₀ < R₁ → R₁ ≤ R₂ → R₂ ≤ 16 * R₁ →
      x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₀ R₁ →
      x.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₂ →
      0 < x.2.1.re → ‖x.2.1‖ ≤ R₁ → x.1 = x.2.1 / 2 →
      -(L.geometry.tilt / 64 * x.2.1.re) < (if upper then x.2.1.im else -x.2.1.im) →
      ‖x.2.2 (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ ≤ 1 / 64 →
      ‖v‖ < L.stateRadius / 8 →
        ‖lateralInnerValue L inv m upper q₀ R₁ x v - lateralInnerValue L inv m upper q₀ R₂ x v‖ ≤
          Kn * (1 + R₁) ^ P * Real.exp (-c * R₁) := by
  obtain ⟨ρf, Kn₀, c₀, P₀, hρf0, hρf1, hKn₀, hc₀, hP₀, hT⟩ := lateral_transform_anchor_wide L
  have hs : 0 < L.stateRadius := L.stateRadius_positive
  have hρ₀ : 0 < ρf * L.stateRadius := mul_pos hρf0 hs
  have hρ₀r : ρf * L.stateRadius < L.stateRadius / 2 := by nlinarith
  have hrs : L.stateRadius / 2 < L.stateRadius := by linarith
  obtain ⟨C, β, hC, hβ, hHol⟩ := innerAnchor_small_disc_bound hρ₀ hρ₀r hrs
  have hK0 : 0 < Kn₀ ^ β * (C * (4 * L.stateRadius + 1)) :=
    mul_pos (Real.rpow_pos_of_pos hKn₀ β) (mul_pos hC (by linarith))
  have h2s : 0 < (2 / L.stateRadius) ^ m + 2 := by
    have := pow_pos (div_pos two_pos hs) m
    linarith
  refine ⟨Kn₀ ^ β * (C * (4 * L.stateRadius + 1)) * ((2 / L.stateRadius) ^ m + 2), c₀ * β, P₀ * β,
    mul_pos hK0 h2s, mul_pos hc₀ hβ, mul_pos hP₀ hβ, ?_⟩
  intro upper q₀ R₁ R₂ x v hq h4 hRR h16 hxdom hbox hw0 hnorm hzw hang hZ hv
  have hq1 : 1 < q₀ := lt_trans L.geometry.threshold_large hq
  have hR1 : 1 < R₁ := by linarith
  have h4' : 4 * q₀ < R₂ := by linarith
  have hx2 := innerAnchor_parameter_mono L upper q₀ R₁ R₂ hRR hR1 x hxdom hnorm hbox
  have hpoly := innerAnchor_polygon_of_domain L upper q₀ R₁ hR1 x.2.1 hxdom.2.1 hnorm
  have hA1 := innerAnchor_transform_analytic L upper q₀ R₁ hq h4 x hxdom
  have hA2 := innerAnchor_transform_analytic L upper q₀ R₂ hq h4' x hx2
  have hDana : AnalyticOnNhd ℂ (fun u => L.transform upper q₀ R₁ x u - L.transform upper q₀ R₂ x u)
      (Metric.ball 0 L.stateRadius) := hA1.sub hA2
  have hDbd : ∀ u ∈ Metric.ball (0 : ℂ) L.stateRadius,
      ‖L.transform upper q₀ R₁ x u - L.transform upper q₀ R₂ x u‖ ≤ 4 * L.stateRadius := by
    intro u hu
    have hu' : ‖u‖ < L.stateRadius := mem_ball_zero_iff.mp hu
    have n1 := innerAnchor_transform_norm_le L upper q₀ R₁ hq h4 x hxdom u hu'
    have n2 := innerAnchor_transform_norm_le L upper q₀ R₂ hq h4' x hx2 u hu'
    have n3 := norm_sub_le (L.transform upper q₀ R₁ x u) (L.transform upper q₀ R₂ x u)
    linarith
  have hε₀pos : 0 < Kn₀ * (1 + R₁) ^ P₀ * Real.exp (-c₀ * R₁) :=
    mul_pos (mul_pos hKn₀ (Real.rpow_pos_of_pos (by linarith) _)) (Real.exp_pos _)
  have hDε : ∀ u ∈ Metric.closedBall (0 : ℂ) (ρf * L.stateRadius),
      ‖L.transform upper q₀ R₁ x u - L.transform upper q₀ R₂ x u‖ ≤
        Kn₀ * (1 + R₁) ^ P₀ * Real.exp (-c₀ * R₁) := by
    intro u hu
    have hu' : ‖u‖ ≤ ρf * L.stateRadius := mem_closedBall_zero_iff.mp hu
    exact hT upper q₀ R₁ R₂ x.1 x.2.1 x.2.2 hq h4 hRR h16 hxdom.1 hpoly hw0 hnorm hzw hang hZ hbox u hu'
  have hεβ := innerAnchor_rpow_split (c₀ := c₀) (P₀ := P₀) (R := R₁) (β := β) hKn₀ (by linarith)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (1 + R₁) ^ (P₀ * β) * Real.exp (-(c₀ * β) * R₁) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]; exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = Kn₀ ^ β * (C * (4 * L.stateRadius + 1)) := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; exact hK0.le
  have hDK : ∀ u ∈ Metric.closedBall (0 : ℂ) (L.stateRadius / 2),
      ‖L.transform upper q₀ R₁ x u - L.transform upper q₀ R₂ x u‖ ≤ K₀ * E := by
    intro u hu
    have h := hHol (fun u => L.transform upper q₀ R₁ x u - L.transform upper q₀ R₂ x u)
      (4 * L.stateRadius) (Kn₀ * (1 + R₁) ^ P₀ * Real.exp (-c₀ * R₁)) (by linarith) hε₀pos
      hDana hDbd hDε u hu
    rw [hεβ] at h
    calc _ ≤ _ := h
      _ = K₀ * E := by rw [hK₀, hE]; ring
  cases inv
  · show ‖L.coefficient upper q₀ R₁ x m - L.coefficient upper q₀ R₂ x m‖ ≤ _
    have hc1 := L.taylor_coefficient upper q₀ R₁ x m hq h4 hxdom
    have hc2 := L.taylor_coefficient upper q₀ R₂ x m hq h4' hx2
    rw [← iteratedDeriv_eq_iterate] at hc1 hc2
    have hk1 : ContDiffAt ℂ m (L.transform upper q₀ R₁ x) 0 :=
      (hA1 0 (Metric.mem_ball_self hs)).contDiffAt
    have hk2 : ContDiffAt ℂ m (L.transform upper q₀ R₂ x) 0 :=
      (hA2 0 (Metric.mem_ball_self hs)).contDiffAt
    have hsub : iteratedDeriv m (fun u => L.transform upper q₀ R₁ x u - L.transform upper q₀ R₂ x u) 0 =
        iteratedDeriv m (L.transform upper q₀ R₁ x) 0 - iteratedDeriv m (L.transform upper q₀ R₂ x) 0 :=
      iteratedDeriv_fun_sub hk1 hk2
    have hcau := innerAnchor_iter_bound (R := L.stateRadius / 2) (C := K₀ * E) hDana
      (by linarith) hrs (fun z hz => hDK z (Metric.sphere_subset_closedBall hz)) m
    have hm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hw : ((L.stateRadius / 2) ^ m)⁻¹ = (2 / L.stateRadius) ^ m := by
      rw [← inv_pow, inv_div]
    have hfin1 : ‖L.coefficient upper q₀ R₁ x m - L.coefficient upper q₀ R₂ x m‖ ≤
        K₀ * E * (2 / L.stateRadius) ^ m := by
      rw [hc1, hc2, ← sub_div, ← hsub, norm_div, Complex.norm_natCast,
        div_le_iff₀ (by exact_mod_cast Nat.factorial_pos m)]
      calc ‖iteratedDeriv m (fun u => L.transform upper q₀ R₁ x u - L.transform upper q₀ R₂ x u) 0‖
          ≤ (m.factorial : ℝ) * (K₀ * E) / (L.stateRadius / 2) ^ m := hcau
        _ = K₀ * E * (2 / L.stateRadius) ^ m * (m.factorial : ℝ) := by
          rw [← hw]; ring
    have hw0 : 0 ≤ (2 / L.stateRadius) ^ m := pow_nonneg (div_nonneg two_pos.le hs.le) m
    have hfin2 : K₀ * E * (2 / L.stateRadius) ^ m ≤
        Kn₀ ^ β * (C * (4 * L.stateRadius + 1)) * ((2 / L.stateRadius) ^ m + 2) * E := by
      rw [← hK₀]
      nlinarith [mul_nonneg hK₀0 hE0]
    calc _ ≤ K₀ * E * (2 / L.stateRadius) ^ m := hfin1
      _ ≤ Kn₀ ^ β * (C * (4 * L.stateRadius + 1)) * ((2 / L.stateRadius) ^ m + 2) * E := hfin2
      _ = Kn₀ ^ β * (C * (4 * L.stateRadius + 1)) * ((2 / L.stateRadius) ^ m + 2) *
          (1 + R₁) ^ (P₀ * β) * Real.exp (-(c₀ * β) * R₁) := by rw [hE]; ring
  · show ‖L.inverse upper q₀ R₁ x v - L.inverse upper q₀ R₂ x v‖ ≤ _
    have hu1 : ‖L.inverse upper q₀ R₁ x v‖ < L.stateRadius / 2 :=
      L.inverse_room upper q₀ R₁ x v hq h4 hxdom hv
    have hu2 : ‖L.inverse upper q₀ R₂ x v‖ < L.stateRadius / 2 :=
      L.inverse_room upper q₀ R₂ x v hq h4' hx2 hv
    have hT1 : L.transform upper q₀ R₁ x (L.inverse upper q₀ R₁ x v) = v :=
      L.inverse_right upper q₀ R₁ x v hq h4 hxdom hv
    have hT2 : L.transform upper q₀ R₂ x (L.inverse upper q₀ R₂ x v) = v :=
      L.inverse_right upper q₀ R₂ x v hq h4' hx2 hv
    generalize L.inverse upper q₀ R₁ x v = u1 at hu1 hT1 ⊢
    generalize L.inverse upper q₀ R₂ x v = u2 at hu2 hT2 ⊢
    have hu1m : u1 ∈ Metric.ball (0 : ℂ) L.stateRadius := mem_ball_zero_iff.mpr (by linarith)
    have hu2m : u2 ∈ Metric.ball (0 : ℂ) L.stateRadius := mem_ball_zero_iff.mpr (by linarith)
    have hdiff : ∀ w ∈ Metric.ball (0 : ℂ) L.stateRadius,
        DifferentiableAt ℂ (fun w => L.transform upper q₀ R₂ x w - w) w := fun w hw =>
      ((hA2 w hw).differentiableAt).sub differentiableAt_fun_id
    have hbound : ∀ w ∈ Metric.ball (0 : ℂ) L.stateRadius,
        ‖deriv (fun w => L.transform upper q₀ R₂ x w - w) w‖ ≤ 1 / 4 := by
      intro w hw
      have hw' : ‖w‖ < L.stateRadius := mem_ball_zero_iff.mp hw
      have hr := L.regular upper q₀ R₂ x w hq h4' hx2 hw'
      have hd : deriv (fun w => L.transform upper q₀ R₂ x w - w) w =
          deriv (fun u => L.transform upper q₀ R₂ x u) w - 1 := by
        have := deriv_sub ((hA2 w hw).differentiableAt) differentiableAt_fun_id
        rw [deriv_id''] at this
        exact this
      rw [hd]; exact hr
    have hmv : ‖(L.transform upper q₀ R₂ x u2 - u2) - (L.transform upper q₀ R₂ x u1 - u1)‖ ≤
        1 / 4 * ‖u2 - u1‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound
        (convex_ball (0 : ℂ) L.stateRadius) hu1m hu2m
    have hD1 := hDK u1 (mem_closedBall_zero_iff.mpr hu1.le)
    have htri := norm_sub_le (L.transform upper q₀ R₂ x u2 - L.transform upper q₀ R₂ x u1)
      ((L.transform upper q₀ R₂ x u2 - u2) - (L.transform upper q₀ R₂ x u1 - u1))
    have hid : (L.transform upper q₀ R₂ x u2 - L.transform upper q₀ R₂ x u1) -
        ((L.transform upper q₀ R₂ x u2 - u2) - (L.transform upper q₀ R₂ x u1 - u1)) = u2 - u1 := by
      ring
    rw [hid] at htri
    have hDu : ‖L.transform upper q₀ R₂ x u2 - L.transform upper q₀ R₂ x u1‖ =
        ‖L.transform upper q₀ R₁ x u1 - L.transform upper q₀ R₂ x u1‖ := by
      rw [hT2, hT1]
    rw [hDu] at htri
    have hbd : ‖u2 - u1‖ ≤ 4 / 3 * (K₀ * E) := by linarith
    have hKn : 4 / 3 * (K₀ * E) ≤
        Kn₀ ^ β * (C * (4 * L.stateRadius + 1)) * ((2 / L.stateRadius) ^ m + 2) * E := by
      rw [← hK₀]
      have hw0 : 0 ≤ (2 / L.stateRadius) ^ m := pow_nonneg (div_nonneg two_pos.le hs.le) m
      nlinarith [mul_nonneg hK₀0 hE0]
    calc ‖u1 - u2‖ = ‖u2 - u1‖ := norm_sub_rev _ _
      _ ≤ 4 / 3 * (K₀ * E) := hbd
      _ ≤ Kn₀ ^ β * (C * (4 * L.stateRadius + 1)) * ((2 / L.stateRadius) ^ m + 2) * E := hKn
      _ = Kn₀ ^ β * (C * (4 * L.stateRadius + 1)) * ((2 / L.stateRadius) ^ m + 2) *
          (1 + R₁) ^ (P₀ * β) * Real.exp (-(c₀ * β) * R₁) := by rw [hE]; ring

end Hilbert16.AdditiveA
