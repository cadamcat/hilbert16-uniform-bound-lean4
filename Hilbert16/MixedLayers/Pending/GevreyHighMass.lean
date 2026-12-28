import Hilbert16.MixedLayers.GeometricGevreyDefs
import Hilbert16.MixedLayers.SmallActualDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:737–768`.

Use T.coefficient and T.polynomial for each germ, adding its actual cone bound. Apply M.weighted_sum to the strict high-mass filter times1+the polynomial growth. hgrowth dominates its scalar eta-weighted terms by2*exp(a/8)*(sqrt eta)^mass. M.tail at rho/(4t) sums that tail, with log(sqrt eta)=-a/2; the resulting exponent is -a*rho/(8t). Norm comparison then bounds the complex high-mass error sum.
Constants: same geometric majorant and fixed scalar prefactor; no f-dependent constants. -/
theorem gevrey_high_mass_bound {I : Type*} (D : GeometricGevreyData I) (T : NormalizedTaylorCalculus)
    (M : GeometricMassCalculus I) (P : GeometricGevreyParameterFacts D)
    (hgrowth : ∀ (rho eta : ℝ), 0 < rho → 0 < eta → eta < 1 → ∀ (n : ℕ) (t : ℝ), 0 < t → ∀ J : ℕ, (J : ℝ) * t ≤ geometricGevreyCutoff rho eta →
      eta ^ n * (1 + (1 + (1 + (n : ℝ)) * t / rho) ^ J) ≤
        2 * Real.exp ((-Real.log eta) / 8) * (Real.sqrt eta) ^ n) :
    ∀ (f : I → ℂ → ℂ), GeometricGevreyFamily D f → ∀ h ∈ mixedSmallTransverse,
    ‖h‖ < geometricGevreySmallRadius D.radius → ∀ J : ℕ,
    (J : ℝ) * ‖h‖ ≤ geometricGevreyCutoff D.radius D.ratio →
    ‖∑' i : I, if D.radius / (4 * ‖h‖) < (D.mass i : ℝ) then
      f i h - gevreyTaylorPolynomial (f i) J h else 0‖ ≤
      (2 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) / (1 - Real.sqrt D.ratio)) *
        Real.exp (-((-Real.log D.ratio) * D.radius / 8) / ‖h‖) := by
  classical
  intro f hf h hh hsmall J hJhigh
  let t : ℝ := ‖h‖
  have ht : 0 < t := by
    dsimp [t]
    by_contra hn
    have hz : h = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt hn) (norm_nonneg h))
    subst h
    simpa [mixedSmallTransverse] using hh
  let cutoff : ℝ := D.radius / (4 * t)
  have hcutoff : 0 < cutoff := by
    dsimp [cutoff]
    exact div_pos D.radius_positive (by positivity)
  have hratio_sqrt : 0 < Real.sqrt D.ratio := Real.sqrt_pos.mpr D.ratio_positive
  have hratio_sqrt_lt : Real.sqrt D.ratio < 1 := by
    calc
      Real.sqrt D.ratio < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt D.ratio_positive) D.ratio_small
      _ = 1 := Real.sqrt_one
  let K : ℝ := 2 * Real.exp ((-Real.log D.ratio) / 8)
  let growth (m : ℕ) : ℝ := 1 + (1 + (m : ℝ)) * t / D.radius
  let g (m : ℕ) : ℝ := if cutoff < (m : ℝ) then 1 + growth m ^ J else 0
  let tailFn (m : ℕ) : ℝ := if cutoff < (m : ℝ) then Real.sqrt D.ratio ^ m else 0
  have hK : 0 ≤ K := by positivity
  have hgrowth_nonneg (m : ℕ) : 0 ≤ growth m := by
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hden : 0 < 1 + (m : ℝ) := by linarith
    have hfrac : 0 ≤ (1 + (m : ℝ)) * t / D.radius :=
      div_nonneg (mul_nonneg (le_of_lt hden) (le_of_lt ht)) (le_of_lt D.radius_positive)
    dsimp [growth]
    linarith
  have hg_nonneg (m : ℕ) : 0 ≤ g m := by
    dsimp [g]
    split_ifs with hm
    · exact add_nonneg (by norm_num) (pow_nonneg (hgrowth_nonneg m) _)
    · norm_num
  have htail := M.tail (Real.sqrt D.ratio) cutoff hratio_sqrt hratio_sqrt_lt
    (le_of_lt hcutoff)
  have htail_summable : Summable tailFn := by
    simpa only [tailFn] using htail.1
  have htail_majorant : Summable (fun m : ℕ => K * tailFn m) := htail_summable.mul_left K
  have hscalar_pointwise (m : ℕ) : D.ratio ^ m * g m ≤ K * tailFn m := by
    by_cases hm : cutoff < (m : ℝ)
    · have h := hgrowth D.radius D.ratio D.radius_positive D.ratio_positive D.ratio_small
        m t ht J hJhigh
      simpa [g, growth, tailFn, K, hm] using h
    · simp [g, tailFn, hm]
  have hscalar_summable : Summable (fun m : ℕ => D.ratio ^ m * g m) :=
    htail_majorant.of_nonneg_of_le
      (fun m => mul_nonneg (pow_nonneg (le_of_lt D.ratio_positive) _) (hg_nonneg m))
      hscalar_pointwise
  have hscalar_sum : (∑' m : ℕ, D.ratio ^ m * g m) ≤ K * ∑' m : ℕ, tailFn m := by
    calc
      (∑' m : ℕ, D.ratio ^ m * g m) ≤ ∑' m : ℕ, K * tailFn m :=
        Summable.tsum_le_tsum hscalar_pointwise hscalar_summable htail_majorant
      _ = K * ∑' m : ℕ, tailFn m := tsum_mul_left
  have hscalar_tail : (∑' m : ℕ, D.ratio ^ m * g m) ≤
      K * (Real.exp (Real.log (Real.sqrt D.ratio) * cutoff) / (1 - Real.sqrt D.ratio)) := by
    exact hscalar_sum.trans (mul_le_mul_of_nonneg_left htail.2 hK)
  have hweighted := M.weighted_sum D.mass D.majorant D.ratio D.fiberConstant
    D.nonnegative D.summable D.ratio_positive D.ratio_small
    (le_of_lt D.fiberConstant_positive) D.geometric g hg_nonneg hscalar_summable
  have hterm (i : I) :
      ‖if cutoff < (D.mass i : ℝ) then f i h - gevreyTaylorPolynomial (f i) J h else 0‖ ≤
        D.majorant i * g (D.mass i) := by
    by_cases hi : cutoff < (D.mass i : ℝ)
    · let R : ℝ := D.radius / (1 + (D.mass i : ℝ))
      have hden : 0 < 1 + (D.mass i : ℝ) := by positivity
      have hR : 0 < R := by
        dsimp [R]
        exact div_pos D.radius_positive hden
      have hC : 0 ≤ D.majorant i := D.nonnegative i
      have hcoeff : ∀ q, ‖gevreyTaylorCoefficient (f i) q‖ ≤ D.majorant i / R ^ q :=
        T.coefficient (f i) R (D.majorant i) hR hC (hf.analytic i) (hf.disk_bound i)
      have hpoly := T.polynomial (f i) R (D.majorant i) hR hC hcoeff J h
      have hratio : ‖h‖ / R = (1 + (D.mass i : ℝ)) * t / D.radius := by
        dsimp [R, t]
        field_simp [ne_of_gt D.radius_positive, ne_of_gt hden]
      rw [if_pos hi]
      calc
        ‖f i h - gevreyTaylorPolynomial (f i) J h‖ ≤
            ‖f i h‖ + ‖gevreyTaylorPolynomial (f i) J h‖ := norm_sub_le _ _
        _ ≤ D.majorant i + D.majorant i * (1 + ‖h‖ / R) ^ J :=
          add_le_add (hf.cone_bound i h hh) hpoly
        _ = D.majorant i * (1 + growth (D.mass i) ^ J) := by
          rw [hratio]
          simp [growth]
          ring
        _ = D.majorant i * g (D.mass i) := by simp [g, hi]
    · simp [hi, g]
  have hterms_norm : Summable (fun i : I =>
      ‖if cutoff < (D.mass i : ℝ) then f i h - gevreyTaylorPolynomial (f i) J h else 0‖) :=
    hweighted.1.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have hlogexp : Real.log (Real.sqrt D.ratio) * cutoff =
      -((-Real.log D.ratio) * D.radius / 8) / t := by
    rw [Real.log_sqrt (le_of_lt D.ratio_positive)]
    dsimp [cutoff]
    field_simp [ne_of_gt ht]
    <;> ring
  calc
    ‖∑' i : I, if cutoff < (D.mass i : ℝ) then
        f i h - gevreyTaylorPolynomial (f i) J h else 0‖ ≤
      ∑' i : I, ‖if cutoff < (D.mass i : ℝ) then
        f i h - gevreyTaylorPolynomial (f i) J h else 0‖ := norm_tsum_le_tsum_norm hterms_norm
    _ ≤ ∑' i : I, D.majorant i * g (D.mass i) :=
      hterms_norm.tsum_le_tsum hterm hweighted.1
    _ ≤ D.fiberConstant * ∑' m : ℕ, D.ratio ^ m * g m := hweighted.2
    _ ≤ D.fiberConstant * (K *
        (Real.exp (Real.log (Real.sqrt D.ratio) * cutoff) / (1 - Real.sqrt D.ratio))) :=
      mul_le_mul_of_nonneg_left hscalar_tail (le_of_lt D.fiberConstant_positive)
    _ = (2 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) /
        (1 - Real.sqrt D.ratio)) *
        Real.exp (-((-Real.log D.ratio) * D.radius / 8) / ‖h‖) := by
      rw [hlogexp]
      dsimp [K, t]
      ring

end Hilbert16.MixedLayers
