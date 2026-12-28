import Mathlib.Analysis.Complex.CauchyIntegral
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionCostValues
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionMultiplicity
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionOutsideProduct
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Coefficients of a partial fraction decomposition
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex Hilbert16.Blueprint.Elimination Filter
open scoped BigOperators Topology

private def partialFractionRegularPart {r : ℕ} (a : Fin (r + 1) → ℂ)
    (c : ℂ → ℕ → ℂ) (v t : ℂ) : ℂ :=
  ∑ u ∈ (convolutionCostValues a).erase v,
    ∑ q ∈ Finset.Icc 1 (convolutionMultiplicity a u),
      c u q * ((t - v + u) ^ q)⁻¹

private lemma partialFractionRegularPart_analyticAt {r : ℕ} (a : Fin (r + 1) → ℂ)
    (c : ℂ → ℕ → ℂ) (v : ℂ) :
    AnalyticAt ℂ (partialFractionRegularPart a c v) 0 := by
  classical
  unfold partialFractionRegularPart
  refine Finset.analyticAt_fun_sum _ ?_
  intro u hu
  refine Finset.analyticAt_fun_sum _ ?_
  intro q hq
  have huv : u ≠ v := (Finset.mem_erase.mp hu).1
  have hden : (0 : ℂ) - v + u ≠ 0 := by
    intro hz
    apply huv
    calc
      u = v + (0 - v + u) := by ring
      _ = v := by rw [hz, add_zero]
  have hlin : AnalyticAt ℂ (fun t : ℂ => t - v + u) 0 := by fun_prop
  have hinv : AnalyticAt ℂ (fun t : ℂ => ((t - v + u) ^ q)⁻¹) 0 := by
    apply AnalyticAt.inv
    · exact hlin.pow q
    · simpa using pow_ne_zero q hden
  exact (analyticAt_const).mul hinv

private lemma convolutionOutsideProduct_analyticAt {r : ℕ}
    (a : Fin (r + 1) → ℂ) (v : ℂ) :
    AnalyticAt ℂ (convolutionOutsideProduct a v) 0 := by
  classical
  unfold convolutionOutsideProduct
  refine Finset.analyticAt_fun_prod _ ?_
  intro j hj
  by_cases h : a j = v
  · simpa [h] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) 0)
  · have hden : (0 : ℂ) + a j - v ≠ 0 := by
      simpa using (sub_ne_zero.mpr h)
    have hlin : AnalyticAt ℂ (fun t : ℂ => t + a j - v) 0 := by fun_prop
    have hinv : AnalyticAt ℂ (fun t : ℂ => (t + a j - v)⁻¹) 0 := by
      apply AnalyticAt.inv hlin
      simpa using hden
    simpa [h] using hinv

private lemma convolutionOutsideProduct_shift_mul {r : ℕ}
    (a : Fin (r + 1) → ℂ) (v t : ℂ) (ht : t ≠ 0) :
    t ^ convolutionMultiplicity a v * (∏ j, (t - v + a j)⁻¹) =
      convolutionOutsideProduct a v t := by
  classical
  have houtside : convolutionOutsideProduct a v t =
      ∏ j ∈ Finset.univ with a j ≠ v, (t + a j - v)⁻¹ := by
    unfold convolutionOutsideProduct
    rw [Finset.prod_ite]
    simp
  have hfac : (∏ j, (t - v + a j)⁻¹) =
      (t⁻¹) ^ convolutionMultiplicity a v *
        (∏ j ∈ Finset.univ with a j ≠ v, (t + a j - v)⁻¹) := by
    calc
      (∏ j, (t - v + a j)⁻¹) =
          ∏ j, if a j = v then t⁻¹ else (t + a j - v)⁻¹ := by
        apply Finset.prod_congr rfl
        intro j hj
        by_cases h : a j = v
        · simp [h]
        · simp [h]
          ring
      _ = (∏ j ∈ Finset.univ with a j = v, t⁻¹) *
          (∏ j ∈ Finset.univ with a j ≠ v, (t + a j - v)⁻¹) := by
        rw [Finset.prod_ite]
      _ = _ := by
        rw [show (∏ j ∈ Finset.univ with a j = v, (t⁻¹ : ℂ)) =
          (t⁻¹) ^ convolutionMultiplicity a v by
            simp [convolutionMultiplicity]]
  calc
    t ^ convolutionMultiplicity a v * (∏ j, (t - v + a j)⁻¹) =
        (t * t⁻¹) ^ convolutionMultiplicity a v *
          (∏ j ∈ Finset.univ with a j ≠ v, (t + a j - v)⁻¹) := by
      calc
        _ = t ^ convolutionMultiplicity a v *
            ((t⁻¹) ^ convolutionMultiplicity a v *
              (∏ j ∈ Finset.univ with a j ≠ v, (t + a j - v)⁻¹)) := by rw [hfac]
        _ = (t ^ convolutionMultiplicity a v * (t⁻¹) ^ convolutionMultiplicity a v) *
            (∏ j ∈ Finset.univ with a j ≠ v, (t + a j - v)⁻¹) := by rw [mul_assoc]
        _ = _ := by rw [← mul_pow]
    _ = convolutionOutsideProduct a v t := by
      rw [mul_inv_cancel₀ ht, one_pow, one_mul, ← houtside]

/- Proof sketch. Put `m := convolutionMultiplicity a v` and `O := convolutionOutsideProduct a v`.
For small `t ≠ 0`, every `t - v + a j ≠ 0` and `O t = t ^ m * ∏ j, (t - v + a j)⁻¹`
(the factors with `a j = v` are `t⁻¹`). Insert `hc` at `s = t - v`:
`O t = ∑ k ∈ Icc 1 m, c v k * t ^ (m - k) + t ^ m * ψ t`, where `ψ` collects the terms of the
other values and is analytic at `0`. Both sides are analytic at `0` (`O` is a product of
inverses of nonvanishing affine functions near `0`), so they agree on a neighborhood of
`0` (continuity at `0`), hence have the same `iteratedDeriv` at `0`
(`Filter.EventuallyEq.iteratedDeriv_eq`). At order `i = m - k < m`, `t ^ m * ψ t` contributes
zero and the polynomial contributes `i ! * c v k` (e.g. via `HasFPowerSeriesAt` coefficients,
`HasFPowerSeriesAt.factorial_smul`, or Leibniz `iteratedDeriv` of products). -/
/-- The coefficients of a partial fraction decomposition are the Taylor
coefficients of the outside product. -/
theorem partialFraction_coeff_eq (r : ℕ) (a : Fin (r + 1) → ℂ) (c : ℂ → ℕ → ℂ)
    (hc : ∀ s : ℂ, (∀ j, s + a j ≠ 0) →
      ∏ j, (s + a j)⁻¹ = ∑ v ∈ convolutionCostValues a,
        ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v), c v k * ((s + v) ^ k)⁻¹)
    (v : ℂ) (hv : v ∈ convolutionCostValues a) (k : ℕ) (hk : k ∈ Finset.Icc 1 (convolutionMultiplicity a v)) :
    c v k = iteratedDeriv (convolutionMultiplicity a v - k) (convolutionOutsideProduct a v) 0 /
      ((convolutionMultiplicity a v - k).factorial : ℂ) := by
  classical
  let m := convolutionMultiplicity a v
  let n := m - k
  let P : ℂ → ℂ := fun t =>
    ∑ q ∈ Finset.Icc 1 m, c v q * t ^ (m - q)
  let ψ : ℂ → ℂ := partialFractionRegularPart a c v
  let G : ℂ → ℂ := fun t => P t + t ^ m * ψ t
  have hk' : k ∈ Finset.Icc 1 m := by simpa [m] using hk
  have hkhi : k ≤ m := (Finset.mem_Icc.mp hk').2
  have hnlt : n < m := by
    dsimp [n, m]
    have hklo := (Finset.mem_Icc.mp hk).1
    have hkhi := (Finset.mem_Icc.mp hk).2
    omega
  have hψ : AnalyticAt ℂ ψ 0 := partialFractionRegularPart_analyticAt a c v
  have hP : AnalyticAt ℂ P 0 := by
    dsimp [P]
    refine Finset.analyticAt_fun_sum _ ?_
    intro q hq
    fun_prop
  have hG : AnalyticAt ℂ G 0 := by
    dsimp [G]
    exact hP.add ((analyticAt_id.pow m).mul hψ)
  have hO : AnalyticAt ℂ (convolutionOutsideProduct a v) 0 :=
    convolutionOutsideProduct_analyticAt a v
  have hden : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ j, t - v + a j ≠ 0 := by
    rw [eventually_all]
    intro j
    by_cases h : a j = v
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [h] using ht
    · have hval : (0 : ℂ) - v + a j ≠ 0 := by
        intro hz
        apply h
        calc
          a j = v + (0 - v + a j) := by ring
          _ = v := by rw [hz, add_zero]
      have hlin : ContinuousAt (fun t : ℂ => t - v + a j) 0 := by fun_prop
      exact (hlin.eventually_ne hval).filter_mono nhdsWithin_le_nhds
  have heq : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      convolutionOutsideProduct a v t = G t := by
    filter_upwards [self_mem_nhdsWithin, hden] with t ht0 htden
    have ht : t ≠ 0 := by simpa using ht0
    have hfrac := hc (t - v) (by intro j; exact htden j)
    have hprod : t ^ m * (∏ j, (t - v + a j)⁻¹) =
        convolutionOutsideProduct a v t := by
      simpa [m] using convolutionOutsideProduct_shift_mul a v t ht
    let f : ℂ → ℂ := fun u =>
      ∑ q ∈ Finset.Icc 1 (convolutionMultiplicity a u),
        c u q * ((t - v + u) ^ q)⁻¹
    have hsplit : (∑ u ∈ convolutionCostValues a, f u) =
        f v + ∑ u ∈ (convolutionCostValues a).erase v, f u := by
      calc
        (∑ u ∈ convolutionCostValues a, f u) =
            (∑ u ∈ (convolutionCostValues a).erase v, f u) + f v :=
          (Finset.sum_erase_add _ _ hv).symm
        _ = f v + ∑ u ∈ (convolutionCostValues a).erase v, f u := by ac_rfl
    have hpow (q : ℕ) (hq : q ∈ Finset.Icc 1 m) :
        t ^ m * (t ^ q)⁻¹ = t ^ (m - q) := by
      have hqle : q ≤ m := (Finset.mem_Icc.mp hq).2
      have hp : t ^ m = t ^ (m - q) * t ^ q := by
        rw [← pow_add, Nat.sub_add_cancel hqle]
      calc
        t ^ m * (t ^ q)⁻¹ = (t ^ (m - q) * t ^ q) * (t ^ q)⁻¹ := by rw [hp]
        _ = t ^ (m - q) := by
          rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero q ht), mul_one]
    have hsing : t ^ m * f v = P t := by
      dsimp [f, P]
      rw [show t - v + v = t by ring, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      calc
        t ^ m * (c v q * (t ^ q)⁻¹) = c v q * (t ^ m * (t ^ q)⁻¹) := by ring
        _ = c v q * t ^ (m - q) := by rw [hpow q hq]
    have hrest : t ^ m * (∑ u ∈ (convolutionCostValues a).erase v, f u) =
        t ^ m * ψ t := by
      rfl
    have hsum : t ^ m * (∑ u ∈ convolutionCostValues a, f u) =
        P t + t ^ m * ψ t := by
      rw [hsplit, mul_add, hsing, hrest]
    calc
      convolutionOutsideProduct a v t =
          t ^ m * (∏ j, (t - v + a j)⁻¹) := hprod.symm
      _ = t ^ m * (∑ u ∈ convolutionCostValues a, f u) := by
        exact congrArg (fun z : ℂ => t ^ m * z) hfrac
      _ = P t + t ^ m * ψ t := hsum
      _ = G t := rfl
  have heq_nhds : convolutionOutsideProduct a v =ᶠ[𝓝 (0 : ℂ)] G :=
    (hO.frequently_eq_iff_eventually_eq hG).mp heq.frequently
  have hPsum : iteratedDeriv n P 0 =
      ∑ q ∈ Finset.Icc 1 m,
        iteratedDeriv n (fun t : ℂ => c v q * t ^ (m - q)) 0 := by
    dsimp [P]
    apply iteratedDeriv_fun_sum
    intro q hq
    fun_prop
  have hterm (q : ℕ) :
      iteratedDeriv n (fun t : ℂ => c v q * t ^ (m - q)) 0 =
        c v q * (if n = m - q then ((m - q).factorial : ℂ) else 0) := by
    rw [iteratedDeriv_const_mul (c v q) (by fun_prop)]
    rw [iteratedDeriv_fun_pow_zero]
    simp
  have hPderiv : iteratedDeriv n P 0 = (n.factorial : ℂ) * c v k := by
    rw [hPsum]
    calc
      (∑ q ∈ Finset.Icc 1 m,
          iteratedDeriv n (fun t : ℂ => c v q * t ^ (m - q)) 0) =
          ∑ q ∈ Finset.Icc 1 m,
            if q = k then (n.factorial : ℂ) * c v k else 0 := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [hterm q]
        by_cases hqk : q = k
        · subst q
          simp [n]
          ring
        · have hneq : n ≠ m - q := by
            intro heq
            apply hqk
            dsimp [n] at heq
            have hqhi := (Finset.mem_Icc.mp hq).2
            omega
          simp [hqk, hneq]
      _ = (n.factorial : ℂ) * c v k := by simp [hk']
  have hrem : iteratedDeriv n (fun t : ℂ => t ^ m * ψ t) 0 = 0 := by
    rw [iteratedDeriv_fun_mul (by fun_prop) hψ.contDiffAt]
    apply Finset.sum_eq_zero
    intro i hi
    have hil : i ≤ n := by
      have := Finset.mem_range.mp hi
      omega
    have him : i < m := lt_of_le_of_lt hil hnlt
    have hpow : iteratedDeriv i (fun t : ℂ => t ^ m) 0 = 0 := by
      rw [iteratedDeriv_fun_pow_zero]
      simp [ne_of_lt him]
    simp [hpow]
  have hGderiv : iteratedDeriv n G 0 = (n.factorial : ℂ) * c v k := by
    calc
      iteratedDeriv n G 0 =
          iteratedDeriv n (P + (fun t : ℂ => t ^ m * ψ t)) 0 := by rfl
      _ = iteratedDeriv n P 0 + iteratedDeriv n (fun t : ℂ => t ^ m * ψ t) 0 :=
        iteratedDeriv_add hP.contDiffAt ((analyticAt_id.pow m).mul hψ).contDiffAt
      _ = (n.factorial : ℂ) * c v k := by rw [hPderiv, hrem]; ring
  have hderiv := heq_nhds.iteratedDeriv_eq n
  rw [hderiv, hGderiv]
  have hfact : ((convolutionMultiplicity a v - k).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (convolutionMultiplicity a v - k)
  field_simp [hfact]
  ring

end Hilbert16.MixedLayers
