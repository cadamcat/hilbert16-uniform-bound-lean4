import Hilbert16.AdditiveA.FiberParts
import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalGraphGevrey
import Hilbert16.AdditiveA.FormalLateral
import Hilbert16.AdditiveA.FormalParts
import Hilbert16.AdditiveA.FormalSlopeGevrey
import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.AdditiveA.Pending.FiberCoeffAnalytic
import Hilbert16.AdditiveA.Pending.FiberCoeffBound
import Hilbert16.AdditiveA.Pending.FormalGraphAnalytic
import Hilbert16.AdditiveA.Pending.FormalSlopeAnalytic
import Hilbert16.AdditiveA.Pending.FormalTransformAnalytic
import Hilbert16.AdditiveA.Pending.FormalTransformZero
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalStateSlope
import Hilbert16.Blueprint.PrimitiveModels
/-! # The formal slow series on given small rooms -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `ρ₀ = min S.profileRadius (1 / 2)`, `η₀ = S.parameterRadius`,
`r₀ = S.stateRadius / 8`; the room `{‖profiles‖ < 4 ρ, ‖params - center‖ < 4 η}` is
`formalRoom S (4 ρ) (4 η) ⊆ formalRoom S (ρ₀ / 4) η₀`. Fields: `coefficient := formalCoeffs S`;
`leading_graph` by `formalGraph_zero`; `leading_fiber`: `formalTransform S 0 Y = id`
(`formalTransform_zero`), and `iteratedDeriv m id 0 = 0` for `m ≥ 2`; `leading_slope` by
`formalSlope_zero`; `analytic` from `formal_graph_analytic`, `formal_slope_analytic`,
`formal_fiber_coeff_analytic`. Gevrey: `formal_graph_gevrey`, `formal_slope_gevrey` (constants
`K_g`, `K_s` on `formalRoom S (ρ₀ / 2) η₀`), and `formal_fiber_coeff_bound` (constant `K_f`, factor
`(r₀ / 4) ^ (-m)`); per entry the constant `K_g`, `K_s`, `K_f * max 1 ((r₀ / 4) ^ (-m))`, and
`constant length entries := 1 + ∑ e, perEntry (entries e)`. `fiberRadius := r`,
`fiberMajorant j m := K_f ^ (j+1) j! / (r₀ / 4) ^ (m + 2)`; since `r ≤ r₀ / 8`, the sum is at most
`K_f ^ (j+1) j! ∑ (1/2) ^ (m+2) ≤ K_f ^ (j+1) j!` (`fiberConstant := K_f`).
`fiberCoefficient j y := formalTransform S j y.1 y.2`, analytic by `formal_transform_analytic`.
`fiber_expansion`: Taylor series of `u ↦ formalTransform S j x u` on `ball 0 (S.stateRadius / 4)`
(`Complex.hasSum_taylorSeries_on_ball`), drop the first two terms (`hasSum_nat_add_iff' 2`),
which are `formalGraph S j x` and `(if j = 0 then 1 else 0) * u` by `formal_transform_at_zero`. -/
private lemma formal_series_geometric_tail_le {K q : ℝ} (hK : 0 ≤ K) (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / 2) :
    Summable (fun m : ℕ => K * q ^ (m + 2)) ∧
      (∑' m : ℕ, K * q ^ (m + 2)) ≤ K := by
  have hq1 : q < 1 := hq.trans_lt (by norm_num)
  have hgeom : Summable (fun m : ℕ => q ^ m) := summable_geometric_of_lt_one hq0 hq1
  have heq : (fun m : ℕ => K * q ^ (m + 2)) =
      (fun m : ℕ => (K * q ^ 2) * q ^ m) := by
    funext m
    rw [pow_add]
    ring
  rw [heq]
  refine ⟨hgeom.mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, ← div_eq_mul_inv]
  have hden : 0 < 1 - q := by linarith
  rw [div_le_iff₀ hden]
  have hq2 : q ^ 2 ≤ 1 - q := by
    have h := mul_le_mul_of_nonneg_right hq hq0
    nlinarith
  nlinarith

/-- The formal slow series exists on every small profile, parameter and fiber
room, with the formal coefficients of the graph, fiber change and slope. -/
theorem exists_formal_series_of_radii (S : AdditiveASpec) {ρ η r : ℝ} (hρ : 0 < ρ)
    (hρS : 64 * ρ ≤ min S.profileRadius (1 / 2)) (hη : 0 < η) (hηS : 4 * η ≤ S.parameterRadius)
    (hr : 0 < r) (hrS : 64 * r ≤ S.stateRadius) :
    ∃ F : AdditiveAFormalSeries S, F.profileRadius = ρ ∧ F.parameterRadius = η ∧
      F.fiberRadius = r ∧ F.coefficient = formalCoeffs S := by
  let ρ₀ : ℝ := min S.profileRadius (1 / 2)
  let η₀ : ℝ := S.parameterRadius
  let r₀ : ℝ := S.stateRadius / 8
  have hρ₀ : 0 < ρ₀ := lt_min S.profileRadius_positive (by norm_num)
  have hρ₀S : ρ₀ ≤ S.profileRadius := min_le_left _ _
  have hρ₀1 : ρ₀ ≤ 1 / 2 := min_le_right _ _
  have hη₀ : 0 < η₀ := by simpa [η₀] using S.parameterRadius_positive
  have hη₀S : η₀ ≤ S.parameterRadius := by simp [η₀]
  have hr₀ : 0 < r₀ := by dsimp [r₀]; exact div_pos S.stateRadius_positive (by norm_num)
  have hr₀S : r₀ ≤ S.stateRadius / 8 := by simp [r₀]
  have hρ₀bound : 64 * ρ ≤ ρ₀ := by simpa [ρ₀] using hρS
  have hρquarter : 4 * ρ ≤ ρ₀ / 4 := by nlinarith [hρ₀bound, hρ₀]
  have hρhalf : 4 * ρ ≤ ρ₀ / 2 := by nlinarith [hρ₀bound, hρ₀]
  have hηbound : 4 * η ≤ η₀ := by simpa [η₀] using hηS
  have hroomQuarter {x : FormalPoint S} (hxρ :
      ‖fun i : Fin (S.slow.count + 1) => x (Fin.castAdd S.ordinaryDimension i)‖ < 4 * ρ)
      (hxη : ‖(fun i : Fin S.ordinaryDimension =>
        x (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ < 4 * η) :
      x ∈ formalRoom S (ρ₀ / 4) η₀ := by
    exact ⟨lt_of_lt_of_le hxρ hρquarter, lt_of_lt_of_le hxη hηbound⟩
  have hroomHalf {x : FormalPoint S} (hxρ :
      ‖fun i : Fin (S.slow.count + 1) => x (Fin.castAdd S.ordinaryDimension i)‖ < 4 * ρ)
      (hxη : ‖(fun i : Fin S.ordinaryDimension =>
        x (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ < 4 * η) :
      x ∈ formalRoom S (ρ₀ / 2) η₀ := by
    exact ⟨lt_of_lt_of_le hxρ hρhalf, lt_of_lt_of_le hxη hηbound⟩
  have hroomBase {x : FormalPoint S} (hxρ :
      ‖fun i : Fin (S.slow.count + 1) => x (Fin.castAdd S.ordinaryDimension i)‖ < 4 * ρ)
      (hxη : ‖(fun i : Fin S.ordinaryDimension =>
        x (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ < 4 * η) :
      x ∈ formalRoom S ρ₀ η₀ :=
    formalRoom_mono S (by linarith [hρ₀]) (hroomQuarter hxρ hxη)

  obtain ⟨K_g, hK_g, hgraphG⟩ :=
    formal_graph_gevrey S hρ₀ hρ₀S hρ₀1 hη₀ hη₀S
  obtain ⟨K_s, hK_s, hslopeG⟩ :=
    formal_slope_gevrey S hρ₀ hρ₀S hρ₀1 hη₀ hη₀S
  obtain ⟨K_f, hK_f, hfiberG⟩ :=
    formal_fiber_coeff_bound S hρ₀ hρ₀S hρ₀1 hη₀ hη₀S hr₀ hr₀S
  obtain ⟨-, hgraphA⟩ := formal_graph_analytic S hρ₀ hρ₀S hρ₀1 hη₀ hη₀S
  have hslopeA := formal_slope_analytic S hρ₀ hρ₀S hρ₀1 hη₀ hη₀S
  have hfiberA := formal_fiber_coeff_analytic S hρ₀ hρ₀S hρ₀1 hη₀ hη₀S

  let entryConstant : AdditiveASlowEntry → ℝ := fun e =>
    match e with
    | .graph => K_g
    | .fiber m _ => K_f * max 1 ((r₀ / 4)⁻¹ ^ m)
    | .slope => K_s
  let commonConstant (length : ℕ) (entries : Fin length → AdditiveASlowEntry) : ℝ :=
    1 + ∑ e : Fin length, entryConstant (entries e)
  let fiberCoefficient : ℕ → (FormalPoint S × ℂ) → ℂ :=
    fun j y => formalTransform S j y.1 y.2
  have hentryConstant_pos (e : AdditiveASlowEntry) : 0 < entryConstant e := by
    cases e with
    | graph => exact hK_g
    | fiber m hm => dsimp [entryConstant]; positivity
    | slope => exact hK_s
  have hentryConstant_nonneg (e : AdditiveASlowEntry) : 0 ≤ entryConstant e :=
    (hentryConstant_pos e).le
  have hcommon_pos (length : ℕ) (entries : Fin length → AdditiveASlowEntry) :
      0 < commonConstant length entries := by
    have hs : 0 ≤ ∑ e : Fin length, entryConstant (entries e) :=
      Finset.sum_nonneg fun e he => hentryConstant_nonneg (entries e)
    dsimp [commonConstant]
    linarith
  have hentry_le_common (length : ℕ) (entries : Fin length → AdditiveASlowEntry)
      (e : Fin length) : entryConstant (entries e) ≤ commonConstant length entries := by
    have hs := Finset.single_le_sum
      (f := fun i : Fin length => entryConstant (entries i))
      (fun i hi => hentryConstant_nonneg (entries i)) (Finset.mem_univ e)
    dsimp [commonConstant]
    linarith

  refine ⟨
    { profileRadius := ρ
      profileRadius_positive := hρ
      parameterRadius := η
      parameterRadius_positive := hη
      coefficient := formalCoeffs S
      leading_graph := by simp [formalCoeffs, formalGraph_zero]
      leading_fiber := by
        intro m hm x
        have hT : formalTransform S 0 x = id := by
          funext u
          exact formalTransform_zero S x u
        change iteratedDeriv m (formalTransform S 0 x) 0 / (m.factorial : ℂ) = 0
        rw [hT]
        have hmne : m ≠ 1 := by omega
        have hiter : iteratedDeriv m (id : ℂ → ℂ) 0 = 0 := by
          simp [iteratedDeriv_id, hmne]
        rw [hiter]
        simp
      leading_slope := by simp [formalCoeffs, formalSlope_zero]
      analytic := by
        intro e j x hx
        cases e with
        | graph =>
            exact (hgraphA j).mono (fun y hy => hroomBase hy.1 hy.2) x hx
        | fiber m hm =>
            simpa [formalCoeffs] using
              (hfiberA m j).mono (fun y hy => hroomBase hy.1 hy.2) x hx
        | slope =>
            simpa [formalCoeffs] using
              (hslopeA j).mono (fun y hy => hroomBase hy.1 hy.2) x hx
      constant := commonConstant
      constant_positive := hcommon_pos
      gevrey := by
        intro length entries e j x hxρ hxη
        have hxhalf := hroomHalf hxρ hxη
        have hxquarter := hroomQuarter hxρ hxη
        have hper : ‖formalCoeffs S (entries e) j x‖ ≤
            entryConstant (entries e) ^ (j + 1) * (j.factorial : ℝ) := by
          cases he : entries e with
          | graph =>
              have h := (hgraphG j x hxhalf).1
              simpa [formalCoeffs, entryConstant, he] using h
          | fiber m hm =>
              have h := hfiberG j m x hxquarter
              have hq : 0 ≤ (r₀ / 4)⁻¹ ^ m := by positivity
              have hM1 : 1 ≤ max 1 ((r₀ / 4)⁻¹ ^ m) := le_max_left _ _
              have hMq : (r₀ / 4)⁻¹ ^ m ≤ max 1 ((r₀ / 4)⁻¹ ^ m) := le_max_right _ _
              have hMpow : (r₀ / 4)⁻¹ ^ m ≤
                  max 1 ((r₀ / 4)⁻¹ ^ m) ^ (j + 1) := by
                calc
                  (r₀ / 4)⁻¹ ^ m ≤ max 1 ((r₀ / 4)⁻¹ ^ m) := hMq
                  _ = max 1 ((r₀ / 4)⁻¹ ^ m) ^ 1 := by simp
                  _ ≤ max 1 ((r₀ / 4)⁻¹ ^ m) ^ (j + 1) :=
                    pow_le_pow_right₀ hM1 (by omega)
              have hcoef : ‖formalCoeffs S (.fiber m hm) j x‖ ≤
                  K_f ^ (j + 1) * (j.factorial : ℝ) * (r₀ / 4)⁻¹ ^ m := by
                have h' : ‖formalCoeffs S (.fiber m hm) j x‖ ≤
                    K_f ^ (j + 1) * (j.factorial : ℝ) / (r₀ / 4) ^ m := by
                  simpa [formalCoeffs] using h
                calc
                  ‖formalCoeffs S (.fiber m hm) j x‖ ≤
                      K_f ^ (j + 1) * (j.factorial : ℝ) / (r₀ / 4) ^ m := h'
                  _ = K_f ^ (j + 1) * (j.factorial : ℝ) * (r₀ / 4)⁻¹ ^ m := by
                    rw [div_eq_mul_inv, inv_pow]
              calc
                ‖formalCoeffs S (.fiber m hm) j x‖ ≤
                    K_f ^ (j + 1) * (j.factorial : ℝ) * (r₀ / 4)⁻¹ ^ m := hcoef
                _ ≤ (K_f * max 1 ((r₀ / 4)⁻¹ ^ m)) ^ (j + 1) *
                    (j.factorial : ℝ) := by
                  have hfact : 0 ≤ (j.factorial : ℝ) := by positivity
                  calc
                    K_f ^ (j + 1) * (j.factorial : ℝ) * (r₀ / 4)⁻¹ ^ m ≤
                        K_f ^ (j + 1) * (j.factorial : ℝ) *
                          max 1 ((r₀ / 4)⁻¹ ^ m) ^ (j + 1) :=
                      mul_le_mul_of_nonneg_left hMpow (by positivity)
                    _ = (K_f * max 1 ((r₀ / 4)⁻¹ ^ m)) ^ (j + 1) *
                        (j.factorial : ℝ) := by rw [mul_pow]; ring
          | slope =>
              have h := hslopeG j x hxhalf
              simpa [formalCoeffs, entryConstant, he] using h
        have hpow := pow_le_pow_left₀ (hentryConstant_nonneg (entries e))
          (hentry_le_common length entries e) (j + 1)
        calc
          ‖formalCoeffs S (entries e) j x‖ ≤
              entryConstant (entries e) ^ (j + 1) * (j.factorial : ℝ) := hper
          _ ≤ commonConstant length entries ^ (j + 1) * (j.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
      fiberRadius := r
      fiberRadius_positive := hr
      fiberMajorant := fun j m =>
        K_f ^ (j + 1) * (j.factorial : ℝ) / (r₀ / 4) ^ (m + 2)
      fiberMajorant_nonnegative := by
        intro j m
        positivity
      fiber_majorizes := by
        intro j m x hxρ hxη
        have h := hfiberG j (m + 2) x (hroomQuarter hxρ hxη)
        simpa [formalCoeffs, fiberMajorant] using h
      fiber_summable := by
        intro j
        let A : ℝ := K_f ^ (j + 1) * (j.factorial : ℝ)
        let q : ℝ := r / (r₀ / 4)
        have hq0 : 0 ≤ q := by dsimp [q]; positivity
        have hqhalf : q ≤ 1 / 2 := by
          dsimp [q, r₀]
          rw [div_le_iff₀ (by positivity)]
          nlinarith [hrS, S.stateRadius_positive]
        have hA : 0 ≤ A := by dsimp [A]; positivity
        have hgeo := formal_series_geometric_tail_le hA hq0 hqhalf
        have heq : (fun m =>
            (K_f ^ (j + 1) * (j.factorial : ℝ) / (r₀ / 4) ^ (m + 2)) * r ^ (m + 2)) =
            (fun m => A * q ^ (m + 2)) := by
          funext m
          change (A / (r₀ / 4) ^ (m + 2)) * r ^ (m + 2) =
            A * (r / (r₀ / 4)) ^ (m + 2)
          rw [div_pow]
          ring_nf
          simp only [inv_inv]
          ring_nf
        rw [heq]
        exact hgeo.1
      fiberConstant := K_f
      fiberConstant_positive := hK_f
      fiber_gevrey := by
        intro j
        let A : ℝ := K_f ^ (j + 1) * (j.factorial : ℝ)
        let q : ℝ := r / (r₀ / 4)
        have hq0 : 0 ≤ q := by dsimp [q]; positivity
        have hqhalf : q ≤ 1 / 2 := by
          dsimp [q, r₀]
          rw [div_le_iff₀ (by positivity)]
          nlinarith [hrS, S.stateRadius_positive]
        have hA : 0 ≤ A := by dsimp [A]; positivity
        have hgeo := formal_series_geometric_tail_le hA hq0 hqhalf
        have heq : (fun m =>
            (K_f ^ (j + 1) * (j.factorial : ℝ) / (r₀ / 4) ^ (m + 2)) * r ^ (m + 2)) =
            (fun m => A * q ^ (m + 2)) := by
          funext m
          change (A / (r₀ / 4) ^ (m + 2)) * r ^ (m + 2) =
            A * (r / (r₀ / 4)) ^ (m + 2)
          rw [div_pow]
          ring_nf
          simp only [inv_inv]
          ring_nf
        rw [heq]
        simpa [A] using hgeo.2
      fiberCoefficient := fiberCoefficient
      fiber_analytic := by
        intro j y hy
        have hsub : y.2 ∈ ball (0 : ℂ) (S.stateRadius / 4) := by
          rw [Metric.mem_ball, dist_zero_right]
          have hyu := hy.2.2
          nlinarith [hrS, S.stateRadius_positive]
        have hmono :
            {y : FormalPoint S × ℂ | ‖fun i : Fin (S.slow.count + 1) =>
                y.1 (Fin.castAdd S.ordinaryDimension i)‖ < 4 * ρ ∧
              ‖(fun i : Fin S.ordinaryDimension =>
                y.1 (Fin.natAdd (S.slow.count + 1) i)) -
                complexify S.parameterCenter‖ < 4 * η ∧ ‖y.2‖ < r} ⊆
              formalRoom S ρ₀ η₀ ×ˢ ball 0 (S.stateRadius / 4) := by
          intro z hz
          exact ⟨hroomBase hz.1 hz.2.1,
            by
              rw [Metric.mem_ball, dist_zero_right]
              nlinarith [hrS, S.stateRadius_positive, hz.2.2]⟩
        have han :=
          (formal_transform_analytic S hρ₀ hρ₀S hρ₀1 hη₀ hη₀S j).1.mono hmono
        simpa [fiberCoefficient] using han y hy
      fiber_expansion := by
        intro j x u hxρ hxη hu
        have hx := hroomBase hxρ hxη
        have hdiff : DifferentiableOn ℂ (formalTransform S j x) (ball 0 r) := by
          intro z hz
          have hz' : z ∈ ball (0 : ℂ) (S.stateRadius / 4) := by
            rw [Metric.mem_ball, dist_zero_right] at hz ⊢
            nlinarith [hrS, S.stateRadius_positive]
          exact ((formal_transform_analytic S hρ₀ hρ₀S hρ₀1 hη₀ hη₀S j).1
            (x, z) ⟨hx, hz'⟩).along_snd.differentiableAt.differentiableWithinAt
        let c : ℕ → ℂ := fun m =>
          iteratedDeriv m (formalTransform S j x) 0 / (m.factorial : ℂ)
        have hTaylor : HasSum (fun m => c m * u ^ m) (formalTransform S j x u) := by
          have ht := Complex.hasSum_taylorSeries_on_ball hdiff (z := u) (by simpa using hu)
          convert ht using 1
          funext m
          simp only [c, sub_zero, smul_eq_mul]
          ring
        have hzero := formal_transform_at_zero S hρ₀ hρ₀S hρ₀1 hη₀ hη₀S j x hx
        have hc0 : c 0 = formalGraph S j x := by
          simpa [c] using hzero.1
        have hc1 : c 1 = if j = 0 then 1 else 0 := by
          simpa [c] using hzero.2
        have htail := (hasSum_nat_add_iff' 2).mpr hTaylor
        have htail' :
            HasSum
              (fun m => formalCoeffs S (.fiber (m + 2) (by omega)) j x * u ^ (m + 2))
              (formalTransform S j x u - formalGraph S j x - if j = 0 then u else 0) := by
          convert htail using 1
          · funext m
            simp [formalCoeffs, c]
          · simp [Finset.sum_range_succ, hc0, hc1]
            by_cases hj : j = 0 <;> simp [hj] <;> ring
        simpa [fiberCoefficient, formalCoeffs] using htail'
    }, rfl, rfl, rfl, rfl⟩

end Hilbert16.AdditiveA
