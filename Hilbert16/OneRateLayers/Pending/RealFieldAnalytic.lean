import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PassageSetup
/-!
# Real analyticity of the original layer field
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Filter
open scoped Topology

/-! The complex exponential is the limit of its Taylor polynomials. Its power series at the
origin has infinite radius, so it is analytic on `ℂ`, and the real exponential is the real
part of that series along `ℝ`. -/

private theorem cauSeq_tendsto_limit (f : CauSeq ℂ (‖·‖)) :
    Tendsto (f : ℕ → ℂ) atTop (𝓝 (CauSeq.lim f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := CauSeq.equiv_lim f ε hε
  refine ⟨N, fun b hb => ?_⟩
  rw [dist_eq_norm]
  have hNb := hN b hb
  rw [CauSeq.sub_apply, CauSeq.const_apply] at hNb
  exact hNb

private theorem summable_norm_exp_series (z : ℂ) :
    Summable fun m : ℕ => ‖z ^ m / m.factorial‖ := by
  by_cases hz : z = 0
  · refine Summable.of_norm_bounded_eventually_nat (g := fun _ : ℕ => (0 : ℝ)) summable_zero ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm0 : m ≠ 0 := ne_of_gt hm
    simp only [hz, zero_pow hm0, zero_div, norm_zero]
    exact le_rfl
  · refine summable_of_ratio_test_tendsto_lt_one (l := (0 : ℝ)) zero_lt_one
      (Eventually.of_forall fun m => ?_) ?_
    · rw [norm_ne_zero_iff]
      exact div_ne_zero (pow_ne_zero m hz)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    · have hratio : ∀ m : ℕ, ‖z ^ (m + 1) / (Nat.factorial (m + 1) : ℂ)‖ /
          ‖z ^ m / (Nat.factorial m : ℂ)‖ = ‖z‖ / ((m : ℝ) + 1) := by
        intro m
        have hfac : (Nat.factorial (m + 1) : ℝ) =
            ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          rfl
        rw [norm_div, norm_div, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
          pow_succ, hfac]
        field_simp [norm_ne_zero_iff.mpr hz, Nat.factorial_ne_zero]
      simp_rw [norm_norm, hratio]
      have hshift : Tendsto (fun m : ℕ => ‖z‖ / (↑(m + 1) : ℝ)) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat ‖z‖)
      simpa [Nat.cast_add, Nat.cast_one] using hshift

private theorem complex_exp_hasSum (z : ℂ) :
    HasSum (fun m : ℕ => z ^ m / m.factorial) (Complex.exp z) := by
  have hlim : Tendsto (Complex.exp' z : ℕ → ℂ) atTop (𝓝 (CauSeq.lim (Complex.exp' z))) :=
    cauSeq_tendsto_limit (Complex.exp' z)
  have hfun : (Complex.exp' z : ℕ → ℂ) =
      fun n => ∑ m ∈ Finset.range n, z ^ m / m.factorial := by
    ext n
    rfl
  rw [hfun] at hlim
  have hdef : CauSeq.lim (Complex.exp' z) = Complex.exp z := by
    rw [Complex.exp]
  rw [hdef] at hlim
  exact (hasSum_iff_tendsto_nat_of_summable_norm (summable_norm_exp_series z)).2 hlim

private theorem inv_factorial_norm_ratio (n : ℕ) :
    ‖((n.succ).factorial : ℂ)⁻¹‖ / ‖(n.factorial : ℂ)⁻¹‖ = 1 / ((n : ℝ) + 1) := by
  have hfac : (n.succ).factorial = n.succ * n.factorial := Nat.factorial_succ n
  rw [norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast, hfac, Nat.cast_mul,
    inv_div_inv, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
  field_simp [Nat.factorial_ne_zero]

private theorem complex_exp_series_radius :
    (FormalMultilinearSeries.ofScalars ℂ (fun n => (n.factorial : ℂ)⁻¹)).radius = ⊤ :=
  FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℂ
    (fun n => (n.factorial : ℂ)⁻¹)
    (Eventually.of_forall fun n =>
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
    (by
      simp_rw [inv_factorial_norm_ratio]
      exact tendsto_one_div_add_atTop_nhds_zero_nat)

private theorem complex_exp_hasFPowerSeriesOnBall :
    HasFPowerSeriesOnBall Complex.exp
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (n.factorial : ℂ)⁻¹)) 0 ⊤ := by
  refine ⟨le_of_eq complex_exp_series_radius.symm, ENNReal.zero_lt_top, ?_⟩
  intro y _
  rw [zero_add]
  refine HasSum.congr_fun (complex_exp_hasSum y) ?_
  intro n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, div_eq_mul_inv,
    mul_comm (y ^ n)]

private theorem analyticAt_complex_exp (z : ℂ) : AnalyticAt ℂ Complex.exp z :=
  complex_exp_hasFPowerSeriesOnBall.analyticAt_of_mem <| by
    rw [Metric.mem_eball, edist_comm]
    exact edist_lt_top 0 z

private theorem analyticAt_real_exp (t : ℝ) : AnalyticAt ℝ Real.exp t :=
  (Complex.reCLM.analyticAt _).comp
    (((analyticAt_complex_exp (t : ℂ)).restrictScalars (𝕜 := ℝ)).comp
      (Complex.ofRealCLM.analyticAt t))

private theorem analyticAt_mul_exp_mul (a c : ℝ) (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ)
    (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => a * Real.exp (c * g y)) x := by
  have hlin : AnalyticAt ℝ ((fun _ : ℝ × ℝ => c) * g) x :=
    analyticAt_const.mul hg
  have hexp : AnalyticAt ℝ (Real.exp ∘ ((fun _ : ℝ × ℝ => c) * g)) x :=
    (analyticAt_real_exp (c * g x)).comp_of_eq hlin (by simp [Pi.mul_apply])
  have hmul : AnalyticAt ℝ
      ((fun _ : ℝ × ℝ => a) * (Real.exp ∘ ((fun _ : ℝ × ℝ => c) * g))) x :=
    analyticAt_const.mul hexp
  have hfun : (fun y => a * Real.exp (c * g y)) =
      (fun _ : ℝ × ℝ => a) * (Real.exp ∘ ((fun _ : ℝ × ℝ => c) * g)) := by
    ext y
    simp [Function.comp_apply, Pi.mul_apply]
  rw [hfun]
  exact hmul

private theorem complexify_fin_append {m n : ℕ} (x : Space m) (y : Space n) :
    complexify (Fin.append x y) = Fin.append (complexify x) (complexify y) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [complexify, Fin.append_left]
  · simp [complexify, Fin.append_right]

private theorem complexify_const_fin1 (a : ℝ) :
    complexify (fun _ : Fin 1 => a) = fun _ : Fin 1 => (a : ℂ) := by
  funext i
  simp [complexify]

private theorem basePoint_eq_complexify {n : ℕ} (t z : ℝ) (η : Space n) :
    basePoint (t : ℂ) (z : ℂ) (complexify η) =
      complexify (Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => z)) η) := by
  simp [basePoint, complexify_fin_append, complexify_const_fin1]

private theorem layerPoint_eq_complexify (S : LayerSpec) (t z : ℝ)
    (E : Space S.left.count) (H : Space S.right.count) (η : Space S.ordinaryDimension) :
    layerPoint S (t : ℂ) (complexify E) (complexify H) (z : ℂ) (complexify η) =
      complexify (Fin.append (Fin.append (Fin.append
        (Fin.append (fun _ : Fin 1 => t) E) H) (fun _ : Fin 1 => z)) η) := by
  simp [layerPoint, complexify_fin_append, complexify_const_fin1]

private theorem analyticAt_complexify {n : ℕ} (x : Space n) :
    AnalyticAt ℝ (complexify : Space n → ComplexSpace n) x := by
  apply AnalyticAt.pi
  intro k
  exact (Complex.ofRealCLM.analyticAt _).comp
    ((ContinuousLinearMap.proj (R := ℝ) k).analyticAt x)

private theorem analyticAt_append_real {m n : ℕ} {f : ℝ × ℝ → Space m} {g : ℝ × ℝ → Space n}
    {x : ℝ × ℝ} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => Fin.append (f y) (g y)) x := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hf) j
  · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hg) j

private theorem analyticAt_baseArgs {n : ℕ} (η : Space n) (x : ℝ × ℝ) :
    AnalyticAt ℝ (fun y : ℝ × ℝ =>
      Fin.append (Fin.append (fun _ : Fin 1 => y.1) (fun _ : Fin 1 => y.2)) η) x := by
  refine analyticAt_append_real (analyticAt_append_real ?_ ?_) analyticAt_const
  · apply AnalyticAt.pi
    intro _
    exact analyticAt_fst
  · apply AnalyticAt.pi
    intro _
    exact analyticAt_snd

private theorem analyticAt_layerArgs (S : LayerSpec) (q : ℝ) (e : Space S.left.count)
    (d : Space S.right.count) (η : Space S.ordinaryDimension) (x : ℝ × ℝ) :
    AnalyticAt ℝ (fun y : ℝ × ℝ =>
      Fin.append (Fin.append (Fin.append
        (Fin.append (fun _ : Fin 1 => y.1) (layerProfiles S.left q y.1 e))
          (layerProfiles S.right q (1 - y.1) d))
        (fun _ : Fin 1 => y.2)) η) x := by
  refine analyticAt_append_real (analyticAt_append_real (analyticAt_append_real
    (analyticAt_append_real ?_ ?_) ?_) ?_) analyticAt_const
  · apply AnalyticAt.pi
    intro _
    exact analyticAt_fst
  · apply AnalyticAt.pi
    intro j
    simpa [layerProfiles] using
      analyticAt_mul_exp_mul (e j) (-(S.left.weight j : ℝ) * q) (fun y => y.1) x analyticAt_fst
  · apply AnalyticAt.pi
    intro j
    simpa [layerProfiles] using
      analyticAt_mul_exp_mul (d j) (-(S.right.weight j : ℝ) * q)
        (fun y => (1 : ℝ) - y.1) x (analyticAt_const.sub analyticAt_fst)
  · apply AnalyticAt.pi
    intro _
    exact analyticAt_snd

private theorem analyticAt_realValue_of_args {a : ℕ} (g : BoundedAnalyticField a)
    {f : ℝ × ℝ → Space a} {x : ℝ × ℝ} (hf : AnalyticAt ℝ f x)
    (hx : complexify (f x) ∈ g.domain) :
    AnalyticAt ℝ (fun y => g.realValue (f y)) x := by
  have hcomp : AnalyticAt ℝ (complexify ∘ f) x :=
    (analyticAt_complexify (f x)).comp hf
  have hval : AnalyticAt ℝ (g.value ∘ complexify ∘ f) x :=
    ((g.analytic (complexify (f x)) hx).restrictScalars (𝕜 := ℝ)).comp_of_eq hcomp rfl
  have hre : AnalyticAt ℝ (Complex.reCLM ∘ g.value ∘ complexify ∘ f) x :=
    (Complex.reCLM.analyticAt (g.value (complexify (f x)))).comp_of_eq hval rfl
  have hfun : (fun y => g.realValue (f y)) =
      Complex.reCLM ∘ g.value ∘ complexify ∘ f := by
    ext y
    unfold BoundedAnalyticField.realValue complexify
    simp [Complex.reCLM_apply, Function.comp_apply]
  rw [hfun]
  exact hre

/- Proof sketch. `realValue g x = (g.value (complexify x)).re`. `g.value` is ℂ-analytic on its domain, hence ℝ-analytic (`AnalyticAt.restrictScalars`). The maps `x ↦ basePoint x.1 x.2 (complexify η)` and `x ↦ layerPoint S x.1 (complexify (layerProfiles …)) … x.2 (complexify η)` are ℝ-analytic (coordinates are `x.1`, `x.2`, constants and `e j * Real.exp (-(a j) * q * x.1)`, coerced; `Fin.addCases`), and equal the points in `layerRealField` (unfold `basePoint`, `layerPoint`, `complexify`, `Fin.append` coordinatewise). `Complex.reCLM` is continuous linear; sums and products with the constant `q` are analytic. -/
/-- The original field of a real layer passage is real analytic where both original fields are defined. -/
theorem analyticOnNhd_layerRealField (S : LayerSpec) (q : ℝ) (e : Space S.left.count)
    (d : Space S.right.count) (η : Space S.ordinaryDimension) :
    AnalyticOnNhd ℝ (fun x : ℝ × ℝ => layerRealField S q e d η x.1 x.2)
      (layerRealFieldDomain S q e d η) := by
  intro x hx
  let baseF : ℝ × ℝ → Space (1 + 1 + S.ordinaryDimension) := fun y =>
    Fin.append (Fin.append (fun _ : Fin 1 => y.1) (fun _ : Fin 1 => y.2)) η
  let layerF : ℝ × ℝ →
      Space (1 + S.left.count + S.right.count + 1 + S.ordinaryDimension) := fun y =>
    Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => y.1) (layerProfiles S.left q y.1 e))
        (layerProfiles S.right q (1 - y.1) d)) (fun _ : Fin 1 => y.2)) η
  have hbaseMem : complexify (baseF x) ∈ S.base.field.domain := by
    have h := hx.1
    rwa [basePoint_eq_complexify, show Fin.append (Fin.append (fun _ : Fin 1 => x.1)
      (fun _ : Fin 1 => x.2)) η = baseF x by rfl] at h
  have hlayerMem : complexify (layerF x) ∈ S.field.domain := by
    have h := hx.2
    rwa [layerPoint_eq_complexify, show Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => x.1) (layerProfiles S.left q x.1 e))
        (layerProfiles S.right q (1 - x.1) d)) (fun _ : Fin 1 => x.2)) η = layerF x by rfl] at h
  have hsum : AnalyticAt ℝ (fun y =>
      S.base.field.realValue (baseF y) + q * S.field.realValue (layerF y)) x :=
    (analyticAt_realValue_of_args S.base.field (analyticAt_baseArgs η x) hbaseMem).add
      (analyticAt_const.mul
        (analyticAt_realValue_of_args S.field (analyticAt_layerArgs S q e d η x) hlayerMem))
  have heq : (fun y : ℝ × ℝ => layerRealField S q e d η y.1 y.2) =
      fun y => S.base.field.realValue (baseF y) + q * S.field.realValue (layerF y) := by
    funext y
    rfl
  rw [heq]
  exact hsum

end Hilbert16.OneRateLayers
