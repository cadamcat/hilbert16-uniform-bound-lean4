import Hilbert16.AdditivePrimitives.Holomorphy
import Hilbert16.AdditivePrimitives.PolydiscCauchy
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.PrimitiveModels
/-! # Fixed-side fast series of analytic coefficients are analytic -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

open Filter Metric in
private theorem analyticOnNhd_of_tendstoUniformlyOn {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {f : ℕ → (Fin n → ℂ) → ℂ} {g : (Fin n → ℂ) → ℂ}
    (hf : ∀ k, AnalyticOnNhd ℂ (f k) U) (hfg : TendstoUniformlyOn f g atTop U) :
    AnalyticOnNhd ℂ g U := by
  intro x hx
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let R : ℝ := r / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hmap : MapsTo (fun y : Fin n → ℂ => x + y) (Metric.closedBall 0 R) U := by
    intro y hy
    apply hrs
    rw [Metric.mem_ball, dist_eq_norm]
    simpa only [add_sub_cancel_left] using
      (lt_of_le_of_lt (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)
        (by dsimp [R]; linarith : R < r))
  let affine : (Fin n → ℂ) → (Fin n → ℂ) :=
    (fun _ : Fin n → ℂ => x) + (id : (Fin n → ℂ) → (Fin n → ℂ))
  have haffine (y : Fin n → ℂ) : affine y = x + y := by
    simp [affine]
  have hmapAffine : MapsTo affine (Metric.closedBall 0 R) U := by
    intro y hy
    rw [haffine]
    exact hmap hy
  have hgU : ContinuousOn g U :=
    hfg.continuousOn (Filter.Eventually.frequently
      (Filter.Eventually.of_forall fun k => (hf k).continuousOn))
  have htranslate_cont : ContinuousOn affine (Metric.closedBall 0 R) :=
    ((continuous_const.add continuous_id).continuousOn)
  have hgcont : ContinuousOn (g ∘ affine) (Metric.closedBall 0 R) :=
    hgU.comp htranslate_cont hmapAffine
  have hdiff (k : ℕ) := (hf k).differentiableOn.comp
    ((differentiable_const x).add differentiable_id).differentiableOn hmapAffine
  let Bk : ℕ → C((Fin n →
      Hilbert16.AdditivePrimitives.PolydiscCauchy.RadiusCircle R), ℂ) := fun k =>
    Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary hR.le
      (f k ∘ affine) (hdiff k).continuousOn
  let B : C((Fin n →
      Hilbert16.AdditivePrimitives.PolydiscCauchy.RadiusCircle R), ℂ) :=
    Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary hR.le
      (g ∘ affine) hgcont
  have hB : Tendsto Bk atTop (nhds B) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hfg _ (Metric.dist_mem_uniformity hε)] with k hk
    have hnorm : ‖Bk k - B‖ < ε := by
      apply ContinuousMap.norm_lt_iff (Bk k - B) hε |>.2
      intro ζ
      have hzU : affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ) ∈ U :=
        hmapAffine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal_mem_closedBall hR.le ζ)
      have hz := hk (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)) hzU
      change dist (g (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)))
        (f k (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ))) < ε at hz
      have hz' :
          ‖f k (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)) -
            g (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ))‖ < ε := by
        simpa only [dist_comm, dist_eq_norm] using hz
      change ‖f k (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)) -
        g (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ))‖ < ε
      exact hz'
    rw [dist_eq_norm]
    exact hnorm
  have hrep (k : ℕ) (y : Fin n → ℂ) (hy : y ∈ Metric.ball 0 R) :
      Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le (Bk k) y =
        f k (affine y) := by
    simpa only [Bk, affine, Function.comp_apply] using
      (Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform_eq hR (hdiff k) hy)
  have hcauchy (y : Fin n → ℂ) :
      Tendsto (fun k =>
        Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le (Bk k) y)
        atTop (nhds (Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le B y)) := by
    let K := ∏ j, Hilbert16.AdditivePrimitives.PolydiscCauchy.torusResolvent
      (R := R) j y
    have hmul : Tendsto (fun k => Bk k * K) atTop (nhds (B * K)) := hB.mul_const K
    have hclm :=
      (Hilbert16.AdditivePrimitives.PolydiscCauchy.iteratedCauchyFunctional R hR.le n).continuous
        |>.tendsto (B * K)
    have h := hclm.comp hmul
    simpa only [Function.comp_def,
      Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform, K] using h
  have hmap_ball : ∀ y ∈ Metric.ball 0 R, x + y ∈ U := by
    intro y hy
    exact hmap (Metric.ball_subset_closedBall hy)
  have hEq : ∀ y ∈ Metric.ball 0 R,
      g (x + y) = Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le B y := by
    intro y hy
    have htoG : Tendsto (fun k => f k (x + y)) atTop (nhds (g (x + y))) :=
      hfg.tendsto_at (hmap_ball y hy)
    have htoC := hcauchy y
    have htoF : Tendsto (fun k => f k (x + y)) atTop
        (nhds (Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le B y)) :=
      Filter.Tendsto.congr' (Filter.Eventually.of_forall fun k => by
        simpa [affine] using hrep k y hy) htoC
    exact tendsto_nhds_unique htoG htoF
  have hanalytic : AnalyticAt ℂ (fun y : Fin n → ℂ => g (x + y)) 0 := by
    apply (Hilbert16.AdditivePrimitives.PolydiscCauchy.analyticAt_cauchyTransform hR B
      (Metric.mem_ball_self hR)).congr
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with y hy
    exact (hEq y hy).symm
  have hanalytic' : AnalyticAt ℂ (fun y : Fin n → ℂ => g (x + y)) (x - x) := by
    simpa only [sub_self] using hanalytic
  have hcomp := hanalytic'.comp (f := fun y : Fin n → ℂ => y - x)
    (analyticAt_id.sub analyticAt_const)
  simpa only [Function.comp_def, add_sub_cancel] using hcomp

open Filter Metric in
private theorem analyticOnNhd_of_tendstoUniformlyOn_finite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U)
    {f : ℕ → E → ℂ} {g : E → ℂ}
    (hf : ∀ k, AnalyticOnNhd ℂ (f k) U) (hfg : TendstoUniformlyOn f g atTop U) :
    AnalyticOnNhd ℂ g U := by
  let n : ℕ := Module.finrank ℂ E
  let e : E ≃L[ℂ] (Fin n → ℂ) := (Module.finBasis ℂ E).equivFunL
  let V : Set (Fin n → ℂ) := e.symm ⁻¹' U
  have hV : IsOpen V := hU.preimage e.symm.continuous
  have hf' : ∀ k, AnalyticOnNhd ℂ (f k ∘ e.symm) V := fun k =>
    (hf k).compContinuousLinearMap (u := (e.symm : (Fin n → ℂ) →L[ℂ] E))
  have hconv : TendstoUniformlyOn (fun k => f k ∘ e.symm) (g ∘ e.symm) atTop V := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hfg' := Metric.tendstoUniformlyOn_iff.mp hfg ε hε
    filter_upwards [hfg'] with k hk z hz
    have he : e.symm z ∈ U := hz
    exact hk (e.symm z) he
  have hG : AnalyticOnNhd ℂ (g ∘ e.symm) V :=
    analyticOnNhd_of_tendstoUniformlyOn hV hf' hconv
  have hcomp := hG.compContinuousLinearMap (u := (e : E →L[ℂ] (Fin n → ℂ)))
  have hset : (e : E →L[ℂ] (Fin n → ℂ)) ⁻¹' V = U := by
    ext x
    simp only [V, mem_preimage, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  rw [hset] at hcomp
  have heq : (g ∘ e.symm) ∘ (e : E →L[ℂ] (Fin n → ℂ)) = g := by
    funext x
    simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  rw [heq] at hcomp
  exact hcomp

private theorem analyticOnNhd_fastMonomial {k : ℕ} (ν : Fin k → ℕ) :
    AnalyticOnNhd ℂ (fun H : ComplexSpace k => fastMonomial H ν) Set.univ := by
  intro z _
  unfold fastMonomial
  apply Finset.analyticAt_fun_prod
  intro i _
  have hproj : AnalyticAt ℂ (fun H : ComplexSpace k => H i) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) i).analyticAt z
  exact hproj.pow (ν i)

private theorem norm_fastMonomial_le {k : ℕ} (v : ComplexSpace k) (ν : Fin k → ℕ) :
    ‖fastMonomial v ν‖ ≤ ‖v‖ ^ (∑ i, ν i) := by
  unfold fastMonomial
  rw [norm_prod]
  have h1 : (∏ i, ‖v i ^ ν i‖) = ∏ i, ‖v i‖ ^ ν i := by
    simp only [norm_pow]
  rw [h1]
  have h2 : (∏ i, ‖v i‖ ^ ν i) ≤ ∏ i, ‖v‖ ^ ν i := by
    apply Finset.prod_le_prod₀
    · intro i _
      exact pow_nonneg (norm_nonneg _) _
    · intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _
  have h3 : (∏ i, ‖v‖ ^ ν i) = ‖v‖ ^ (∑ i, ν i) := by
    exact Finset.prod_pow_eq_pow_sum Finset.univ ν ‖v‖
  exact h2.trans_eq h3

/-- Degree balls exhaust the multi-indices. -/
private def degreeBall (k N : ℕ) : Finset (Fin k → ℕ) :=
  (Finset.univ : Finset (Fin k → Fin (N + 1))).image (fun ν i => (ν i).val)

private theorem mem_degreeBall {k N : ℕ} {ν : Fin k → ℕ} :
    ν ∈ degreeBall k N ↔ ∀ i, ν i ≤ N := by
  constructor
  · intro h i
    obtain ⟨μ, _, hμ⟩ := Finset.mem_image.mp h
    have hi : (μ i).val = ν i := congrFun hμ i
    have hle : (μ i).val ≤ N := Nat.lt_succ_iff.mp (μ i).isLt
    omega
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨fun i => ⟨ν i, Nat.lt_succ_of_le (h i)⟩, Finset.mem_univ _, ?_⟩
    funext i
    rfl

private theorem degreeBall_cofinal {k : ℕ} (s : Finset (Fin k → ℕ)) :
    ∃ N, ∀ N', N ≤ N' → s ⊆ degreeBall k N' := by
  refine ⟨s.sum (fun ν => ∑ i, ν i), fun N' hN => ?_⟩
  intro ν hν
  rw [mem_degreeBall]
  intro i
  have h1 : ∑ j, ν j ≤ s.sum (fun ν => ∑ i, ν i) :=
    Finset.single_le_sum (fun w _ => Nat.zero_le _) hν
  have h2 : ν i ≤ ∑ j, ν j :=
    Finset.single_le_sum (fun w _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/- Proof sketch. Weierstrass M-test in several variables. On `{y | y.1 ∈ U ∧ ‖y.2‖ < ρ}` (open)
fix `y₀` and `ρ' ∈ (‖y₀.2‖, ρ)`; on the neighbourhood `U × ball 0 ρ'` the partial sums over
finsets converge uniformly (`‖f ν y.1 * fastMonomial y.2 ν‖ ≤ ρ^{|ν|} M ν`, summable; see
`fastSeries_bound`). Each term is analytic (`fastMonomial` is a polynomial). A locally uniform
limit of analytic functions on an open subset of a finite-dimensional space is analytic:
route through complex differentiability, e.g. by the Cauchy integral representation on
polydiscs (`Hilbert16/AdditivePrimitives/PolydiscCauchy.lean`, `Holomorphy.lean`:
`analyticOnNhd_of_differentiableOn_complexSpace`, after transporting `E × ComplexSpace k` to a
`ComplexSpace` by a continuous linear equivalence), or by Osgood-type separate analyticity plus
continuity if available. -/
/-- A fixed-side fast series of coefficients analytic on an open set, dominated there by a
majorant summable on the fast radius, is jointly analytic inside that radius.
Source: `06-additive.tex:381–389,410–414`. -/
theorem fastSeries_analytic {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) (f : (Fin k → ℕ) → E → ℂ)
    (hf : ∀ ν, AnalyticOnNhd ℂ (f ν) U) (M : (Fin k → ℕ) → ℝ) (ρ : ℝ)
    (hM : ∀ ν x, x ∈ U → ‖f ν x‖ ≤ M ν) (hs : Summable (fun ν => ρ ^ (∑ i, ν i) * M ν)) :
    AnalyticOnNhd ℂ (fun y : E × ComplexSpace k => ∑' ν, f ν y.1 * fastMonomial y.2 ν)
      {y | y.1 ∈ U ∧ ‖y.2‖ < ρ} := by
  intro y₀ hy₀
  have hy₀U : y₀.1 ∈ U := hy₀.1
  have hy₀ρ : ‖y₀.2‖ < ρ := hy₀.2
  have hρpos : 0 < ρ := (norm_nonneg _).trans_lt hy₀ρ
  set ρ' := (‖y₀.2‖ + ρ) / 2 with hρ'def
  have hρ'0 : 0 ≤ ρ' := by positivity
  have hρ'ρ : ρ' < ρ := by
    dsimp [ρ']
    linarith
  have hy₀ρ' : ‖y₀.2‖ < ρ' := by
    dsimp [ρ']
    linarith
  set W : Set (E × ComplexSpace k) := U ×ˢ Metric.ball (0 : ComplexSpace k) ρ' with hWdef
  have hWopen : IsOpen W := hU.prod Metric.isOpen_ball
  have hy₀W : y₀ ∈ W := ⟨hy₀U, by simpa only [Metric.mem_ball, dist_zero_right] using hy₀ρ'⟩
  have hMnonneg : ∀ ν, 0 ≤ M ν := fun ν => (norm_nonneg _).trans (hM ν y₀.1 hy₀U)
  have hu_sum : Summable (fun ν => ρ' ^ (∑ i, ν i) * M ν) :=
    Summable.of_nonneg_of_le (fun ν => mul_nonneg (pow_nonneg hρ'0 _) (hMnonneg ν))
      (fun ν => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ'0 (le_of_lt hρ'ρ) _) (hMnonneg ν))
      hs
  have hu_bound : ∀ (ν : Fin k → ℕ) (y : E × ComplexSpace k),
      y ∈ W → ‖f ν y.1 * fastMonomial y.2 ν‖ ≤ ρ' ^ (∑ i, ν i) * M ν := by
    intro ν y hy
    have hy1 : y.1 ∈ U := hy.1
    have hy2 : ‖y.2‖ < ρ' := by
      simpa only [Metric.mem_ball, dist_zero_right] using hy.2
    have hf_le : ‖f ν y.1‖ ≤ M ν := hM ν y.1 hy1
    have hmono_le : ‖fastMonomial y.2 ν‖ ≤ ρ' ^ (∑ i, ν i) := by
      have h1 := norm_fastMonomial_le y.2 ν
      have h2 : ‖y.2‖ ^ (∑ i, ν i) ≤ ρ' ^ (∑ i, ν i) :=
        pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hy2) _
      exact h1.trans h2
    calc ‖f ν y.1 * fastMonomial y.2 ν‖
        = ‖f ν y.1‖ * ‖fastMonomial y.2 ν‖ := norm_mul _ _
      _ ≤ M ν * ρ' ^ (∑ i, ν i) :=
        mul_le_mul hf_le hmono_le (norm_nonneg _) (hMnonneg ν)
      _ = ρ' ^ (∑ i, ν i) * M ν := mul_comm _ _
  have hnet : TendstoUniformlyOn
      (fun s : Finset (Fin k → ℕ) => fun y => ∑ ν ∈ s, f ν y.1 * fastMonomial y.2 ν)
      (fun y => ∑' ν, f ν y.1 * fastMonomial y.2 ν) Filter.atTop W :=
    tendstoUniformlyOn_tsum hu_sum hu_bound
  have hseq : TendstoUniformlyOn
      (fun N : ℕ => fun y => ∑ ν ∈ degreeBall k N, f ν y.1 * fastMonomial y.2 ν)
      (fun y => ∑' ν, f ν y.1 * fastMonomial y.2 ν) Filter.atTop W := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hnetε := (Metric.tendstoUniformlyOn_iff.mp hnet) ε hε
    rw [Filter.eventually_atTop] at hnetε
    obtain ⟨s₀, hs₀⟩ := hnetε
    obtain ⟨N₀, hN₀⟩ := degreeBall_cofinal s₀
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun N hN y hy => ?_⟩
    exact hs₀ _ (hN₀ N hN) y hy
  have hPana : ∀ N : ℕ, AnalyticOnNhd ℂ
      (fun y : E × ComplexSpace k => ∑ ν ∈ degreeBall k N, f ν y.1 * fastMonomial y.2 ν) W := by
    intro N y hy
    apply Finset.analyticAt_fun_sum
    intro ν _
    have h1 : AnalyticAt ℂ (fun y : E × ComplexSpace k => f ν y.1) y :=
      (hf ν y.1 hy.1).comp analyticAt_fst
    have h2 : AnalyticAt ℂ (fun y : E × ComplexSpace k => fastMonomial y.2 ν) y :=
      (analyticOnNhd_fastMonomial ν y.2 (mem_univ _)).comp analyticAt_snd
    exact h1.mul h2
  have hWana : AnalyticOnNhd ℂ (fun y => ∑' ν, f ν y.1 * fastMonomial y.2 ν) W :=
    analyticOnNhd_of_tendstoUniformlyOn_finite hWopen hPana hseq
  exact hWana y₀ hy₀W

end Hilbert16.AdditiveB
