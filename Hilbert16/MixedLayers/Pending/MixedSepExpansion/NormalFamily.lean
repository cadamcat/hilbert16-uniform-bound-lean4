import Hilbert16.MixedLayers.Pending.MixedSepExpansion.DerivativeReindex
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.DirectionalCauchy
/-! # Local normal convergence and separately numbered directional derivatives -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Metric
open scoped Topology

def NormallySummableOn {E ι : Type*} [NormedAddCommGroup E]
    (f : ι → E → ℂ) (U : Set E) : Prop :=
  ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ ball x r ⊆ U ∧
    ∃ u : ι → ℝ, Summable u ∧ ∀ i y, y ∈ ball x r → ‖f i y‖ ≤ u i

theorem NormallySummableOn.summable {E ι : Type*} [NormedAddCommGroup E]
    {f : ι → E → ℂ} {U : Set E} (hf : NormallySummableOn f U) {x : E} (hx : x ∈ U) :
    Summable (fun i => f i x) := by
  obtain ⟨r, hr, _, u, hu, hb⟩ := hf x hx
  exact hu.of_norm_bounded (fun i => hb i x (mem_ball_self hr))

theorem NormallySummableOn.comp {E F ι : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ι → F → ℂ} {U : Set F} (hf : NormallySummableOn f U)
    {φ : E → F} (hφ : Continuous φ) :
    NormallySummableOn (fun i x => f i (φ x)) (φ ⁻¹' U) := by
  intro x hx
  obtain ⟨R, hR, hsub, u, hu, hb⟩ := hf (φ x) hx
  have hn : φ ⁻¹' ball (φ x) R ∈ 𝓝 x :=
    hφ.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hR)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  exact ⟨r, hr, fun y hy => hsub (hball hy), u, hu, fun i y hy => hb i _ (hball hy)⟩

theorem summable_eleven_pullback {u : ℕ → ℝ} (hu : Summable u) (hupos : ∀ p, 0 ≤ u p) :
    Summable (fun p : ℕ => u (p / 11)) := by
  have hp : Summable (fun p : ℕ × Fin 11 => u p.1) := by
    apply (summable_prod_of_nonneg (fun p => hupos p.1)).mpr
    refine ⟨fun p => (hasSum_fintype (fun _ : Fin 11 => u p)).summable, ?_⟩
    simpa using hu.mul_left (11 : ℝ)
  simpa only [Function.comp_def, Nat.divModEquiv_apply] using
    hp.comp_injective (Nat.divModEquiv 11).injective

theorem normallySummable_numbered_derivatives {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℕ → E → ℂ} {U : Set E}
    (hf : NormallySummableOn f U) (hana : ∀ p, AnalyticOnNhd ℂ (f p) U)
    (v : Fin 11 → E)
    (hder : ∀ p (k : Fin 11) x, x ∈ U → g (11 * p + k) x = fderiv ℂ (f p) x (v k)) :
    NormallySummableOn g U := by
  intro x hx
  obtain ⟨R, hR, hsub, u, hu, hb⟩ := hf x hx
  have hup : ∀ p, 0 ≤ u p := fun p => (norm_nonneg _).trans (hb p x (mem_ball_self hR))
  let V := 1 + ∑ k : Fin 11, ‖v k‖
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hv : ∀ k, ‖v k‖ ≤ V := by
    intro k
    have hh := Finset.single_le_sum (f := fun k : Fin 11 => ‖v k‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
    dsimp [V]
    linarith
  refine ⟨R / 2, by positivity, (ball_subset_ball (by linarith)).trans hsub,
    fun p => (4 * V / R) * u (p / 11), (summable_eleven_pullback hu hup).mul_left _, ?_⟩
  intro n y hy
  let p := n / 11
  let k : Fin 11 := ⟨n % 11, Nat.mod_lt _ (by decide)⟩
  have hn : 11 * p + (k : ℕ) = n := by dsimp [p, k]; omega
  have hsmall : ball y (R / 2) ⊆ ball x R := by
    intro z hz
    have ht := dist_triangle z y x
    have hy' := mem_ball.mp hy
    have hz' := mem_ball.mp hz
    exact mem_ball.mpr (by linarith)
  have hyR : y ∈ ball x R := (ball_subset_ball (by linarith)) hy
  rw [← hn, hder p k y (hsub hyR)]
  have hmaps : MapsTo (f p) (ball y (R / 2)) (closedBall (f p y) (2 * u p)) := by
    intro z hz
    apply mem_closedBall.mpr
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb p z (hsmall hz), hb p y hyR])
  have hd : ‖fderiv ℂ (f p) y‖ ≤ 2 * u p / (R / 2) :=
    Complex.norm_fderiv_le_div_of_mapsTo_ball
      ((hana p).mono (hsmall.trans hsub)).differentiableOn hmaps (by positivity)
  have hdiv : (11 * p + (k : ℕ)) / 11 = p := by omega
  change ‖fderiv ℂ (f p) y (v k)‖ ≤ (4 * V / R) * u ((11 * p + k) / 11)
  rw [hdiv]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul hd (hv k) (norm_nonneg _) ((norm_nonneg _).trans hd)).trans_eq (by ring))

end Hilbert16.MixedLayers.MixedSepExpansion
