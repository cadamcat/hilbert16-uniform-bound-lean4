import Hilbert16.AdditivePrimitives.Holomorphy
import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.Blueprint.Controls
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearizer.Defs
/-!
# Analytic scaled integrals
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric ContinuousLinearMap

/-- The open set of states whose initial coordinates lie in `U` and whose last
coordinate has norm less than `R`. -/
private def scaledDomain {n : ℕ} (U : Set (ComplexSpace n)) (R : ℝ) :
    Set (ComplexSpace (n + 1)) :=
  {y | Fin.init y ∈ U ∧ ‖y (Fin.last n)‖ < R}

/-- Replace the last coordinate `z` by `c * z`. -/
private def scaleLastCLM {n : ℕ} (c : ℂ) :
    ComplexSpace (n + 1) →L[ℂ] ComplexSpace (n + 1) :=
  pi fun i =>
    if i = Fin.last n then
      c • (proj (Fin.last n) : ComplexSpace (n + 1) →L[ℂ] ℂ)
    else
      proj i

private lemma isOpen_scaledDomain {n : ℕ} {U : Set (ComplexSpace n)} (hU : IsOpen U) (R : ℝ) :
    IsOpen (scaledDomain U R) := by
  have hinit : Continuous (fun y : ComplexSpace (n + 1) => Fin.init y) :=
    continuous_pi fun i => continuous_apply i.castSucc
  have hlast : Continuous (fun y : ComplexSpace (n + 1) => ‖y (Fin.last n)‖) :=
    (continuous_apply (Fin.last n)).norm
  have hU' : IsOpen {y : ComplexSpace (n + 1) | Fin.init y ∈ U} := hU.preimage hinit
  have hR : IsOpen {y : ComplexSpace (n + 1) | ‖y (Fin.last n)‖ < R} :=
    isOpen_lt hlast continuous_const
  have hEq : scaledDomain U R =
      {y : ComplexSpace (n + 1) | Fin.init y ∈ U} ∩
        {y : ComplexSpace (n + 1) | ‖y (Fin.last n)‖ < R} := by
    ext y
    simp [scaledDomain]
  rw [hEq]
  exact hU'.inter hR

private lemma scaleLastCLM_apply {n : ℕ} (c : ℂ) (y : ComplexSpace (n + 1)) :
    scaleLastCLM c y =
      Fin.snoc (α := fun _ => ℂ) (Fin.init y) (c * y (Fin.last n)) := by
  ext i
  rw [scaleLastCLM, pi_apply]
  by_cases hi : i = Fin.last n
  · subst hi
    rw [ite_eq_left rfl, Fin.snoc_last, smul_apply, proj_apply, smul_eq_mul]
  · rw [ite_eq_right hi, proj_apply]
    obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hi
    rw [← hj, Fin.snoc_castSucc]
    rfl

private lemma mem_scaledDomain_scaleLast {n : ℕ} {U : Set (ComplexSpace n)} {R : ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {y : ComplexSpace (n + 1)} (hy : y ∈ scaledDomain U R) :
    Fin.snoc (α := fun _ => ℂ) (Fin.init y) ((t : ℂ) * y (Fin.last n)) ∈ scaledDomain U R := by
  rw [scaledDomain] at hy ⊢
  refine ⟨?_, ?_⟩
  · rw [Fin.init_snoc]
    exact hy.1
  · rw [Fin.snoc_last]
    have ht0 : 0 ≤ t := ht.1
    calc
      ‖(t : ℂ) * y (Fin.last n)‖ = ‖(t : ℂ)‖ * ‖y (Fin.last n)‖ := norm_mul _ _
      _ = ‖t‖ * ‖y (Fin.last n)‖ := by rw [Complex.norm_real]
      _ = |t| * ‖y (Fin.last n)‖ := by rw [Real.norm_eq_abs]
      _ = t * ‖y (Fin.last n)‖ := by rw [abs_of_nonneg ht0]
      _ ≤ 1 * ‖y (Fin.last n)‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = ‖y (Fin.last n)‖ := one_mul _
      _ < R := hy.2

private lemma continuous_scaledArg {n : ℕ} :
    Continuous (fun p : ℝ × ComplexSpace (n + 1) =>
      Fin.snoc (α := fun _ => ℂ) (Fin.init p.2) ((p.1 : ℂ) * p.2 (Fin.last n))) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = Fin.last n
  · subst hi
    have hfun :
        (fun p : ℝ × ComplexSpace (n + 1) =>
          (Fin.snoc (α := fun _ => ℂ) (Fin.init p.2)
            ((p.1 : ℂ) * p.2 (Fin.last n))) (Fin.last n)) =
          fun p => (p.1 : ℂ) * p.2 (Fin.last n) := by
      ext p
      rw [Fin.snoc_last]
    rw [hfun]
    exact (Complex.continuous_ofReal.comp continuous_fst).mul
      ((continuous_apply (Fin.last n)).comp continuous_snd)
  · obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hi
    have hfun :
        (fun p : ℝ × ComplexSpace (n + 1) =>
          (Fin.snoc (α := fun _ => ℂ) (Fin.init p.2)
            ((p.1 : ℂ) * p.2 (Fin.last n))) i) =
          fun p => p.2 j.castSucc := by
      ext p
      rw [← hj, Fin.snoc_castSucc]
      rfl
    rw [hfun]
    exact (continuous_apply j.castSucc).comp continuous_snd

private lemma mapsTo_scaledArg {n : ℕ} {U : Set (ComplexSpace n)} {R : ℝ} :
    MapsTo
      (fun p : ℝ × ComplexSpace (n + 1) =>
        Fin.snoc (α := fun _ => ℂ) (Fin.init p.2) ((p.1 : ℂ) * p.2 (Fin.last n)))
      (Icc (0 : ℝ) 1 ×ˢ scaledDomain U R) (scaledDomain U R) := by
  intro p hp
  exact mem_scaledDomain_scaleLast hp.1 hp.2

private lemma analyticOnNhd_scaledIntegrand {n : ℕ} {U : Set (ComplexSpace n)} {R : ℝ}
    {κ : ℝ → ℂ} {Φ : ComplexSpace (n + 1) → ℂ}
    (hΦ : AnalyticOnNhd ℂ Φ (scaledDomain U R)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    AnalyticOnNhd ℂ
      (fun y : ComplexSpace (n + 1) =>
        κ t * Φ (Fin.snoc (α := fun _ => ℂ) (Fin.init y) ((t : ℂ) * y (Fin.last n))))
      (scaledDomain U R) := by
  set L := scaleLastCLM (n := n) (t : ℂ)
  have hL : AnalyticOnNhd ℂ (Φ ∘ L) (L ⁻¹' scaledDomain U R) := hΦ.compContinuousLinearMap
  have hsub : scaledDomain U R ⊆ L ⁻¹' scaledDomain U R := by
    intro y hy
    rw [mem_preimage, scaleLastCLM_apply]
    exact mem_scaledDomain_scaleLast ht hy
  have hmul : AnalyticOnNhd ℂ (fun y => κ t * (Φ ∘ L) y) (scaledDomain U R) :=
    analyticOnNhd_const.mul (hL.mono hsub)
  have heq :
      (fun y : ComplexSpace (n + 1) =>
        κ t * Φ (Fin.snoc (α := fun _ => ℂ) (Fin.init y) ((t : ℂ) * y (Fin.last n)))) =
        fun y => κ t * (Φ ∘ L) y := by
    ext y
    rw [Function.comp_apply, scaleLastCLM_apply]
  rw [heq]
  exact hmul

private lemma continuousOn_scaledIntegrand {n : ℕ} {U : Set (ComplexSpace n)} {R : ℝ}
    {κ : ℝ → ℂ} (hκ : Continuous κ) {Φ : ComplexSpace (n + 1) → ℂ}
    (hΦ : AnalyticOnNhd ℂ Φ (scaledDomain U R)) :
    ContinuousOn
      (fun p : ℝ × ComplexSpace (n + 1) =>
        κ p.1 * Φ (Fin.snoc (α := fun _ => ℂ) (Fin.init p.2) ((p.1 : ℂ) * p.2 (Fin.last n))))
      (Icc (0 : ℝ) 1 ×ˢ scaledDomain U R) := by
  have harg : ContinuousOn
      (fun p : ℝ × ComplexSpace (n + 1) =>
        Fin.snoc (α := fun _ => ℂ) (Fin.init p.2) ((p.1 : ℂ) * p.2 (Fin.last n)))
      (Icc (0 : ℝ) 1 ×ˢ scaledDomain U R) :=
    continuous_scaledArg.continuousOn
  have hΦarg : ContinuousOn
      (fun p : ℝ × ComplexSpace (n + 1) =>
        Φ (Fin.snoc (α := fun _ => ℂ) (Fin.init p.2) ((p.1 : ℂ) * p.2 (Fin.last n))))
      (Icc (0 : ℝ) 1 ×ˢ scaledDomain U R) :=
    hΦ.continuousOn.comp harg mapsTo_scaledArg
  have hκp : ContinuousOn (fun p : ℝ × ComplexSpace (n + 1) => κ p.1)
      (Icc (0 : ℝ) 1 ×ˢ scaledDomain U R) :=
    (hκ.continuousOn (s := Icc (0 : ℝ) 1)).comp continuous_fst.continuousOn fun p hp => hp.1
  exact hκp.mul hΦarg

/-
Proof sketch:
Put `Ω = {y | Fin.init y ∈ U ∧ ‖y (Fin.last n)‖ < R}` (open: `Fin.init` and the last coordinate are
continuous) and `G t y = κ t * Φ (Fin.snoc (Fin.init y) (t * y last))`. For `t ∈ [0,1]` the map
`y ↦ Fin.snoc (Fin.init y) (t * y last)` is continuous linear (hence analytic) and sends `Ω` into `Ω`
(`Fin.init_snoc`, `Fin.snoc_last`, `‖t * y last‖ ≤ ‖y last‖`), so `G t` is analytic on `Ω`; `G` is jointly
continuous on `[0,1] × Ω` (`hΦ.continuousOn` composed with a continuous map, times `κ`). Conclude with
`ParamAnalytic.analyticOnNhd_integral` (AdditivePrimitives/ParametricJets.lean).
-/
/-- Scaled integrals `y ↦ ∫₀¹ κ(t) Φ(y', t y_last) dt` of an analytic function on
`{‖y_last‖ < R}` over an open parameter set are analytic. -/
theorem analyticOnNhd_scaled_integral {n : ℕ} {U : Set (ComplexSpace n)} (hU : IsOpen U) {R : ℝ}
    {κ : ℝ → ℂ} (hκ : Continuous κ) {Φ : ComplexSpace (n + 1) → ℂ}
    (hΦ : AnalyticOnNhd ℂ Φ {y | Fin.init y ∈ U ∧ ‖y (Fin.last n)‖ < R}) :
    AnalyticOnNhd ℂ (fun y : ComplexSpace (n + 1) =>
        ∫ t in (0 : ℝ)..1, κ t *
          Φ (Fin.snoc (α := fun _ => ℂ) (Fin.init y) ((t : ℂ) * y (Fin.last n))))
      {y | Fin.init y ∈ U ∧ ‖y (Fin.last n)‖ < R} := by
  set Ω := scaledDomain U R
  have hΩ : IsOpen Ω := isOpen_scaledDomain hU R
  have hG : ParamAnalytic Ω
      (fun t y =>
        κ t * Φ (Fin.snoc (α := fun _ => ℂ) (Fin.init y) ((t : ℂ) * y (Fin.last n)))) 0 1 :=
    ⟨fun t ht => analyticOnNhd_scaledIntegrand hΦ ht, continuousOn_scaledIntegrand hκ hΦ⟩
  simpa [Ω, scaledDomain] using ParamAnalytic.analyticOnNhd_integral hG hΩ zero_le_one

end Hilbert16.BoxKernels
