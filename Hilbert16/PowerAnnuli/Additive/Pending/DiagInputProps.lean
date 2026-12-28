import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.ConjSymm
import Hilbert16.PowerAnnuli.Additive.ResidualBase
/-!
# The pure part of a normalized factor near a real center
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC polyC mkArgC conjC conj_symm_polyC)

/- Proof sketch. `diagInput E.value b w = E.value (L w)` for the complex-linear map
`L w = mkArgC (argOrdC w) (fun j => if b j = 0 then argProfC w j else 0) 0`, which reads only
`argOrdC w`, `argProfC w` (reading), maps `baseBoxC (complexify ω₀) ρa` into
`polyC (complexify ω₀) 0 ρa` (masking does not increase the sup norm) and commutes with `conjC`
and `complexify`. Analyticity: `E.analytic` composed with `L` (polyC ⊆ E.domain).
Near one: Schwarz lemma on the complex line through the center `c = mkArgC (complexify ω₀) 0 0`:
for `‖w' - c‖ < ρ` the map `λ ↦ E.value (c + λ (w' - c))` is holomorphic on `‖λ‖ < ρ / ‖w' - c‖`
with values in `ball 1 (2 M₀)` (bounded by `M₀`, value `1` at `0`, `1 ≤ M₀`), so
`‖E.value w' - 1‖ ≤ 2 M₀ ‖w' - c‖ / ρ` (`Complex.dist_le_div_mul_dist_of_mapsTo_ball`);
with `‖w' - c‖ < ρ / (4 M₀ + 4)` this is `≤ 1/2`. Real values: `E.real_values` (polyC ⊆ domain).
Conjugation: `conj_symm_polyC E ω₀ 0 h` at `L w`, and `L (conjC w) = conjC (L w)`. -/
private theorem ordA_mkArgC {k r : ℕ} (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    argOrdC (mkArgC ω X z) = ω := by
  funext i; simp [argOrdC, mkArgC]

private theorem profA_mkArgC {k r : ℕ} (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    argProfC (mkArgC ω X z) = X := by
  funext i; simp [argProfC, mkArgC]

private theorem lastA_mkArgC {k r : ℕ} (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    mkArgC ω X z (Fin.last _) = z := by
  have : (Fin.last (k + r) : Fin (k + r + 1)) = Fin.natAdd (k + r) (0 : Fin 1) := rfl
  rw [this]; simp [mkArgC]

private def maskProf {r : ℕ} (b : Fin r → ℚ) (X : ComplexSpace r) : ComplexSpace r :=
  fun j => if b j = 0 then X j else 0

private def diagArg {k r : ℕ} (b : Fin r → ℚ) (w : ComplexSpace (k + r + 1)) :
    ComplexSpace (k + r + 1) :=
  mkArgC (argOrdC w) (maskProf b (argProfC w)) 0

private theorem diagInput_eq {k r : ℕ} (f : ComplexSpace (k + r + 1) → ℂ) (b : Fin r → ℚ)
    (w : ComplexSpace (k + r + 1)) :
    diagInput f b w = f (diagArg b w) := by
  unfold diagInput factorAt pureMask diagArg maskProf
  rw [ordA_mkArgC, profA_mkArgC]

private theorem ordA_diagArg {k r : ℕ} (b : Fin r → ℚ) (w : ComplexSpace (k + r + 1)) :
    argOrdC (diagArg b w) = argOrdC w := by
  rw [diagArg, ordA_mkArgC]

private theorem profA_diagArg {k r : ℕ} (b : Fin r → ℚ) (w : ComplexSpace (k + r + 1)) :
    argProfC (diagArg b w) = maskProf b (argProfC w) := by
  rw [diagArg, profA_mkArgC]

private theorem lastA_diagArg {k r : ℕ} (b : Fin r → ℚ) (w : ComplexSpace (k + r + 1)) :
    diagArg b w (Fin.last _) = 0 := by
  rw [diagArg, lastA_mkArgC]

private theorem norm_maskProf_le {r : ℕ} (b : Fin r → ℚ) (X : ComplexSpace r) :
    ‖maskProf b X‖ ≤ ‖X‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  unfold maskProf
  split_ifs
  · exact norm_le_pi_norm X j
  · simp

private theorem polyC_mono {k r : ℕ} (ω₀ : ComplexSpace k) {s t : ℝ} (hst : s ≤ t) :
    polyC (r := r) ω₀ 0 s ⊆ polyC ω₀ 0 t :=
  fun _ hw => ⟨hw.1.trans_le hst, hw.2.1.trans_le hst, hw.2.2.trans_le hst⟩

private theorem diagArg_mem_polyC {k r : ℕ} (b : Fin r → ℚ) (ω₀ : ComplexSpace k) {ρ : ℝ}
    (hρ : 0 < ρ) {w : ComplexSpace (k + r + 1)} (hw : w ∈ baseBoxC ω₀ ρ) :
    diagArg b w ∈ polyC ω₀ 0 ρ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ordA_diagArg]; exact hw.1
  · rw [profA_diagArg]; exact (norm_maskProf_le b _).trans_lt hw.2
  · rw [lastA_diagArg, sub_zero, norm_zero]; exact hρ

private def diagArgL {k r : ℕ} (b : Fin r → ℚ) :
    ComplexSpace (k + r + 1) →L[ℂ] ComplexSpace (k + r + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := diagArg b
      map_add' := fun w w' => by
        funext i
        refine Fin.addCases (fun m => ?_) (fun m => ?_) i
        · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
          · simp [diagArg, mkArgC, argOrdC]
          · simp only [diagArg, maskProf, mkArgC, argProfC, Fin.append_left, Fin.append_right,
              Pi.add_apply]
            split_ifs <;> simp
        · simp [diagArg, mkArgC]
      map_smul' := fun c w => by
        funext i
        refine Fin.addCases (fun m => ?_) (fun m => ?_) i
        · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
          · simp [diagArg, mkArgC, argOrdC]
          · simp only [diagArg, maskProf, mkArgC, argProfC, Fin.append_left, Fin.append_right,
              Pi.smul_apply, RingHom.id_apply]
            split_ifs <;> simp
        · simp [diagArg, mkArgC] }

private theorem diagArgL_apply {k r : ℕ} (b : Fin r → ℚ) (w : ComplexSpace (k + r + 1)) :
    diagArgL b w = diagArg b w := rfl

private theorem diagInput_read {k r : ℕ} (f : ComplexSpace (k + r + 1) → ℂ) (b : Fin r → ℚ)
    (w w' : ComplexSpace (k + r + 1)) (h1 : argOrdC w = argOrdC w')
    (h2 : argProfC w = argProfC w') : diagInput f b w = diagInput f b w' := by
  rw [diagInput_eq, diagInput_eq]
  congr 1
  unfold diagArg
  rw [h1, h2]

private theorem diagInput_analytic {k r : ℕ} (b : Fin r → ℚ) (E : BoundedAnalyticField (k + r + 1))
    (M₀ ρ : ℝ) (hM₀ : 0 < M₀) (hρ : 0 < ρ) (ω₀ : Space k)
    (hpoly : polyC (complexify ω₀) 0 ρ ⊆ E.domain) :
    AnalyticOnNhd ℂ (diagInput E.value b) (baseBoxC (complexify ω₀) (ρ / (4 * M₀ + 4))) := by
  intro w hw
  have hpos : 0 < 4 * M₀ + 4 := by linarith
  have hρa_pos : 0 < ρ / (4 * M₀ + 4) := div_pos hρ hpos
  have hρa_le : ρ / (4 * M₀ + 4) ≤ ρ := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have hmem : diagArg b w ∈ E.domain :=
    hpoly (polyC_mono (complexify ω₀) hρa_le (diagArg_mem_polyC b (complexify ω₀) hρa_pos hw))
  have hEan : AnalyticAt ℂ E.value (diagArgL b w) := by
    rw [diagArgL_apply]
    exact E.analytic _ hmem
  have hcomp : AnalyticAt ℂ (E.value ∘ diagArgL b) w :=
    hEan.comp ((diagArgL b).analyticAt w)
  have heq : diagInput E.value b = E.value ∘ diagArgL b := by
    funext z
    rw [Function.comp_apply, diagArgL_apply, ← diagInput_eq E.value b z]
  rw [heq]
  exact hcomp

private theorem ordA_c_add_smul {k r : ℕ} (ω₀ : ComplexSpace k) (w : ComplexSpace (k + r + 1))
    (lam : ℂ) :
    argOrdC (mkArgC ω₀ (0 : ComplexSpace r) (0 : ℂ) + lam • (w - mkArgC ω₀ 0 0)) - ω₀ =
      lam • (argOrdC w - ω₀) := by
  funext i
  have hc : (mkArgC ω₀ (0 : ComplexSpace r) (0 : ℂ)) (Fin.castAdd 1 (Fin.castAdd r i)) = ω₀ i :=
    congr_fun (ordA_mkArgC ω₀ 0 0) i
  simp only [argOrdC, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hc]
  ring

private theorem profA_c_add_smul {k r : ℕ} (ω₀ : ComplexSpace k) (w : ComplexSpace (k + r + 1))
    (lam : ℂ) :
    argProfC (mkArgC ω₀ (0 : ComplexSpace r) (0 : ℂ) + lam • (w - mkArgC ω₀ 0 0)) =
      lam • argProfC w := by
  funext j
  have hc : (mkArgC ω₀ (0 : ComplexSpace r) (0 : ℂ)) (Fin.castAdd 1 (Fin.natAdd k j)) = 0 :=
    congr_fun (profA_mkArgC ω₀ 0 0) j
  simp only [argProfC, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hc]
  ring

private theorem lastA_c_add_smul {k r : ℕ} (ω₀ : ComplexSpace k) (w : ComplexSpace (k + r + 1))
    (lam : ℂ) :
    ((mkArgC ω₀ (0 : ComplexSpace r) (0 : ℂ) : ComplexSpace (k + r + 1)) +
      lam • (w - mkArgC ω₀ (0 : ComplexSpace r) (0 : ℂ))) (Fin.last _) - 0 =
      lam • (w (Fin.last _) - 0) := by
  have hc : (mkArgC ω₀ (0 : ComplexSpace r) (0 : ℂ)) (Fin.last _) = 0 := lastA_mkArgC _ _ _
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hc]
  ring

private theorem polyC_value_near_one {k r : ℕ} (E : BoundedAnalyticField (k + r + 1))
    (M₀ ρ : ℝ) (hM₀ : 0 < M₀) (hρ : 0 < ρ) (hE : E.bound ≤ M₀) (ω₀ : Space k)
    (hpoly : polyC (complexify ω₀) 0 ρ ⊆ E.domain)
    (hone : E.value (mkArgC (complexify ω₀) 0 0) = 1) :
    ∀ w ∈ polyC (complexify ω₀) 0 (ρ / (4 * M₀ + 4)), ‖E.value w - 1‖ ≤ 1 / 2 := by
  set c := mkArgC (complexify ω₀) (0 : ComplexSpace r) (0 : ℂ) with hc_def
  set R := 4 * M₀ + 4 with hR_def
  have hR_pos : 0 < R := by linarith
  have hR_gt1 : 1 < R := by linarith
  intro w hw
  set ψ : ℂ → ℂ := fun lam => E.value (c + lam • (w - c)) with hψ_def
  have hline_mem : ∀ lam ∈ ball (0 : ℂ) R, c + lam • (w - c) ∈ polyC (complexify ω₀) 0 ρ := by
    intro lam hlam
    rw [mem_ball, dist_zero_right] at hlam
    refine ⟨?_, ?_, ?_⟩
    · rw [hc_def, ordA_c_add_smul, norm_smul]
      by_cases ha : ‖argOrdC w - complexify ω₀‖ = 0
      · rw [ha, mul_zero]; exact hρ
      · have ha_pos : 0 < ‖argOrdC w - complexify ω₀‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)
        calc ‖lam‖ * ‖argOrdC w - complexify ω₀‖
          < R * (ρ / R) := mul_lt_mul hlam (le_of_lt hw.1) ha_pos (by linarith)
          _ = ρ := mul_div_cancel₀ ρ (by linarith)
    · rw [hc_def, profA_c_add_smul, norm_smul]
      by_cases ha : ‖argProfC w‖ = 0
      · rw [ha, mul_zero]; exact hρ
      · have ha_pos : 0 < ‖argProfC w‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)
        calc ‖lam‖ * ‖argProfC w‖
          < R * (ρ / R) := mul_lt_mul hlam (le_of_lt hw.2.1) ha_pos (by linarith)
          _ = ρ := mul_div_cancel₀ ρ (by linarith)
    · rw [hc_def, lastA_c_add_smul, norm_smul]
      by_cases ha : ‖w (Fin.last _) - 0‖ = 0
      · rw [ha, mul_zero]; exact hρ
      · have ha_pos : 0 < ‖w (Fin.last _) - 0‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)
        calc ‖lam‖ * ‖w (Fin.last _) - 0‖
          < R * (ρ / R) := mul_lt_mul hlam (le_of_lt hw.2.2) ha_pos (by linarith)
          _ = ρ := mul_div_cancel₀ ρ (by linarith)
  have hdiff : DifferentiableOn ℂ ψ (ball 0 R) := by
    intro lam hlam
    have hmem : c + lam • (w - c) ∈ E.domain := hpoly (hline_mem lam hlam)
    have hEan : AnalyticAt ℂ E.value (c + lam • (w - c)) := E.analytic _ hmem
    have hline : AnalyticAt ℂ (fun μ : ℂ => c + μ • (w - c)) lam :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact (AnalyticAt.comp (g := E.value) (f := fun μ => c + μ • (w - c)) hEan hline
      ).differentiableAt.differentiableWithinAt
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_self]; exact hR_pos
  have h0_val : ψ 0 = 1 := by
    change E.value (c + (0 : ℂ) • (w - c)) = 1
    rw [zero_smul, add_zero, hc_def, hone]
  have h1_val : ψ 1 = E.value w := by
    change E.value (c + (1 : ℂ) • (w - c)) = E.value w
    rw [one_smul, add_sub_cancel]
  have hmaps : MapsTo ψ (ball 0 R) (closedBall (ψ 0) (2 * M₀)) := by
    intro lam hlam
    rw [mem_closedBall, dist_eq_norm]
    have hmem_lam : c + lam • (w - c) ∈ E.domain := hpoly (hline_mem lam hlam)
    have hmem0 : c + (0 : ℂ) • (w - c) ∈ E.domain := hpoly (hline_mem 0 h0_mem)
    calc ‖ψ lam - ψ 0‖ ≤ ‖ψ lam‖ + ‖ψ 0‖ := norm_sub_le _ _
      _ ≤ M₀ + M₀ := add_le_add ((E.bounded _ hmem_lam).trans hE) ((E.bounded _ hmem0).trans hE)
      _ = 2 * M₀ := by ring
  have h1_mem : (1 : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right, norm_one]; exact hR_gt1
  have hS := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps h1_mem
  rw [h1_val, h0_val, dist_eq_norm, dist_zero_right, norm_one, mul_one] at hS
  refine hS.trans ?_
  rw [hR_def]
  have hden : 0 < 4 * M₀ + 4 := by linarith
  rw [div_le_iff₀ hden]
  linarith

private theorem diagInput_near_one {k r : ℕ} (b : Fin r → ℚ) (E : BoundedAnalyticField (k + r + 1))
    (M₀ ρ : ℝ) (hM₀ : 0 < M₀) (hρ : 0 < ρ) (hE : E.bound ≤ M₀) (ω₀ : Space k)
    (hpoly : polyC (complexify ω₀) 0 ρ ⊆ E.domain)
    (hone : E.value (mkArgC (complexify ω₀) 0 0) = 1) :
    ∀ w ∈ baseBoxC (complexify ω₀) (ρ / (4 * M₀ + 4)), ‖diagInput E.value b w - 1‖ ≤ 1 / 2 := by
  intro w hw
  have hpos : 0 < 4 * M₀ + 4 := by linarith
  have hρa_pos : 0 < ρ / (4 * M₀ + 4) := div_pos hρ hpos
  rw [diagInput_eq]
  exact polyC_value_near_one E M₀ ρ hM₀ hρ hE ω₀ hpoly hone _
    (diagArg_mem_polyC b (complexify ω₀) hρa_pos hw)

private theorem diagArg_complexify_im_zero {k r : ℕ} (b : Fin r → ℚ) (x : Space (k + r + 1))
    (i : Fin (k + r + 1)) :
    (diagArg b (complexify x) i).im = 0 := by
  unfold diagArg maskProf
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp [mkArgC, argOrdC, complexify]
    · simp only [mkArgC, argProfC, Fin.append_left, Fin.append_right, complexify]
      split_ifs <;> simp
  · simp [mkArgC]

private theorem diagArg_complexify_eq {k r : ℕ} (b : Fin r → ℚ) (x : Space (k + r + 1)) :
    diagArg b (complexify x) = complexify (fun i => (diagArg b (complexify x) i).re) := by
  funext i
  apply Complex.ext
  · rfl
  · simp [complexify, diagArg_complexify_im_zero]

private theorem diagInput_real {k r : ℕ} (b : Fin r → ℚ) (E : BoundedAnalyticField (k + r + 1))
    (M₀ ρ : ℝ) (hM₀ : 0 < M₀) (hρ : 0 < ρ) (ω₀ : Space k)
    (hpoly : polyC (complexify ω₀) 0 ρ ⊆ E.domain) :
    ∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) (ρ / (4 * M₀ + 4)) →
      (diagInput E.value b (complexify x)).im = 0 := by
  intro x hx
  have hpos : 0 < 4 * M₀ + 4 := by linarith
  have hρa_pos : 0 < ρ / (4 * M₀ + 4) := div_pos hρ hpos
  have hρa_le : ρ / (4 * M₀ + 4) ≤ ρ := by
    rw [div_le_iff₀ hpos]
    nlinarith
  rw [diagInput_eq]
  set y : Space (k + r + 1) := fun i => (diagArg b (complexify x) i).re
  have hy : diagArg b (complexify x) = complexify y := diagArg_complexify_eq b x
  have hmem : complexify y ∈ E.domain := by
    rw [← hy]
    exact hpoly (polyC_mono (complexify ω₀) hρa_le
      (diagArg_mem_polyC b (complexify ω₀) hρa_pos hx))
  rw [hy]
  exact E.real_values y hmem

private theorem diagArg_conjC {k r : ℕ} (b : Fin r → ℚ) (w : ComplexSpace (k + r + 1)) :
    diagArg b (conjC w) = conjC (diagArg b w) := by
  funext i
  unfold diagArg maskProf conjC
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp [mkArgC, argOrdC]
    · simp only [mkArgC, argProfC, Fin.append_left, Fin.append_right]
      split_ifs <;> simp
  · simp [mkArgC]

private theorem diagInput_conj {k r : ℕ} (b : Fin r → ℚ) (E : BoundedAnalyticField (k + r + 1))
    (M₀ ρ : ℝ) (hM₀ : 0 < M₀) (hρ : 0 < ρ) (ω₀ : Space k)
    (hpoly : polyC (complexify ω₀) 0 ρ ⊆ E.domain) :
    ∀ w ∈ baseBoxC (complexify ω₀) (ρ / (4 * M₀ + 4)),
      diagInput E.value b (conjC w) = star (diagInput E.value b w) := by
  intro w hw
  have hpos : 0 < 4 * M₀ + 4 := by linarith
  have hρa_pos : 0 < ρ / (4 * M₀ + 4) := div_pos hρ hpos
  have hρa_le : ρ / (4 * M₀ + 4) ≤ ρ := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have hmem : diagArg b w ∈ polyC (complexify ω₀) 0 ρ :=
    polyC_mono (complexify ω₀) hρa_le (diagArg_mem_polyC b (complexify ω₀) hρa_pos hw)
  have hconj := conj_symm_polyC E ω₀ 0 hpoly (diagArg b w) hmem
  rw [diagInput_eq, diagInput_eq, diagArg_conjC]
  exact hconj

/-- The pure part of a factor bounded by `M₀` on the polydisc of radius `ρ` around
a real center, with value `1` there, is analytic, within `1/2` of `1`, real and
conjugation symmetric on the base box of radius `ρ / (4 M₀ + 4)`. -/
theorem diag_input_props {k r : ℕ} (b : Fin r → ℚ) (E : BoundedAnalyticField (k + r + 1))
    (M₀ ρ : ℝ) (hM₀ : 0 < M₀) (hρ : 0 < ρ) (hE : E.bound ≤ M₀) (ω₀ : Space k)
    (hpoly : polyC (complexify ω₀) 0 ρ ⊆ E.domain)
    (hone : E.value (mkArgC (complexify ω₀) 0 0) = 1) :
    (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' →
      diagInput E.value b w = diagInput E.value b w') ∧
    AnalyticOnNhd ℂ (diagInput E.value b) (baseBoxC (complexify ω₀) (ρ / (4 * M₀ + 4))) ∧
    (∀ w ∈ polyC (complexify ω₀) 0 (ρ / (4 * M₀ + 4)), ‖E.value w - 1‖ ≤ 1 / 2) ∧
    (∀ w ∈ baseBoxC (complexify ω₀) (ρ / (4 * M₀ + 4)), ‖diagInput E.value b w - 1‖ ≤ 1 / 2) ∧
    (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) (ρ / (4 * M₀ + 4)) →
      (diagInput E.value b (complexify x)).im = 0) ∧
    (∀ w ∈ baseBoxC (complexify ω₀) (ρ / (4 * M₀ + 4)),
      diagInput E.value b (conjC w) = star (diagInput E.value b w)) := by
  refine ⟨diagInput_read E.value b,
    diagInput_analytic b E M₀ ρ hM₀ hρ ω₀ hpoly,
    polyC_value_near_one E M₀ ρ hM₀ hρ hE ω₀ hpoly hone,
    diagInput_near_one b E M₀ ρ hM₀ hρ hE ω₀ hpoly hone,
    diagInput_real b E M₀ ρ hM₀ hρ ω₀ hpoly,
    diagInput_conj b E M₀ ρ hM₀ hρ ω₀ hpoly⟩

end Hilbert16.PowerAnnuli
