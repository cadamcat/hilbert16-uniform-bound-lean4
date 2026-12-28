import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerJetGevreyWide
import Hilbert16.OneRateLayers.Pending.LayerValueWide
/-!
# Taylor coefficients of the layer value with the inverse clock kept
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

set_option maxHeartbeats 1000000

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S} {E : FlagChartExtension D}

private def sliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem sliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    sliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [sliceDirs]

private theorem sliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (sliceDirs (n := n) (i :: w)) = sliceDirs w := by
  funext r
  change sliceDirs (n := n) (i :: w) r.succ = sliceDirs (n := n) w r
  simp [sliceDirs]

private theorem profileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (sliceDirs word) := by
  induction word generalizing X with
  | nil =>
    simp [complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
    have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
      hroom.preimage (Continuous.prodMk continuous_id continuous_const)
    have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
      (hv (X, c) hX).contDiffAt
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
      hAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
    have hev : complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[𝓝 X]
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (sliceDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    change fderiv ℂ (complexProfileJet rest (fun Z => v (Z, c))) X (Pi.single i 1) = _
    rw [hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (sliceDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (sliceDirs rest)
    have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq]
      exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
        (differentiableAt_const _)
    have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
        ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq, fderiv_add_const]
      exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
    have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
      have hcomp := fderiv_comp (x := X) hg hincl
      rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
      simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
    have hsucc :=
      hdiff.iteratedFDeriv_succ_apply_left' (m := sliceDirs (n := n) (i :: rest))
    rw [sliceDirs_cons_zero, sliceDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

private theorem smallTaylorCoeff_eq_slice_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  have h := profileJet_slice_eq_iterated hroom hv y.2 (multiIndexList β) (hyeta.symm ▸ hy)
  rw [h, ← hyeta]
  rfl
private lemma flagFirstIndex_eq_of_leading {m : ℕ} {ν : Space m} (i : Fin m)
    (hpos : ν i ≠ 0) (hzero : ∀ j : Fin m, j < i → ν j = 0) :
    flagFirstIndex ν = i.val := by
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := ⟨i.val, i.isLt, hpos⟩
  have hle : Nat.find hex ≤ i.val := Nat.find_min' hex ⟨i.isLt, hpos⟩
  have hge : i.val ≤ Nat.find hex := by
    by_contra hlt
    have hlt' : Nat.find hex < i.val := not_le.mp hlt
    obtain ⟨hl, hne⟩ := Nat.find_spec hex
    have hj : (⟨Nat.find hex, hl⟩ : Fin m) < i := hlt'
    exact hne (hzero ⟨Nat.find hex, hl⟩ hj)
  have heq : Nat.find hex = i.val := le_antisymm hle hge
  unfold flagFirstIndex
  split_ifs
  exact heq

private lemma layerBoundedBox_sub_doubled {N : LayerFormalNormalization R}
    {B : LayerLibrarySize N} {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius)) :
    w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have ha : 3 / 2 * B.amplitude < 2 * B.amplitude := by
    linarith [B.amplitude_positive]
  have hi : 3 / 2 * B.inputRadius < 2 * B.inputRadius := by
    linarith [B.input_positive]
  have hp : 3 / 2 * B.parameterRadius < 2 * B.parameterRadius := by
    linarith [B.parameter_positive]
  exact ⟨h1.trans ha, h2.trans ha, h3.trans hi, h4.trans hp⟩

private lemma layerTheta_sub_eq {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (y y' : (Fin (m + 3) → ℂ) × ComplexSpace n) (hy2 : y'.2 = y.2) :
    layerTheta Y y' - layerTheta Y y =
      (∑ l : Fin m, (layerRatioCoeff A l : ℂ) * (y'.1 (layerRatioIndex l) - y.1 (layerRatioIndex l))) +
        (Y.clock.value y.2) * (y'.1 2 - y.1 2) := by
  unfold layerTheta
  rw [hy2]
  have hring : (∑ l : Fin m, (layerRatioCoeff A l : ℂ) * y'.1 (layerRatioIndex l) +
        Y.clock.value y.2 * y'.1 2) -
      (∑ l : Fin m, (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l) +
        Y.clock.value y.2 * y.1 2) =
      (∑ l : Fin m, (layerRatioCoeff A l : ℂ) * y'.1 (layerRatioIndex l) -
        ∑ l : Fin m, (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l)) +
      (Y.clock.value y.2 * y'.1 2 -
        Y.clock.value y.2 * y.1 2) := by ring
  rw [hring, ← Finset.sum_sub_distrib]
  have h1 : ∀ l : Fin m, (layerRatioCoeff A l : ℂ) * y'.1 (layerRatioIndex l) -
      (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l) =
      (layerRatioCoeff A l : ℂ) * (y'.1 (layerRatioIndex l) - y.1 (layerRatioIndex l)) := fun l => by ring
  simp_rw [h1]
  ring

private theorem smallTaylorCoeff_norm_le_radii {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y0 : (Fin p → ℂ) × ComplexSpace n} {r : Fin p → ℝ} (hr : ∀ i, 0 < r i) {M : ℝ}
    (hpoly : ∀ y : (Fin p → ℂ) × ComplexSpace n, y.2 = y0.2 →
      (∀ t, ‖y.1 t - y0.1 t‖ ≤ r t) → y ∈ room ∧ ‖v y‖ ≤ M)
    (β : Fin p → ℕ) :
    ‖smallTaylorCoeff v y0 β‖ ≤ M * ∏ t, (r t)⁻¹ ^ (β t) := by
  have hy0 : y0 ∈ room ∧ ‖v y0‖ ≤ M := by
    apply hpoly y0 rfl
    intro t
    simpa using (hr t).le
  let g : ComplexSpace p → ℂ := fun X => v (X, y0.2)
  let U : Set (ComplexSpace p) := {X | (X, y0.2) ∈ room}
  have hUopen : IsOpen U := hroom.preimage (Continuous.prodMk continuous_id continuous_const)
  have hg : AnalyticOnNhd ℂ g U := by
    intro X hX
    exact (hv (X, y0.2) hX).comp₂ analyticAt_id analyticAt_const
  have hUp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y0.1 i‖ ≤ r i) → Y ∈ U := by
    intro Y hY
    exact (hpoly (Y, y0.2) rfl hY).1
  have hMp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y0.1 i‖ ≤ r i) → ‖g Y‖ ≤ M := by
    intro Y hY
    exact (hpoly (Y, y0.2) rfl hY).2
  have hjet := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le
    (c := y0.1) (r := r) hg hr hUp hMp β
  rw [smallTaylorCoeff_eq_slice_jet hroom hv hy0.1 β]
  simpa [g, multiIndexList] using hjet

/- Proof sketch. (The clock term of `Θ` in `layerTheta` is `o · y₂`, 07-regular.tex:436–445.) Write `G := (exists_layerJetCoefficient_gevrey_wide X C word κ).choose`. For `lead < j` the arguments `ζ` (index 0) and `Z_i ζ` (index 1) are early (first index `lead`, as in Pending/LayerTaylorBound.lean), so `y.1 0 = y.1 1 = 0`; by `hβ` the multi-index lives on early arguments, and by `hσ` the argument `h₀` (index 2) is not early, so `β 2 = 0` and `y.1 2` is not differentiated. `layerValue … κ d y = ∑_{ℓ ≤ κ} c_{κ ℓ d}(w) y₀^{κ-ℓ} (A₀ y₁ (1 + Θ))^ℓ (y₂ (1 + Θ)⁻¹)^d` with `w = layerBoundedPointAt Y y.2` fixed in early directions. Let `r₀ := 1 / (32 * (1 + ∑ l, |layerRatioCoeff A l| + K₀ / layerLeadCoeff A))` and `r_d := r₀ / (1 + d)`. On the polydisc of radius `r_d` in the early coordinates about `y`, `|Θ' - Θ| ≤ 1/(32 (1 + d))` (`hK₀`), so `‖1 + Θ'‖ ≥ ‖1 + Θ‖ - 1/(32(1+d))` with `‖1 + Θ‖ ≥ 5/8`, hence `‖1 + Θ'‖^{-d} ≤ e · ‖1 + Θ‖^{-d}` (`(1 - x/d)^{-d} ≤ e^{2x}`-type bound); `‖c‖ ≤ G^(d+1) d!` on the `3/2` box; `‖y₀'‖, ‖y₁'‖ ≤ r₀ ≤ 1`. So the value is bounded there by `M₀ G^(d+1) d! (‖y.1 2‖ / ‖1 + Θ‖)^d`, `M₀ := 3 (κ + 1) (2 A₀ + 2)^κ`, and analytic (`analyticOnNhd_layerValue_wide`). Cauchy estimates along the coordinate directions of `multiIndexList β` with radius `r_d / (|β| + 1)` (iterated one-variable Cauchy estimate as in `complexIndependentJet_bound_of_ball`) give the factor `((|β| + 1)(1 + d) / r₀)^{|β|}`; take `Cβ := M₀ ((|β| + 1) / r₀)^{|β|}`. -/
/-- Before the first index of the inverse leading clock, the Taylor coefficients in the early arguments of the inverse-degree-`d` layer value are bounded by `Cβ (1 + d)^{|β|} G^{d+1} d! (|h₀| / |1 + Θ|)^d`, `G` the Gevrey constant on the enlarged box. Source: `07-regular.tex:459–526`. -/
theorem layerValue_smallTaylorCoeff_bound_weighted (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) (κ j : ℕ) (hl : (layerLeadNode A).val < j)
    (hσ : j ≤ layerInverseIndex A) {K₀ : ℝ} (hK₀ : ∀ w ∈ Y.ordinaryDomain, ‖Y.clock.value w‖ ≤ K₀)
    (β : Fin (m + 3) → ℕ) (hβ : ∀ t, β t ≠ 0 → (layerPresentation X C word Y 0 0).Early j t) :
    ∃ Cβ : ℝ, 0 ≤ Cβ ∧ ∀ (d : ℕ) (y : (Fin (m + 3) → ℂ) × ComplexSpace n), y.2 ∈ Y.ordinaryDomain →
      layerBoundedPointAt Y y.2 ∈
        layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) →
      (∀ t, (layerPresentation X C word Y 0 0).Early j t → y.1 t = 0) → ‖layerTheta Y y‖ ≤ 3 / 8 →
      ‖smallTaylorCoeff (layerValue X C word Y κ d) y β‖ ≤
        Cβ * (1 + d : ℝ) ^ (∑ t, β t) * (exists_layerJetCoefficient_gevrey_wide X C word κ).choose ^ (d + 1) *
          (d.factorial : ℝ) * (‖y.1 2‖ / ‖1 + layerTheta Y y‖) ^ d := by
  have hA0 : 0 < layerLeadCoeff A := layerLeadCoeff_pos A
  have hβ2 : β (2 : Fin (m + 3)) = 0 := by
    by_contra hne
    set t2 : Fin (m + 3) := ⟨2, by omega⟩
    have h2eq : (2 : Fin (m + 3)) = t2 := Fin.ext rfl
    have hearly2 : (layerPresentation X C word Y 0 0).Early j t2 := by
      have h := hβ (2 : Fin (m + 3)) hne
      simpa [h2eq] using h
    have hexp : (layerPresentation X C word Y 0 0).exponent t2 =
        F.coefficient (layerLeadNode A) := by
      show layerExponent A t2 = F.coefficient (layerLeadNode A)
      unfold layerExponent
      simp [t2]
    have hlt : flagFirstIndex (F.coefficient (layerLeadNode A)) < j := by
      have h := hearly2
      simp only [FlagPresentation.Early] at h
      simpa [hexp] using h
    have hle : j ≤ flagFirstIndex (F.coefficient (layerLeadNode A)) := hσ
    omega
  set Kp : ℝ := max 0 K₀ with hKpdef
  have hKp_nonneg : 0 ≤ Kp := le_max_left 0 K₀
  have hsum_nonneg : 0 ≤ ∑ l : Fin m, |layerRatioCoeff A l| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  set D : ℝ := 1 + (∑ l : Fin m, |layerRatioCoeff A l|) + Kp with hDdef
  have hD_one : 1 ≤ D := by rw [hDdef]; linarith
  have hD_pos : 0 < D := by linarith
  have hDne : D ≠ 0 := ne_of_gt hD_pos
  set r₀ : ℝ := (1 / 32) / D with hr0def
  have hr0_pos : 0 < r₀ := div_pos (by norm_num) hD_pos
  have hr0_D : D * r₀ = 1 / 32 := by
    rw [hr0def, mul_div_assoc', mul_comm, mul_div_assoc, div_self hDne, mul_one]
  have hr0_le_one : r₀ ≤ 1 := by
    rw [hr0def, div_le_one hD_pos]
    linarith
  refine ⟨(κ + 1 : ℝ) * (2 * layerLeadCoeff A + 2) ^ κ * Real.exp (1 / 10) * r₀⁻¹ ^ (∑ t, β t),
    ?_, ?_⟩
  · have hbase : (0 : ℝ) ≤ 2 * layerLeadCoeff A + 2 := by linarith
    have hinv : (0 : ℝ) ≤ r₀⁻¹ := inv_nonneg.mpr hr0_pos.le
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hbase κ))
      (Real.exp_pos _).le) (pow_nonneg hinv _)
  intro d y hy2 hyb hearly hθ
  set G : ℝ := (exists_layerJetCoefficient_gevrey_wide X C word κ).choose with hGdef
  have hGpos : 0 < G := by
    simpa [hGdef] using (exists_layerJetCoefficient_gevrey_wide X C word κ).choose_spec.1
  have hG : ∀ k ≤ κ, ∀ l j w, w ∈ layerBoundedBox S (3 / 2 * B.amplitude)
      (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) →
      ‖layerJetCoefficient C word X.coefficient k l j w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ) := by
    simpa [hGdef] using (exists_layerJetCoefficient_gevrey_wide X C word κ).choose_spec.2
  set a : ℝ := ‖y.1 2‖ with hadef
  set b : ℝ := ‖1 + layerTheta Y y‖ with hbdef
  have ha_nonneg : 0 ≤ a := by rw [hadef]; exact norm_nonneg _
  have hb_ge : 5 / 8 ≤ b := by
    have htri : ‖(1 : ℂ)‖ - ‖-layerTheta Y y‖ ≤ ‖(1 : ℂ) - (-layerTheta Y y)‖ :=
      norm_sub_norm_le _ _
    simp only [norm_one, norm_neg, sub_neg_eq_add] at htri
    rw [hbdef]
    linarith
  have hb_pos : 0 < b := by linarith
  set r_d : ℝ := r₀ / (1 + d) with hrddef
  have hrd_pos : 0 < r_d := div_pos hr0_pos (by positivity)
  have hrd_le_one : r_d ≤ 1 := by
    rw [hrddef]
    have h1 : (1 : ℝ) ≤ 1 + d := by
      have hdn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      linarith
    calc r₀ / (1 + d : ℝ) ≤ 1 / (1 + d : ℝ) :=
          div_le_div_of_nonneg_right hr0_le_one (by positivity)
      _ ≤ 1 := by
          rw [div_le_one (by positivity : (0 : ℝ) < 1 + (d : ℝ))]
          exact h1
  have hrd_D_d : D * r_d = (1 / 32) / (1 + (d : ℝ)) := by
    rw [hrddef, ← mul_div_assoc, hr0_D]
  have hearly0 : y.1 0 = 0 := by
    apply hearly (0 : Fin (m + 3))
    have hpos : (layerPrimary A).coefficient (layerLeadNode A) ≠ 0 := ne_of_gt hA0
    have hzero : ∀ l : Fin m, l < layerLeadNode A → (layerPrimary A).coefficient l = 0 :=
      (layerPrimary A).positive_leading.choose_spec.2
    have hfirst : flagFirstIndex ((layerPrimary A).coefficient) = (layerLeadNode A).val :=
      flagFirstIndex_eq_of_leading (layerLeadNode A) hpos hzero
    have he : layerExponent A (0 : Fin (m + 3)) = (layerPrimary A).coefficient := by
      unfold layerExponent
      simp
    change flagFirstIndex (layerExponent A (0 : Fin (m + 3))) < j
    rw [he, hfirst]
    exact hl
  have hearly1 : y.1 1 = 0 := by
    apply hearly (1 : Fin (m + 3))
    let i := layerLeadNode A
    have hpos : ((layerPrimary A).coefficient - F.coefficient i) i ≠ 0 := by
      have h1 : F.coefficient i i = 0 := F.triangular i i (le_refl i)
      simp only [Pi.sub_apply, h1, sub_zero]
      exact ne_of_gt hA0
    have hzero : ∀ l : Fin m, l < i → ((layerPrimary A).coefficient - F.coefficient i) l = 0 := by
      intro l hl_i
      have h1 : (layerPrimary A).coefficient l = 0 :=
        (layerPrimary A).positive_leading.choose_spec.2 l hl_i
      have h2 : F.coefficient i l = 0 := F.triangular i l (le_of_lt hl_i)
      simp only [Pi.sub_apply, h1, h2, sub_zero]
    have hfirst : flagFirstIndex ((layerPrimary A).coefficient - F.coefficient i) = i.val :=
      flagFirstIndex_eq_of_leading i hpos hzero
    have he : layerExponent A (1 : Fin (m + 3)) = (layerPrimary A).coefficient - F.coefficient i := by
      unfold layerExponent
      simp [i]
    change flagFirstIndex (layerExponent A (1 : Fin (m + 3))) < j
    rw [he, hfirst]
    exact hl
  let room := {v : (Fin (m + 3) → ℂ) × ComplexSpace n |
    AnalyticAt ℂ (layerValue X C word Y κ d) v}
  have hroom : IsOpen room := isOpen_analyticAt ℂ (layerValue X C word Y κ d)
  have hv : AnalyticOnNhd ℂ (layerValue X C word Y κ d) room := fun _ h => h
  set Cd : ℝ := (κ + 1 : ℝ) * G ^ (d + 1) * (d.factorial : ℝ) * (2 * layerLeadCoeff A + 2) ^ κ
    with hCd
  have hpoly : ∀ (ε : ℝ), 0 < ε → ε ≤ r_d → ∀ Z : Fin (m + 3) → ℂ,
      (∀ t, ‖Z t - y.1 t‖ ≤ (if β t = 0 then ε else r_d)) →
      ((Z, y.2) ∈ room ∧ ‖layerValue X C word Y κ d (Z, y.2)‖ ≤
        Cd * ((a + ε) / (b - D * (r_d + ε))) ^ d) := by
    intro ε hε0 hεrd Z hZ
    have hrloc_le : ∀ t : Fin (m + 3), (if β t = 0 then ε else r_d) ≤ r_d + ε := by
      intro t
      by_cases h : β t = 0
      · rw [if_pos h]; linarith
      · rw [if_neg h]; linarith
    have hrloc_le_one : ∀ t : Fin (m + 3), (if β t = 0 then ε else r_d) ≤ 1 := by
      intro t
      by_cases h : β t = 0
      · rw [if_pos h]; linarith
      · rw [if_neg h]; exact hrd_le_one
    have hpert : ‖layerTheta Y (Z, y.2) - layerTheta Y y‖ ≤ D * (r_d + ε) := by
      have hnorm : ‖layerTheta Y (Z, y.2) - layerTheta Y y‖ ≤
          (∑ l : Fin m, |layerRatioCoeff A l| * (r_d + ε)) + Kp * (r_d + ε) := by
        rw [layerTheta_sub_eq Y y (Z, y.2) rfl]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((hZ (layerRatioIndex l)).trans (hrloc_le _))
            (abs_nonneg _)
        · rw [norm_mul]
          have hclk : ‖Y.clock.value y.2‖ ≤ Kp := (hK₀ y.2 hy2).trans (le_max_right 0 K₀)
          exact mul_le_mul hclk ((hZ 2).trans (hrloc_le 2)) (norm_nonneg _) hKp_nonneg
      have hcomb : (∑ l : Fin m, |layerRatioCoeff A l| * (r_d + ε)) + Kp * (r_d + ε) =
          ((∑ l : Fin m, |layerRatioCoeff A l|) + Kp) * (r_d + ε) := by
        rw [← Finset.sum_mul, ← add_mul]
      rw [hcomb] at hnorm
      have hleD : (∑ l : Fin m, |layerRatioCoeff A l|) + Kp ≤ D := by
        rw [hDdef]; linarith
      exact hnorm.trans (mul_le_mul_of_nonneg_right hleD (by linarith))
    have hDrd16 : D * (r_d + ε) ≤ 1 / 16 := by
      have h2 : r_d + ε ≤ 2 * r_d := by linarith
      calc D * (r_d + ε) ≤ D * (2 * r_d) := mul_le_mul_of_nonneg_left h2 hD_pos.le
        _ = 2 * (D * r_d) := by ring
        _ = 2 * ((1 / 32) / (1 + (d : ℝ))) := by rw [hrd_D_d]
        _ ≤ 2 * (1 / 32) := by
            have hle : (1 / 32 : ℝ) / (1 + (d : ℝ)) ≤ 1 / 32 := by
              rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + (d : ℝ))]
              have hdn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
              nlinarith
            linarith
        _ = 1 / 16 := by norm_num
    have hθ'_le : ‖layerTheta Y (Z, y.2)‖ ≤ 7 / 16 := by
      have htri : ‖layerTheta Y (Z, y.2)‖ - ‖layerTheta Y y‖ ≤
          ‖layerTheta Y (Z, y.2) - layerTheta Y y‖ := norm_sub_norm_le _ _
      linarith
    have hθ'_lt : ‖layerTheta Y (Z, y.2)‖ < 1 / 2 := by linarith
    have hb'_le : b - D * (r_d + ε) ≤ ‖1 + layerTheta Y (Z, y.2)‖ := by
      have h := norm_sub_norm_le (1 + layerTheta Y y) (-(layerTheta Y (Z, y.2) - layerTheta Y y))
      have heq : (1 + layerTheta Y y) - (-(layerTheta Y (Z, y.2) - layerTheta Y y)) =
          1 + layerTheta Y (Z, y.2) := by ring
      rw [heq] at h
      simp only [norm_neg] at h
      have hb' : ‖1 + layerTheta Y y‖ - D * (r_d + ε) ≤ ‖1 + layerTheta Y (Z, y.2)‖ := by
        linarith [hpert]
      simpa [hbdef] using hb'
    have hb'_pos : 0 < b - D * (r_d + ε) := by
      have h1 : 5 / 8 - 1 / 16 ≤ b - D * (r_d + ε) := by linarith
      linarith
    have h1θ'_pos : 0 < ‖1 + layerTheta Y (Z, y.2)‖ := by linarith
    have h1θ'_le_two : ‖1 + layerTheta Y (Z, y.2)‖ ≤ 2 := by
      have h := norm_add_le (1 : ℂ) (layerTheta Y (Z, y.2))
      simp only [norm_one] at h
      linarith
    have hZ0 : ‖Z 0‖ ≤ 1 := by
      have hdev : ‖Z 0 - y.1 0‖ ≤ (if β 0 = 0 then ε else r_d) := hZ 0
      rw [hearly0, sub_zero] at hdev
      exact hdev.trans (hrloc_le_one 0)
    have hZ1 : ‖Z 1‖ ≤ 1 := by
      have hdev : ‖Z 1 - y.1 1‖ ≤ (if β 1 = 0 then ε else r_d) := hZ 1
      rw [hearly1, sub_zero] at hdev
      exact hdev.trans (hrloc_le_one 1)
    have hZ2 : ‖Z 2‖ ≤ a + ε := by
      have hdev : ‖Z 2 - y.1 2‖ ≤ ε := by
        have h := hZ (2 : Fin (m + 3))
        rwa [if_pos hβ2] at h
      calc ‖Z 2‖ = ‖(Z 2 - y.1 2) + y.1 2‖ := by rw [sub_add_cancel]
        _ ≤ ‖Z 2 - y.1 2‖ + ‖y.1 2‖ := norm_add_le _ _
        _ ≤ a + ε := by rw [hadef]; linarith
    have hterm_le : ∀ ℓ ∈ Finset.range (κ + 1),
        ‖layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y.2) *
          Z 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * Z 1 * (1 + layerTheta Y (Z, y.2))) ^ ℓ *
          (Z 2 * (1 + layerTheta Y (Z, y.2))⁻¹) ^ d‖ ≤
          G ^ (d + 1) * (d.factorial : ℝ) * (2 * layerLeadCoeff A + 2) ^ κ *
            ((a + ε) / (b - D * (r_d + ε))) ^ d := by
      intro ℓ hℓ
      have hℓκ : ℓ ≤ κ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
      have hc_le : ‖layerJetCoefficient C word X.coefficient κ ℓ d
          (layerBoundedPointAt Y y.2)‖ ≤ G ^ (d + 1) * (d.factorial : ℝ) :=
        hG κ (le_refl κ) ℓ d (layerBoundedPointAt Y y.2) hyb
      have h0_le : ‖Z 0 ^ (κ - ℓ)‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hZ0
      have h1_le : ‖((layerLeadCoeff A : ℂ) * Z 1 * (1 + layerTheta Y (Z, y.2))) ^ ℓ‖ ≤
          (2 * layerLeadCoeff A + 2) ^ κ := by
        rw [norm_pow]
        have hbase : ‖(layerLeadCoeff A : ℂ) * Z 1 * (1 + layerTheta Y (Z, y.2))‖ ≤
            2 * layerLeadCoeff A := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA0.le]
          calc layerLeadCoeff A * ‖Z 1‖ * ‖1 + layerTheta Y (Z, y.2)‖
              ≤ layerLeadCoeff A * 1 * 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hZ1 hA0.le) h1θ'_le_two (norm_nonneg _)
                  (by nlinarith [hA0.le])
            _ = 2 * layerLeadCoeff A := by ring
        have hbase2 : ‖(layerLeadCoeff A : ℂ) * Z 1 * (1 + layerTheta Y (Z, y.2))‖ ≤
            2 * layerLeadCoeff A + 2 := by linarith
        have hpow1 : ‖(layerLeadCoeff A : ℂ) * Z 1 * (1 + layerTheta Y (Z, y.2))‖ ^ ℓ ≤
            (2 * layerLeadCoeff A + 2) ^ ℓ :=
          pow_le_pow_left₀ (norm_nonneg _) hbase2 ℓ
        have hpow2 : (2 * layerLeadCoeff A + 2) ^ ℓ ≤ (2 * layerLeadCoeff A + 2) ^ κ :=
          pow_le_pow_right₀ (by linarith) hℓκ
        exact hpow1.trans hpow2
      have hd_le : ‖(Z 2 * (1 + layerTheta Y (Z, y.2))⁻¹) ^ d‖ ≤
          ((a + ε) / (b - D * (r_d + ε))) ^ d := by
        rw [norm_pow]
        have hbase : ‖Z 2 * (1 + layerTheta Y (Z, y.2))⁻¹‖ ≤
            (a + ε) / (b - D * (r_d + ε)) := by
          rw [norm_mul, norm_inv]
          have hinv : ‖1 + layerTheta Y (Z, y.2)‖⁻¹ ≤ (b - D * (r_d + ε))⁻¹ := by
            have h := one_div_le_one_div_of_le hb'_pos hb'_le
            simpa [one_div] using h
          calc ‖Z 2‖ * ‖1 + layerTheta Y (Z, y.2)‖⁻¹
              ≤ (a + ε) * (b - D * (r_d + ε))⁻¹ :=
                mul_le_mul hZ2 hinv (inv_nonneg.mpr h1θ'_pos.le) (by linarith)
            _ = (a + ε) / (b - D * (r_d + ε)) := by rw [div_eq_mul_inv]
        exact pow_le_pow_left₀ (norm_nonneg _) hbase d
      rw [norm_mul, norm_mul, norm_mul]
      have hstep1 : ‖layerJetCoefficient C word X.coefficient κ ℓ d
            (layerBoundedPointAt Y y.2)‖ * ‖Z 0 ^ (κ - ℓ)‖ ≤
          G ^ (d + 1) * (d.factorial : ℝ) := by
        calc _ ≤ (G ^ (d + 1) * (d.factorial : ℝ)) * 1 :=
              mul_le_mul hc_le h0_le (norm_nonneg _) (by positivity)
          _ = G ^ (d + 1) * (d.factorial : ℝ) := by ring
      have hGd_nonneg : (0 : ℝ) ≤ G ^ (d + 1) * (d.factorial : ℝ) :=
        mul_nonneg (pow_nonneg hGpos.le _) (Nat.cast_nonneg _)
      have hstep2 : ‖layerJetCoefficient C word X.coefficient κ ℓ d
            (layerBoundedPointAt Y y.2)‖ * ‖Z 0 ^ (κ - ℓ)‖ *
            ‖((layerLeadCoeff A : ℂ) * Z 1 * (1 + layerTheta Y (Z, y.2))) ^ ℓ‖ ≤
          (G ^ (d + 1) * (d.factorial : ℝ)) * (2 * layerLeadCoeff A + 2) ^ κ :=
        mul_le_mul hstep1 h1_le (norm_nonneg _) hGd_nonneg
      have hB_nonneg : (0 : ℝ) ≤ (G ^ (d + 1) * (d.factorial : ℝ)) *
          (2 * layerLeadCoeff A + 2) ^ κ :=
        mul_nonneg hGd_nonneg (pow_nonneg (by linarith) _)
      exact mul_le_mul hstep2 hd_le (norm_nonneg _) hB_nonneg
    have hZroom : (Z, y.2) ∈ room := by
      have hwide : (Z, y.2) ∈ layerWideRoom (B := B) Y := by
        refine ⟨hy2, ?_, hθ'_lt⟩
        exact layerBoundedBox_sub_doubled hyb
      exact analyticOnNhd_layerValue_wide X C word Y κ d _ hwide
    refine ⟨hZroom, ?_⟩
    unfold layerValue
    refine (norm_sum_le _ _).trans ?_
    have hsum_le := Finset.sum_le_sum hterm_le
    have hcard : ∑ ℓ ∈ Finset.range (κ + 1),
        (G ^ (d + 1) * (d.factorial : ℝ) * (2 * layerLeadCoeff A + 2) ^ κ *
          ((a + ε) / (b - D * (r_d + ε))) ^ d) =
        Cd * ((a + ε) / (b - D * (r_d + ε))) ^ d := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hCd]
      push_cast
      ring
    rw [hcard] at hsum_le
    exact hsum_le
  set K : ℝ := (r_d)⁻¹ ^ (∑ t, β t) with hKdef
  have key : ∀ (ε : ℝ), 0 < ε → ε ≤ r_d →
      ‖smallTaylorCoeff (layerValue X C word Y κ d) y β‖ ≤
        Cd * ((a + ε) / (b - D * (r_d + ε))) ^ d * K := by
    intro ε hε0 hεrd
    have hrpos : ∀ t : Fin (m + 3), 0 < (if β t = 0 then ε else r_d) := by
      intro t
      by_cases h : β t = 0
      · simpa [h] using hε0
      · simpa [h] using hrd_pos
    have hpolyε : ∀ Z : (Fin (m + 3) → ℂ) × ComplexSpace n, Z.2 = y.2 →
        (∀ t, ‖Z.1 t - y.1 t‖ ≤ (if β t = 0 then ε else r_d)) →
        Z ∈ room ∧ ‖layerValue X C word Y κ d Z‖ ≤
          Cd * ((a + ε) / (b - D * (r_d + ε))) ^ d := by
      rintro ⟨Z1, Z2⟩ hZ2 hdev
      have hZ2' : Z2 = y.2 := hZ2
      have h := hpoly ε hε0 hεrd Z1 (fun t => by simpa using hdev t)
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, ?_⟩
      · rw [hZ2']; exact h1
      · rw [hZ2']; exact h2
    have h := smallTaylorCoeff_norm_le_radii hroom hv (y0 := y)
      (r := fun t : Fin (m + 3) => if β t = 0 then ε else r_d) hrpos hpolyε β
    have hprod : ∏ t : Fin (m + 3), ((if β t = 0 then ε else r_d))⁻¹ ^ (β t) =
        (r_d)⁻¹ ^ (∑ t, β t) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro t _
      by_cases h : β t = 0
      · simp [h]
      · simp [h]
    rw [hprod] at h
    exact h
  have hDrd_bound : D * r_d ≤ 1 / 32 := by
    rw [hrd_D_d]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + (d : ℝ))]
    have hdn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith
  have hden0 : b - D * (r_d + (0 : ℝ)) ≠ 0 := by
    have hpos : 0 < b - D * (r_d + 0) := by
      have h1 : D * (r_d + 0) = D * r_d := by ring
      rw [h1]
      linarith
    exact ne_of_gt hpos
  have hu_cont : ContinuousAt (fun ε : ℝ => ((a + ε) / (b - D * (r_d + ε))) ^ d) 0 := by
    apply ContinuousAt.pow
    exact ((continuousAt_const.add continuousAt_id).div
      (continuousAt_const.sub (continuousAt_const.mul (continuousAt_const.add continuousAt_id)))
      hden0)
  have hlim : Tendsto (fun ε : ℝ => Cd * ((a + ε) / (b - D * (r_d + ε))) ^ d * K)
      (𝓝[>] (0 : ℝ)) (𝓝 (Cd * (a / (b - D * r_d)) ^ d * K)) := by
    have hc : ContinuousAt (fun ε : ℝ => Cd * ((a + ε) / (b - D * (r_d + ε))) ^ d * K) 0 :=
      (continuousAt_const.mul hu_cont).mul continuousAt_const
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ)))
    simpa using h
  have hmain : ‖smallTaylorCoeff (layerValue X C word Y κ d) y β‖ ≤
      Cd * (a / (b - D * r_d)) ^ d * K := by
    refine ge_of_tendsto hlim ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hrd_pos] with ε hlt hεpos
    exact key ε hεpos hlt.le
  have hratio : (a / (b - D * r_d)) ^ d ≤ (a / b) ^ d * Real.exp (1 / 10) := by
    set t : ℝ := 1 / (20 * (1 + (d : ℝ))) with htdef
    have ht_nonneg : 0 ≤ t := by rw [htdef]; positivity
    have ht_half : t ≤ 1 / 2 := by
      rw [htdef]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 20 * (1 + (d : ℝ)))]
      have hdn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
    have hDrd_le : D * r_d ≤ b * t := by
      rw [hrd_D_d, htdef]
      have h1 : (1 / 32 : ℝ) / (1 + (d : ℝ)) ≤ (5 / 8) / (20 * (1 + (d : ℝ))) := by
        have h20 : (0 : ℝ) < 20 * (1 + (d : ℝ)) := by positivity
        have h1d : (0 : ℝ) < 1 + (d : ℝ) := by positivity
        have hEq : (5 / 8 : ℝ) / (20 * (1 + (d : ℝ))) = (1 / 32) / (1 + (d : ℝ)) := by
          rw [div_eq_div_iff (ne_of_gt h20) (ne_of_gt h1d)]
          ring
        exact le_of_eq hEq.symm
      have h2 : (5 / 8 : ℝ) / (20 * (1 + (d : ℝ))) ≤ b / (20 * (1 + (d : ℝ))) :=
        div_le_div_of_nonneg_right hb_ge (by positivity)
      have h3 : b * (1 / (20 * (1 + (d : ℝ)))) = b / (20 * (1 + (d : ℝ))) := by
        rw [one_div, ← div_eq_mul_inv]
      rw [h3]
      linarith
    have hden_pos : 0 < b - D * r_d := by
      have h1 : D * r_d ≤ b / 2 := by
        calc D * r_d ≤ b * t := hDrd_le
          _ ≤ b * (1 / 2) := mul_le_mul_of_nonneg_left ht_half hb_pos.le
          _ = b / 2 := by ring
      linarith
    have hden_ge : b * (1 - t) ≤ b - D * r_d := by
      have h1 : b * (1 - t) = b - b * t := by ring
      rw [h1]
      linarith
    have h1t_pos : 0 < 1 - t := by linarith
    have hden_ge_pos : 0 < b * (1 - t) := mul_pos hb_pos h1t_pos
    have hstep1 : a / (b - D * r_d) ≤ a / (b * (1 - t)) :=
      div_le_div_of_nonneg_left ha_nonneg hden_ge_pos hden_ge
    have hstep2 : a / (b * (1 - t)) = (a / b) * (1 - t)⁻¹ := by
      field_simp
    have ht_pow_le : ((1 - t)⁻¹) ^ d ≤ Real.exp (1 / 10) := by
      have h1 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
        rw [inv_eq_one_div, div_le_iff₀ h1t_pos]
        have htprod : 0 ≤ t * (1 - 2 * t) := mul_nonneg ht_nonneg (by linarith)
        nlinarith
      have h2 : 1 + 2 * t ≤ Real.exp (2 * t) := by
        have := Real.add_one_le_exp (2 * t)
        linarith
      have h3 : ((1 - t)⁻¹) ^ d ≤ (Real.exp (2 * t)) ^ d :=
        pow_le_pow_left₀ (inv_nonneg.mpr h1t_pos.le) (h1.trans h2) d
      have h4 : (Real.exp (2 * t)) ^ d = Real.exp (2 * t * d) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [h4] at h3
      have harg : 2 * t * d ≤ 1 / 10 := by
        rw [htdef]
        have hdpos : (0 : ℝ) < 1 + (d : ℝ) := by positivity
        have heq : 2 * (1 / (20 * (1 + (d : ℝ)))) * (d : ℝ) =
            (d : ℝ) / (10 * (1 + (d : ℝ))) := by
          field_simp
          ring
        rw [heq]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 10 * (1 + (d : ℝ)))]
        have hdn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith
      exact h3.trans (Real.exp_le_exp.mpr harg)
    calc (a / (b - D * r_d)) ^ d
        ≤ (a / (b * (1 - t))) ^ d :=
          pow_le_pow_left₀ (div_nonneg ha_nonneg hden_pos.le) hstep1 d
      _ = ((a / b) * (1 - t)⁻¹) ^ d := by rw [hstep2]
      _ = (a / b) ^ d * ((1 - t)⁻¹) ^ d := mul_pow _ _ d
      _ ≤ (a / b) ^ d * Real.exp (1 / 10) :=
          mul_le_mul_of_nonneg_left ht_pow_le (pow_nonneg (div_nonneg ha_nonneg hb_pos.le) d)
  calc ‖smallTaylorCoeff (layerValue X C word Y κ d) y β‖
      ≤ Cd * (a / (b - D * r_d)) ^ d * K := hmain
    _ ≤ Cd * ((a / b) ^ d * Real.exp (1 / 10)) * K := by
        gcongr
    _ = ((κ + 1 : ℝ) * (2 * layerLeadCoeff A + 2) ^ κ * Real.exp (1 / 10) *
          r₀⁻¹ ^ (∑ t, β t)) * (1 + d : ℝ) ^ (∑ t, β t) * G ^ (d + 1) *
          (d.factorial : ℝ) * (a / b) ^ d := by
        rw [hKdef]
        have hr_inv : (r_d)⁻¹ = (1 + (d : ℝ)) * r₀⁻¹ := by
          rw [hrddef, inv_div]
          ring
        rw [hr_inv, mul_pow]
        rw [hCd]
        ring

end Hilbert16.OneRateLayers
