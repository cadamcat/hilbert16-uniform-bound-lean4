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
# Taylor coefficients of the layer value after the inverse clock
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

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

private theorem smallTaylorCoeff_norm_le {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y0 : (Fin p → ℂ) × ComplexSpace n} {ρ M : ℝ} (hρ : 0 < ρ)
    (hpoly : ∀ y : (Fin p → ℂ) × ComplexSpace n, y.2 = y0.2 →
      (∀ t, ‖y.1 t - y0.1 t‖ ≤ ρ) → y ∈ room ∧ ‖v y‖ ≤ M)
    (β : Fin p → ℕ) :
    ‖smallTaylorCoeff v y0 β‖ ≤ M * ρ⁻¹ ^ (∑ t, β t) := by
  have hy0 : y0 ∈ room ∧ ‖v y0‖ ≤ M := by
    apply hpoly y0 rfl
    intro t
    simpa using hρ.le
  let g : ComplexSpace p → ℂ := fun X => v (X, y0.2)
  let U : Set (ComplexSpace p) := {X | (X, y0.2) ∈ room}
  have hUopen : IsOpen U := hroom.preimage (Continuous.prodMk continuous_id continuous_const)
  have hg : AnalyticOnNhd ℂ g U := by
    intro X hX
    exact (hv (X, y0.2) hX).comp₂ analyticAt_id analyticAt_const
  have hUp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y0.1 i‖ ≤ ρ) → Y ∈ U := by
    intro Y hY
    exact (hpoly (Y, y0.2) rfl hY).1
  have hMp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y0.1 i‖ ≤ ρ) → ‖g Y‖ ≤ M := by
    intro Y hY
    exact (hpoly (Y, y0.2) rfl hY).2
  have hjet := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le
    (c := y0.1) (r := fun _ : Fin p => ρ) hg (fun _ => hρ) hUp hMp β
  have hpow : (∏ i, ρ ^ β i)⁻¹ = ρ⁻¹ ^ ∑ i, β i := by
    rw [Finset.prod_pow_eq_pow_sum, inv_pow]
  rw [smallTaylorCoeff_eq_slice_jet hroom hv hy0.1 β]
  simpa [g, hpow, multiIndexList] using hjet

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

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S} {E : FlagChartExtension D}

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

/- Proof sketch. (The clock term of `Θ` in `layerTheta` is `o · y₂`, 07-regular.tex:436–445.) For `lead < j` the arguments `ζ` (index 0, exponent the clock coefficients, first index `lead`) and `Z_i ζ` (index 1, exponent `c - F_i`, first index `lead` since `F_i` vanishes up to `lead` by `F.triangular`) are early, and so is `h₀` (index 2) by `hσ`; so `y.1 0 = y.1 1 = y.1 2 = 0`. Let `r := 1 / (16 * (1 + ∑ l, |layerRatioCoeff A l| + K₀ / layerLeadCoeff A))`. On the polydisc `{y + (v, 0) : ‖v‖ ≤ r}` the second component is fixed and `Θ` changes by at most `1/16` (`hK₀`), so `‖Θ‖ ≤ 7/16 < 1/2`, `‖1 + Θ‖ ≥ 1/2`, `‖y.1 0‖, ‖y.1 1‖, ‖y.1 2‖ ≤ r ≤ 1`; the derived coefficients `layerJetCoefficient C word X.coefficient κ ℓ d` are bounded by `G^(d+1) d!` on the `3/2` box (`exists_layerJetCoefficient_gevrey_wide`). Hence `‖layerValue … κ d‖ ≤ M₁ := (κ + 1) G (A₀ · 2)^κ 2^d` there, and the value is analytic on a neighbourhood (`analyticOnNhd_layerValue_wide`). Cauchy estimates for `iteratedFDeriv ℂ` along the coordinate directions (iterate the one-variable Cauchy estimate as in `complexIndependentJet_bound_of_ball`, `Hilbert16/ExactZeroCharts/ComplexJetCauchy.lean`) give `‖smallTaylorCoeff … y β‖ ≤ M₁ (|β| + 1)^{|β|} / r^{|β|}`. -/
/-- After the leading node and the first index of the inverse leading clock, the Taylor coefficients of the layer value at points with the early arguments at zero, bounded arguments in the `3/2` box and `|Θ| ≤ 3/8` are bounded. Source: `07-regular.tex:459–509,528–557`. -/
theorem layerValue_smallTaylorCoeff_bound (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (κ d j : ℕ)
    (hl : (layerLeadNode A).val < j) (hσ : layerInverseIndex A < j) (β : Fin (m + 3) → ℕ) {K₀ : ℝ}
    (hK₀ : ∀ w ∈ Y.ordinaryDomain, ‖Y.clock.value w‖ ≤ K₀) :
    ∃ M : ℝ, ∀ y : (Fin (m + 3) → ℂ) × ComplexSpace n, y.2 ∈ Y.ordinaryDomain →
      layerBoundedPointAt Y y.2 ∈
        layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) →
      (∀ t, (layerPresentation X C word Y 0 0).Early j t → y.1 t = 0) → ‖layerTheta Y y‖ ≤ 3 / 8 →
      ‖smallTaylorCoeff (layerValue X C word Y κ d) y β‖ ≤ M := by
  obtain ⟨G, hGpos, hG⟩ := exists_layerJetCoefficient_gevrey_wide X C word κ
  have hA0 : 0 < layerLeadCoeff A := layerLeadCoeff_pos A
  have hsum : 0 ≤ ∑ l : Fin m, |layerRatioCoeff A l| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨denom, hdenom⟩ : ∃ r : ℝ,
      r = 1 + (∑ l : Fin m, |layerRatioCoeff A l|) + (max 0 K₀ + 1) := ⟨_, rfl⟩
  have hdenom_one : 1 ≤ denom := by
    rw [hdenom]
    linarith [le_max_left 0 K₀]
  have hdenom_pos : 0 < denom := by linarith
  have hdenom_ne : denom ≠ 0 := ne_of_gt hdenom_pos
  obtain ⟨ρ, hρdef⟩ : ∃ r : ℝ, r = (1 / 16) / denom := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    rw [hρdef]
    exact div_pos (by norm_num) hdenom_pos
  have hρ_denom : denom * ρ = 1 / 16 := by
    rw [hρdef]
    field_simp
  have hρ_le_one : ρ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hdenom_one hρ.le
    rw [one_mul, hρ_denom] at h
    linarith
  obtain ⟨termB, htermB⟩ : ∃ r : ℝ,
      r = G ^ (d + 1) * (d.factorial : ℝ) * (2 * layerLeadCoeff A + 1) ^ κ * (2 : ℝ) ^ d :=
    ⟨_, rfl⟩
  obtain ⟨M_poly, hM_poly⟩ : ∃ r : ℝ, r = (κ + 1 : ℝ) * termB := ⟨_, rfl⟩
  refine ⟨M_poly * ρ⁻¹ ^ (∑ t, β t), fun y hy2 hyb hearly hθ => ?_⟩
  set t0 : Fin (layerPresentation X C word Y 0 0).count := ⟨0, by change 0 < m + 3; omega⟩
  have hearly0 : y.1 t0 = 0 := by
    apply hearly t0
    have hpos : (layerPrimary A).coefficient (layerLeadNode A) ≠ 0 := ne_of_gt hA0
    have hzero : ∀ l : Fin m, l < layerLeadNode A → (layerPrimary A).coefficient l = 0 :=
      (layerPrimary A).positive_leading.choose_spec.2
    have hfirst : flagFirstIndex ((layerPrimary A).coefficient) = (layerLeadNode A).val :=
      flagFirstIndex_eq_of_leading (layerLeadNode A) hpos hzero
    have he : layerExponent A t0 = (layerPrimary A).coefficient := by
      unfold layerExponent; simp [t0]
    change flagFirstIndex (layerExponent A t0) < j
    rw [he, hfirst]
    exact hl
  set t1 : Fin (layerPresentation X C word Y 0 0).count := ⟨1, by change 1 < m + 3; omega⟩
  have hearly1 : y.1 t1 = 0 := by
    apply hearly t1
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
    have he : layerExponent A t1 = (layerPrimary A).coefficient - F.coefficient i := by
      unfold layerExponent; simp [t1, i]
    change flagFirstIndex (layerExponent A t1) < j
    rw [he, hfirst]
    exact hl
  set t2 : Fin (layerPresentation X C word Y 0 0).count := ⟨2, by change 2 < m + 3; omega⟩
  have hearly2 : y.1 t2 = 0 := by
    apply hearly t2
    have he : layerExponent A t2 = F.coefficient (layerLeadNode A) := by
      unfold layerExponent; simp [t2]
    change flagFirstIndex (layerExponent A t2) < j
    rw [he]
    exact hσ
  have hy0_eq : y.1 0 = 0 := hearly0
  have hy1_eq : y.1 1 = 0 := hearly1
  have hy2_eq : y.1 2 = 0 := hearly2
  let room := {y | AnalyticAt ℂ (layerValue X C word Y κ d) y}
  have hroom : IsOpen room := isOpen_analyticAt ℂ (layerValue X C word Y κ d)
  have hv : AnalyticOnNhd ℂ (layerValue X C word Y κ d) room := fun _ h => h
  have hpoly : ∀ y' : (Fin (m + 3) → ℂ) × ComplexSpace n, y'.2 = y.2 →
      (∀ t, ‖y'.1 t - y.1 t‖ ≤ ρ) → y' ∈ room ∧ ‖layerValue X C word Y κ d y'‖ ≤ M_poly := by
    intro y' hy2' hyd
    have hy2_ord : y'.2 ∈ Y.ordinaryDomain := hy2' ▸ hy2
    -- The clock term contributes `|o · Δy₂| ≤ K₀ ρ`: no division by the leading coefficient.
    have hθ_diff : ‖layerTheta Y y' - layerTheta Y y‖ ≤ 1 / 16 := by
      have hnorm_le : ‖layerTheta Y y' - layerTheta Y y‖ ≤
          (∑ l : Fin m, |layerRatioCoeff A l| * ρ) + K₀ * ρ := by
        rw [layerTheta_sub_eq Y y y' hy2']
        refine (norm_add_le _ _).trans ?_
        refine add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)) ?_
        · rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (hyd (layerRatioIndex l)) (abs_nonneg _)
        · have hclk : ‖Y.clock.value y.2‖ ≤ K₀ := hK₀ y.2 hy2
          rw [norm_mul]
          exact mul_le_mul hclk (hyd 2) (norm_nonneg _) ((norm_nonneg _).trans hclk)
      have hcomb : (∑ l : Fin m, |layerRatioCoeff A l| * ρ) + K₀ * ρ =
          ((∑ l : Fin m, |layerRatioCoeff A l|) + K₀) * ρ := by
        rw [← Finset.sum_mul, ← add_mul]
      rw [hcomb] at hnorm_le
      have hle_denom : (∑ l : Fin m, |layerRatioCoeff A l|) + K₀ ≤ denom := by
        rw [hdenom]
        linarith [le_max_right 0 K₀]
      have h116 : ((∑ l : Fin m, |layerRatioCoeff A l|) + K₀) * ρ ≤ 1 / 16 := by
        calc ((∑ l : Fin m, |layerRatioCoeff A l|) + K₀) * ρ
            ≤ denom * ρ := mul_le_mul_of_nonneg_right hle_denom hρ.le
          _ = 1 / 16 := hρ_denom
      exact hnorm_le.trans h116
    have hθ_bound : ‖layerTheta Y y'‖ ≤ 7 / 16 := by
      have htri : ‖layerTheta Y y'‖ - ‖layerTheta Y y‖ ≤ ‖layerTheta Y y' - layerTheta Y y‖ :=
        norm_sub_norm_le _ _
      linarith
    have hθ_lt_half : ‖layerTheta Y y'‖ < 1 / 2 := by linarith
    have hbpt_eq : layerBoundedPointAt Y y'.2 = layerBoundedPointAt Y y.2 := by
      dsimp [layerBoundedPointAt]; rw [hy2']
    have hbpt_doubled : layerBoundedPointAt Y y'.2 ∈
        layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) := by
      rw [hbpt_eq]
      exact layerBoundedBox_sub_doubled hyb
    have hy'_wide : y' ∈ layerWideRoom (B := B) Y := ⟨hy2_ord, hbpt_doubled, hθ_lt_half⟩
    have hy'_ana : y' ∈ room := analyticOnNhd_layerValue_wide X C word Y κ d y' hy'_wide
    refine ⟨hy'_ana, ?_⟩
    have hy0_le : ‖y'.1 0‖ ≤ 1 := by
      have := hyd 0; rw [hy0_eq, sub_zero] at this; exact this.trans hρ_le_one
    have hy1_le : ‖y'.1 1‖ ≤ 1 := by
      have := hyd 1; rw [hy1_eq, sub_zero] at this; exact this.trans hρ_le_one
    have hy2_le : ‖y'.1 2‖ ≤ 1 := by
      have := hyd 2; rw [hy2_eq, sub_zero] at this; exact this.trans hρ_le_one
    have h1θ_le : ‖1 + layerTheta Y y'‖ ≤ 2 := by
      have := norm_add_le (1 : ℂ) (layerTheta Y y')
      simp only [norm_one] at this
      linarith
    have h1θ_ge : (1 : ℝ) / 2 ≤ ‖1 + layerTheta Y y'‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖-layerTheta Y y'‖ ≤ ‖(1 : ℂ) - (-layerTheta Y y')‖ :=
        norm_sub_norm_le _ _
      simp only [norm_one, norm_neg, sub_neg_eq_add] at htri
      linarith
    have h1θ_pos : 0 < ‖1 + layerTheta Y y'‖ := by linarith
    have h1θ_inv_le : ‖(1 + layerTheta Y y')⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      have hinv : ‖1 + layerTheta Y y'‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
        (inv_le_inv₀ h1θ_pos (by norm_num)).mpr h1θ_ge
      have htwo : (1 / 2 : ℝ)⁻¹ = (2 : ℝ) := by norm_num
      rwa [htwo] at hinv
    have hGnn : 0 ≤ G ^ (d + 1) * (d.factorial : ℝ) :=
      mul_nonneg (pow_nonneg hGpos.le _) (Nat.cast_nonneg _)
    have hL : 0 ≤ (2 * layerLeadCoeff A + 1) ^ κ := pow_nonneg (by linarith) _
    have hterm_le : ∀ ℓ ∈ Finset.range (κ + 1),
        ‖layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y'.2) *
            y'.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y'.1 1 * (1 + layerTheta Y y')) ^ ℓ *
            (y'.1 2 * (1 + layerTheta Y y')⁻¹) ^ d‖ ≤ termB := by
      intro ℓ hℓ
      have hℓκ : ℓ ≤ κ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
      rw [hbpt_eq]
      have hc_le : ‖layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y.2)‖ ≤
          G ^ (d + 1) * (d.factorial : ℝ) :=
        hG κ (le_refl κ) ℓ d (layerBoundedPointAt Y y.2) hyb
      have ha_le : ‖y'.1 0 ^ (κ - ℓ)‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hy0_le
      have hb_le : ‖((layerLeadCoeff A : ℂ) * y'.1 1 * (1 + layerTheta Y y')) ^ ℓ‖ ≤
          (2 * layerLeadCoeff A + 1) ^ κ := by
        rw [norm_pow]
        have hbase : ‖(layerLeadCoeff A : ℂ) * y'.1 1 * (1 + layerTheta Y y')‖ ≤
            2 * layerLeadCoeff A := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA0.le]
          calc layerLeadCoeff A * ‖y'.1 1‖ * ‖1 + layerTheta Y y'‖
              ≤ layerLeadCoeff A * 1 * 2 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hy1_le hA0.le) h1θ_le
                  (norm_nonneg _) (mul_nonneg hA0.le zero_le_one)
            _ = 2 * layerLeadCoeff A := by ring
        have hbase2 : ‖(layerLeadCoeff A : ℂ) * y'.1 1 * (1 + layerTheta Y y')‖ ≤
            2 * layerLeadCoeff A + 1 :=
          hbase.trans (by linarith)
        have hpow1 : ‖(layerLeadCoeff A : ℂ) * y'.1 1 * (1 + layerTheta Y y')‖ ^ ℓ ≤
            (2 * layerLeadCoeff A + 1) ^ ℓ :=
          pow_le_pow_left₀ (norm_nonneg _) hbase2 ℓ
        have hpow2 : (2 * layerLeadCoeff A + 1) ^ ℓ ≤ (2 * layerLeadCoeff A + 1) ^ κ :=
          pow_le_pow_right₀ (by linarith [hA0]) hℓκ
        exact hpow1.trans hpow2
      have hd_le : ‖(y'.1 2 * (1 + layerTheta Y y')⁻¹) ^ d‖ ≤ (2 : ℝ) ^ d := by
        rw [norm_pow]
        have hbase : ‖y'.1 2 * (1 + layerTheta Y y')⁻¹‖ ≤ 2 := by
          rw [norm_mul]
          calc ‖y'.1 2‖ * ‖(1 + layerTheta Y y')⁻¹‖
              ≤ 1 * 2 := mul_le_mul hy2_le h1θ_inv_le (norm_nonneg _) zero_le_one
            _ = 2 := by ring
        exact pow_le_pow_left₀ (norm_nonneg _) hbase d
      rw [norm_mul, norm_mul, norm_mul, htermB]
      have h1 : ‖layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y.2)‖ *
          ‖y'.1 0 ^ (κ - ℓ)‖ ≤ G ^ (d + 1) * (d.factorial : ℝ) * 1 :=
        mul_le_mul hc_le ha_le (norm_nonneg _) hGnn
      rw [mul_one] at h1
      have h2 : ‖layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y.2)‖ *
          ‖y'.1 0 ^ (κ - ℓ)‖ *
          ‖((layerLeadCoeff A : ℂ) * y'.1 1 * (1 + layerTheta Y y')) ^ ℓ‖ ≤
          G ^ (d + 1) * (d.factorial : ℝ) * (2 * layerLeadCoeff A + 1) ^ κ :=
        mul_le_mul h1 hb_le (norm_nonneg _) hGnn
      exact mul_le_mul h2 hd_le (norm_nonneg _) (mul_nonneg hGnn hL)
    unfold layerValue
    refine (norm_sum_le _ _).trans ?_
    have hsum_le : ∑ ℓ ∈ Finset.range (κ + 1),
        ‖layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y'.2) *
          y'.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y'.1 1 * (1 + layerTheta Y y')) ^ ℓ *
          (y'.1 2 * (1 + layerTheta Y y')⁻¹) ^ d‖ ≤ ∑ ℓ ∈ Finset.range (κ + 1), termB :=
      Finset.sum_le_sum hterm_le
    have hcard : ∑ ℓ ∈ Finset.range (κ + 1), termB = (κ + 1 : ℝ) * termB := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hcard] at hsum_le
    rw [hM_poly]
    exact hsum_le
  exact smallTaylorCoeff_norm_le hroom hv hρ hpoly β

end Hilbert16.OneRateLayers
