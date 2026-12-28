import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.LayerExponentPos
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.WeightedVanishing
import Hilbert16.Retest.PrefixSupport
/-! # Finitely many inverse-clock degrees in the terminal layer extraction -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {E : FlagChartExtension D}

/-! ### Taylor coefficients of a frozen ordinary slice -/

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

/-- The small-argument Taylor coefficient is the profile jet of the frozen ordinary slice. -/
private theorem smallTaylorCoeff_eq_slice_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := profileJet_slice_eq_iterated hroom hv y.2 (multiIndexList β) (hyeta.symm ▸ hy)
  unfold sliceDirs at h
  rw [← h]

/-- Profile jets commute with translation. -/
private theorem complexProfileJet_translate {p : ℕ} (word : List (Fin p))
    (f : ComplexSpace p → ℂ) (a : ComplexSpace p) :
    complexProfileJet word (fun z => f (a + z)) = fun x => complexProfileJet word f (a + x) := by
  induction word with
  | nil => rfl
  | cons i rest ih =>
    funext x
    rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
      Hilbert16.AdditivePrimitives.complexProfileJet_cons,
      Hilbert16.AdditivePrimitives.coordDeriv, Hilbert16.AdditivePrimitives.coordDeriv]
    apply congrArg (fun L : ComplexSpace p →L[ℂ] ℂ => L (Pi.single i (1 : ℂ)))
    have h := congrArg (fun g : ComplexSpace p → ℂ => fderiv ℂ g x) ih
    rw [h, fderiv_comp_add_left]

/-- Profile jets commute with translation, pointwise. -/
private theorem complexProfileJet_translate_apply {p : ℕ} (word : List (Fin p))
    (f : ComplexSpace p → ℂ) (a x : ComplexSpace p) :
    complexProfileJet word (fun z => f (a + z)) x = complexProfileJet word f (a + x) :=
  congrFun (complexProfileJet_translate word f a) x

/-- The small-argument Taylor coefficient is a multi-index coefficient of the translated slice. -/
private theorem smallTaylorCoeff_eq_multiTaylorCoefficient {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)}
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hroom : IsOpen room)
    (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      multiTaylorCoefficient (fun X : ComplexSpace p => v (y.1 + X, y.2)) β := by
  rw [smallTaylorCoeff_eq_slice_jet hroom hv hy β]
  show complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
      (∏ t, ((β t).factorial : ℂ)) =
    complexProfileJet (multiIndexList β) (fun X => v (y.1 + X, y.2)) 0 /
      (∏ t, ((β t).factorial : ℂ))
  have key : complexProfileJet (multiIndexList β) (fun X : ComplexSpace p =>
        v (y.1 + X, y.2)) 0 =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 := by
    simpa using complexProfileJet_translate_apply (multiIndexList β) (fun X => v (X, y.2)) y.1 0
  rw [key]

/-! ### Coefficients of a coordinate power times an analytic factor vanish below its degree -/

/-- Below the degree of a coordinate power factor, the Taylor coefficients of the product
with an analytic factor vanish. -/
private theorem multiTaylorCoefficient_pow_mul_eq_zero {p : ℕ} {t : Fin p} {d : ℕ}
    {G : ComplexSpace p → ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 ρ'))
    {β : Fin p → ℕ} (hβ : β t < d) :
    multiTaylorCoefficient (fun z => z t ^ d * G z) β = 0 := by
  classical
  set s : ℕ := ∑ i, β i with hs
  set w : Fin p → ℕ := fun i => if i = t then s + 1 else 1 with hw
  set K : ℕ := s + s * β t with hK
  have hd : 1 ≤ d := by omega
  -- the bound of the factor on the closed polydisc
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ComplexSpace p) ρ).exists_bound_of_continuousOn
    (hG.continuousOn.mono (fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hx hρρ'))
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Metric.mem_closedBall_self hρ.le))
  have hfun_an : AnalyticOnNhd ℂ (fun z : ComplexSpace p => z t ^ d * G z) (Metric.ball 0 ρ') := by
    intro z hz
    exact (((ContinuousLinearMap.proj t : ComplexSpace p →L[ℂ] ℂ).analyticAt z).pow d).mul
      (hG z hz)
  refine multiTaylorCoefficient_eq_zero_of_weighted (g := fun z : ComplexSpace p => z t ^ d * G z)
    (C := M * ρ ^ d) hfun_an w K hρ ?_ ?_
  · intro ε hε hε1 y hy
    have hyle : ∀ i, ‖y i‖ ≤ ρ := by
      intro i
      refine le_trans (hy i) ?_
      exact mul_le_of_le_one_left hρ.le (pow_le_one₀ hε.le hε1)
    have hyball : y ∈ Metric.ball 0 ρ' := by
      rw [Metric.mem_ball, dist_zero_right]
      refine lt_of_le_of_lt ?_ hρρ'
      exact (pi_norm_le_iff_of_nonneg hρ.le).mpr hyle
    refine ⟨hyball, ?_⟩
    have hGbound : ‖G y‖ ≤ M := hM y (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg hρ.le).mpr hyle)
    have hyt : ‖y t‖ ≤ ε ^ (s + 1) * ρ := by
      have := hy t
      simpa [hw] using this
    have hexp : K + 1 ≤ (s + 1) * d := by
      have hβle : β t + 1 ≤ d := hβ
      have hsum : β t ≤ s := by
        rw [hs]
        exact Finset.single_le_sum (f := fun i => β i) (fun i _ => Nat.zero_le _) (Finset.mem_univ t)
      have : (s + 1) * (β t + 1) ≤ (s + 1) * d := Nat.mul_le_mul_left _ hβle
      have : s + s * β t + 1 ≤ (s + 1) * (β t + 1) := by
        rw [Nat.mul_succ]
        nlinarith
      omega
    calc ‖(fun z : ComplexSpace p => z t ^ d * G z) y‖
        = ‖y t‖ ^ d * ‖G y‖ := by
          rw [norm_mul, norm_pow]
      _ ≤ (ε ^ (s + 1) * ρ) ^ d * M := by
          apply mul_le_mul _ hGbound (norm_nonneg _) (by positivity)
          exact pow_le_pow_left₀ (norm_nonneg _) hyt d
      _ = (M * ρ ^ d) * ε ^ ((s + 1) * d) := by
          rw [mul_pow, ← pow_mul]
          ring
      _ ≤ (M * ρ ^ d) * ε ^ (K + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_of_le_one hε.le hε1 hexp
  · -- the weighted degree of `β` is `K`
    have hwsum : ∑ i, w i * β i = K := by
      have hstep : ∀ i, w i * β i = β i + (if i = t then s * β t else 0) := by
        intro i
        have hw' : w i = if i = t then s + 1 else 1 := by simp only [hw]
        rw [hw']
        split_ifs with h
        · rw [h]; ring
        · ring
      calc ∑ i, w i * β i = ∑ i, (β i + (if i = t then s * β t else 0)) :=
            Finset.sum_congr rfl fun i _ => hstep i
        _ = (∑ i, β i) + ∑ i, (if i = t then s * β t else 0) := Finset.sum_add_distrib
        _ = s + s * β t := by
            rw [hs]
            simp
        _ = K := hK.symm
    rw [hwsum]

/-! ### The terminal layer extraction vanishes above the degree bound -/

/-- Every exponent tuple with positive first-coordinate exponent has its first index below `m`. -/
private theorem flagFirstIndex_lt_of_exponent_pos {v : Space m}
    (h : 0 < exponentOfCoordinates m v) : flagFirstIndex v < m := by
  classical
  by_contra hlt
  push_neg at hlt
  have hex : ¬ ∃ l : ℕ, ∃ hl : l < m, v ⟨l, hl⟩ ≠ 0 := by
    rintro ⟨l, hl, hne⟩
    have hfind : flagFirstIndex v ≤ l := by
      unfold flagFirstIndex
      rw [dif_pos ⟨l, hl, hne⟩]
      exact Nat.find_min' _ ⟨hl, hne⟩
    omega
  have hzero : v = 0 := by
    funext l
    by_contra hne
    exact hex ⟨l.val, l.isLt, hne⟩
  rw [hzero, exponentOfCoordinates_zero] at h
  exact lt_irrefl _ h

/-- At the last band every small argument of the layer presentation is extracted. -/
private theorem layerEarly_last (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (κ d : ℕ) (t : Fin (m + 3)) :
    (layerPresentation X C word Y κ d).Early m t := by
  show flagFirstIndex (layerExponent A t) < m
  exact flagFirstIndex_lt_of_exponent_pos (layerExponent_positive A t)

/-- At the last band the evaluation point of the layer presentation is the zero small
argument with the ordinary part of a point on the zero section. -/
private theorem layerPointAt_last (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (κ d : ℕ) (w : ComplexSpace n) :
    (layerPresentation X C word Y κ d).pointAt m (Fin.append w 0) = (0, w) := by
  refine Prod.ext ?_ ?_
  · funext t
    dsimp [FlagPresentation.pointAt]
    rw [if_pos (layerEarly_last X C word Y κ d t)]
  · dsimp [FlagPresentation.pointAt]
    funext j
    simp [complexOrdinaryPart, Fin.append_left]

/-- The layer value with the inverse-clock power of the last small argument removed. -/
private def layerValueFactor (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (κ d : ℕ) (w : ComplexSpace n) (Z : ComplexSpace (m + 3)) : ℂ :=
  ∑ ℓ ∈ Finset.range (κ + 1),
    layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y w) *
      Z 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * Z 1 * (1 + layerTheta Y (Z, w))) ^ ℓ *
        ((1 + layerTheta Y (Z, w))⁻¹) ^ d

/-- The layer value is the inverse-clock power of the last small argument times an analytic
factor. -/
private theorem layerValue_eq_pow_mul_factor (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) (κ d : ℕ) (w : ComplexSpace n) (Z : ComplexSpace (m + 3)) :
    layerValue X C word Y κ d (Z, w) = Z 2 ^ d * layerValueFactor X C word Y κ d w Z := by
  dsimp [layerValue, layerValueFactor]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  rw [mul_pow]
  ring

/-- The factor of the layer value after removing the inverse-clock power is analytic at the
origin. -/
private theorem analyticAt_layerValueFactor (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) (κ d : ℕ) (w : ComplexSpace n) :
    AnalyticAt ℂ (layerValueFactor X C word Y κ d w) 0 := by
  have hproj : ∀ i : Fin (m + 3), AnalyticAt ℂ (fun Z : ComplexSpace (m + 3) => Z i) 0 :=
    fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 3) => ℂ) i).analyticAt 0
  have hθ : AnalyticAt ℂ (fun Z : ComplexSpace (m + 3) => layerTheta Y (Z, w)) 0 := by
    have hratio : AnalyticAt ℂ (fun Z : ComplexSpace (m + 3) =>
        ∑ l : Fin m, (layerRatioCoeff A l : ℂ) * Z (layerRatioIndex l)) 0 :=
      Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (hproj _)
    have hclock : AnalyticAt ℂ (fun Z : ComplexSpace (m + 3) => Y.clock.value w * Z 2) 0 :=
      analyticAt_const.mul (hproj 2)
    have heq : (fun Z : ComplexSpace (m + 3) => layerTheta Y (Z, w)) =
        fun Z => (∑ l : Fin m, (layerRatioCoeff A l : ℂ) * Z (layerRatioIndex l)) +
          Y.clock.value w * Z 2 := rfl
    rw [heq]
    exact hratio.add hclock
  have hbase : AnalyticAt ℂ (fun Z : ComplexSpace (m + 3) => (1 : ℂ) + layerTheta Y (Z, w)) 0 :=
    analyticAt_const.add hθ
  have hne : (fun Z : ComplexSpace (m + 3) => (1 : ℂ) + layerTheta Y (Z, w)) 0 ≠ 0 := by
    simp [layerTheta]
  unfold layerValueFactor
  refine Finset.analyticAt_fun_sum _ fun ℓ _ => ?_
  have h1 : AnalyticAt ℂ (fun Z : ComplexSpace (m + 3) => Z 0 ^ (κ - ℓ)) 0 := (hproj 0).pow _
  have h2 : AnalyticAt ℂ (fun Z : ComplexSpace (m + 3) =>
      ((layerLeadCoeff A : ℂ) * Z 1 * (1 + layerTheta Y (Z, w))) ^ ℓ) 0 :=
    ((analyticAt_const.mul (hproj 1)).mul hbase).pow ℓ
  have h3 : AnalyticAt ℂ (fun Z : ComplexSpace (m + 3) =>
      ((1 + layerTheta Y (Z, w))⁻¹) ^ d) 0 := (hbase.inv hne).pow d
  exact ((analyticAt_const.mul h1).mul h2).mul h3

/-- A small Taylor coefficient of the layer value of order below the degree in the last small
argument vanishes whenever the layer value is analytic at the collapsed point. -/
private theorem layerValue_smallTaylorCoeff_zero_of_analytic (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) (κ d : ℕ) (β : Fin (m + 3) → ℕ) (hβ : β 2 < d)
    (w : ComplexSpace n)
    (han : AnalyticAt ℂ (layerValue X C word Y κ d) (0, w)) :
    smallTaylorCoeff (layerValue X C word Y κ d) (0, w) β = 0 := by
  classical
  obtain ⟨r₁, hr₁, han₁⟩ := Metric.eventually_nhds_iff.mp han.eventually_analyticAt
  have hslice := smallTaylorCoeff_eq_multiTaylorCoefficient
    (room := Metric.ball (0, w) r₁) Metric.isOpen_ball han₁ (Metric.mem_ball_self hr₁) β
  rw [hslice]
  have hfun : (fun Z : ComplexSpace (m + 3) =>
        layerValue X C word Y κ d ((0, w).1 + Z, (0, w).2)) =
      fun Z => Z 2 ^ d * layerValueFactor X C word Y κ d w Z := by
    funext Z
    rw [show (0, w).1 = (0 : Fin (m + 3) → ℂ) from rfl, zero_add]
    exact layerValue_eq_pow_mul_factor X C word Y κ d w Z
  rw [hfun]
  obtain ⟨ρ', hρ', hG⟩ := Metric.eventually_nhds_iff.mp
    (analyticAt_layerValueFactor X C word Y κ d w).eventually_analyticAt
  exact multiTaylorCoefficient_pow_mul_eq_zero
    (G := layerValueFactor X C word Y κ d w) (t := (2 : Fin (m + 3)))
    (ρ := ρ' / 2) (ρ' := ρ') (by linarith) (by linarith) hG hβ

/-- **Finitely many inverse-clock degrees at the last band**: for every exponent tuple there is a degree
above which the band-`m` extraction of its charge part vanishes at every point where the layer value is
analytic on the zero section.
Source: `07-regular.tex:478–509`. -/
theorem layerLeafExtract_degree_zero (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (ν : Space m) :
    ∃ Dd : ℕ, ∀ d, Dd < d → ∀ w : ComplexSpace n,
      AnalyticAt ℂ (layerValue X C word (layerChartData A) (layerCharge A ν) d) (0, w) →
        (layerPresentation X C word (layerChartData A) (layerCharge A ν) d).extract m le_rfl ν
          (Fin.append w 0) = 0 := by
  classical
  have hfin : {β | (layerPresentation X C word (layerChartData A) 0 0).Matches m le_rfl ν β}.Finite :=
    FlagPresentation.matches_finite _ m le_rfl ν
  refine ⟨hfin.toFinset.sup (fun β => β (2 : Fin (m + 3))), fun d hd w hw => ?_⟩
  have hfin_d : {β | (layerPresentation X C word (layerChartData A) (layerCharge A ν) d).Matches m
      le_rfl ν β}.Finite := hfin
  rw [FlagPresentation.extract_eq_sum (layerPresentation X C word (layerChartData A) (layerCharge A ν) d)
    m le_rfl ν hfin_d (Fin.append w 0)]
  apply Finset.sum_eq_zero
  intro β hβmem
  have hβle : β (2 : Fin (m + 3)) ≤ hfin.toFinset.sup (fun β => β (2 : Fin (m + 3))) :=
    Finset.le_sup (f := fun β => β (2 : Fin (m + 3))) hβmem
  have hβd : β (2 : Fin (m + 3)) < d := lt_of_le_of_lt hβle hd
  have hp := layerPointAt_last X C word (layerChartData A) (layerCharge A ν) d w
  have hz : smallTaylorCoeff (layerPresentation X C word (layerChartData A) (layerCharge A ν) d).value
      (0, w) β = 0 :=
    layerValue_smallTaylorCoeff_zero_of_analytic X C word (layerChartData A)
      (layerCharge A ν) d β hβd w hw
  rw [hp, hz, zero_mul]

end Hilbert16.OneRateLayers
