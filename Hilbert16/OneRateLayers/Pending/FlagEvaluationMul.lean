import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.CoefficientProduct
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.SeriesCoefficient
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
/-! # The flag evaluation of a product -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

namespace FlagPresentation

section Auxiliary

open Hilbert16.Blueprint.Elimination
open scoped Topology

/-- The decompositions `x.1 + x.2 = β` of a multi-index, as a finite set of pairs. -/
private def piAntidiagonal {p : ℕ} (β : Fin p → ℕ) : Finset ((Fin p → ℕ) × (Fin p → ℕ)) :=
  (Fintype.piFinset fun t => Finset.range (β t + 1)).image fun x => (x, fun t => β t - x t)

private theorem mem_piAntidiagonal {p : ℕ} {β : Fin p → ℕ}
    {x : (Fin p → ℕ) × (Fin p → ℕ)} : x ∈ piAntidiagonal β ↔ x.1 + x.2 = β := by
  unfold piAntidiagonal
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
    rw [Fintype.mem_piFinset] at hy
    rw [← hyx]
    funext t
    have h := Finset.mem_range.mp (hy t)
    show y t + (β t - y t) = β t
    omega
  · intro h
    refine Finset.mem_image.mpr ⟨x.1, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro t
      rw [Finset.mem_range]
      have h' : x.1 t + x.2 t = β t := congrFun h t
      omega
    · refine Prod.ext rfl (funext fun t => ?_)
      have h' : x.1 t + x.2 t = β t := congrFun h t
      show β t - x.1 t = x.2 t
      omega

/-! ### Taylor coefficients of a slice of a jointly analytic function -/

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

/-- The small-argument Taylor coefficient at `(0, w)` is the multi-index Taylor coefficient of the
slice `X ↦ v (X, w)`. -/
private theorem smallTaylorCoeff_slice_eq {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {w : ComplexSpace n} (hw : ((0 : Fin p → ℂ), w) ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v (0, w) β =
      multiTaylorCoefficient (fun X : ComplexSpace p => v (X, w)) β := by
  have h := profileJet_slice_eq_iterated hroom hv w (multiIndexList β) hw
  unfold sliceDirs at h
  rw [smallTaylorCoeff, multiTaylorCoefficient, ← h]
  rfl

/-- The small-argument Taylor coefficient is holomorphic in the evaluation point. -/
private theorem smallTaylorCoeff_analyticAt {p n : ℕ}
    (g : (Fin p → ℂ) × ComplexSpace n → ℂ) {U : Set ((Fin p → ℂ) × ComplexSpace n)}
    (hg : AnalyticOnNhd ℂ g U) (β : Fin p → ℕ) {y : (Fin p → ℂ) × ComplexSpace n}
    (hy : y ∈ U) :
    AnalyticAt ℂ (fun z => smallTaylorCoeff g z β) y := by
  have hD : AnalyticAt ℂ (iteratedFDeriv ℂ (multiIndexList β).length g) y :=
    hg.iteratedFDeriv (multiIndexList β).length y hy
  let v : Fin (multiIndexList β).length → (Fin p → ℂ) × ComplexSpace n :=
    fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n))
  let L : ContinuousMultilinearMap ℂ
      (fun _ : Fin (multiIndexList β).length => (Fin p → ℂ) × ComplexSpace n) ℂ →L[ℂ] ℂ :=
    ContinuousMultilinearMap.apply ℂ _ ℂ v
  have hmul : AnalyticAt ℂ (fun z => L (iteratedFDeriv ℂ (multiIndexList β).length g z) *
      (∏ t, ((β t).factorial : ℂ))⁻¹) y :=
    ((L.analyticAt (iteratedFDeriv ℂ (multiIndexList β).length g y)).comp hD).mul
      (analyticAt_const (v := (∏ t, ((β t).factorial : ℂ))⁻¹) (x := y))
  have hfun : (fun z => smallTaylorCoeff g z β) = fun z =>
      L (iteratedFDeriv ℂ (multiIndexList β).length g z) * (∏ t, ((β t).factorial : ℂ))⁻¹ := by
    funext z
    rw [smallTaylorCoeff, div_eq_mul_inv]
    rfl
  rw [hfun]
  exact hmul

/-- Holomorphy of the small-argument Taylor coefficient of a jointly analytic function in the
ordinary variable, at zero small arguments. -/
private theorem smallTaylorCoeff_slice_analyticAt {p n : ℕ} {ρ : ℝ} {V : Set (ComplexSpace n)}
    {f : (Fin p → ℂ) × ComplexSpace n → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ ×ˢ V))
    (hρ : 0 < ρ) (β : Fin p → ℕ) {w : ComplexSpace n} (hw : w ∈ V) :
    AnalyticAt ℂ (fun w' => smallTaylorCoeff f (0, w') β) w := by
  have hmem : ((0 : Fin p → ℂ), w) ∈ Metric.ball (0 : Fin p → ℂ) ρ ×ˢ V :=
    ⟨Metric.mem_ball_self hρ, hw⟩
  have h1 := smallTaylorCoeff_analyticAt f hf β hmem
  have h2 : AnalyticAt ℂ (fun w' : ComplexSpace n => ((0 : Fin p → ℂ), w')) w :=
    AnalyticAt.prod analyticAt_const analyticAt_id
  exact h1.comp h2

/-- The complexification of a real point is real-analytic. -/
private theorem complexify_analyticAt {n : ℕ} (b : Space n) :
    AnalyticAt ℝ (complexify : Space n → ComplexSpace n) b := by
  let L : Space n →L[ℝ] ComplexSpace n :=
    ContinuousLinearMap.pi fun i : Fin n =>
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
  have hL : (complexify : Space n → ComplexSpace n) = ⇑L := by
    funext x
    funext i
    simp [L, complexify]
  rw [hL]
  exact L.analyticAt b

/-- The real-analytic dependence of a small-argument Taylor coefficient on the ordinary point. -/
private theorem smallTaylorCoeff_real_analyticAt {p n : ℕ} {ρ : ℝ} {V : Set (ComplexSpace n)}
    {f : (Fin p → ℂ) × ComplexSpace n → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ ×ˢ V))
    (hρ : 0 < ρ) (β : Fin p → ℕ) {b : Space n} (hb : complexify b ∈ V) :
    AnalyticAt ℝ (fun t : Space n => smallTaylorCoeff f (0, complexify t) β) b :=
  ((smallTaylorCoeff_slice_analyticAt hf hρ β hb).restrictScalars (𝕜 := ℝ)).comp
    (complexify_analyticAt b)

/-! ### Leibniz rule for Taylor coefficients of a product on a slice -/

/-- The Taylor coefficients of a product on a slice: the convolution of the Taylor coefficients of
the factors. -/
private theorem smallTaylorCoeff_mul_slice {p n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {V : Set (ComplexSpace n)}
    (hV : IsOpen V) {f g : (Fin p → ℂ) × ComplexSpace n → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ ×ˢ V)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 ρ ×ˢ V))
    {w : ComplexSpace n} (hw : w ∈ V) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun y => f y * g y) (0, w) β =
      ∑ x ∈ piAntidiagonal β,
        smallTaylorCoeff f (0, w) x.1 * smallTaylorCoeff g (0, w) x.2 := by
  classical
  have hroom : IsOpen (Metric.ball (0 : Fin p → ℂ) ρ ×ˢ V) := Metric.isOpen_ball.prod hV
  have hmem : ((0 : Fin p → ℂ), w) ∈ Metric.ball (0 : Fin p → ℂ) ρ ×ˢ V :=
    ⟨Metric.mem_ball_self hρ, hw⟩
  have hfg : AnalyticOnNhd ℂ (fun y => f y * g y) (Metric.ball 0 ρ ×ˢ V) :=
    fun y hy => (hf y hy).mul (hg y hy)
  have hemb : ∀ X : ComplexSpace p,
      AnalyticAt ℂ (fun X' : ComplexSpace p => ((X', w) : (Fin p → ℂ) × ComplexSpace n)) X :=
    fun X => AnalyticAt.prod analyticAt_id analyticAt_const
  have hfs : AnalyticOnNhd ℂ (fun X : ComplexSpace p => f (X, w)) (Metric.ball 0 ρ) := by
    intro X hX
    exact (hf (X, w) ⟨hX, hw⟩).comp (f := fun X' : ComplexSpace p => ((X', w) : (Fin p → ℂ) × ComplexSpace n)) (hemb X)
  have hgs : AnalyticOnNhd ℂ (fun X : ComplexSpace p => g (X, w)) (Metric.ball 0 ρ) := by
    intro X hX
    exact (hg (X, w) ⟨hX, hw⟩).comp (f := fun X' : ComplexSpace p => ((X', w) : (Fin p → ℂ) × ComplexSpace n)) (hemb X)
  have hbf : ∀ x, smallTaylorCoeff f (0, w) x =
      multiTaylorCoefficient (fun X : ComplexSpace p => f (X, w)) x :=
    fun x => smallTaylorCoeff_slice_eq hroom hf hmem x
  have hbg : ∀ x, smallTaylorCoeff g (0, w) x =
      multiTaylorCoefficient (fun X : ComplexSpace p => g (X, w)) x :=
    fun x => smallTaylorCoeff_slice_eq hroom hg hmem x
  have hLHS : smallTaylorCoeff (fun y => f y * g y) (0, w) β =
      multiTaylorCoefficient (fun X : ComplexSpace p => f (X, w) * g (X, w)) β :=
    smallTaylorCoeff_slice_eq hroom hfg hmem β
  have hprod : multiTaylorCoefficient (fun X : ComplexSpace p => f (X, w) * g (X, w)) β =
      (finiteFastPolynomial (∑ i, β i) (multiTaylorCoefficient (fun X : ComplexSpace p => f (X, w))) *
        finiteFastPolynomial (∑ i, β i)
          (multiTaylorCoefficient (fun X : ComplexSpace p => g (X, w)))).coeff
        (Finsupp.equivFunOnFinite.symm β) :=
    multiTaylorCoefficient_mul hρ hfs hgs (∑ i, β i) β le_rfl
  rw [hLHS, hprod, MvPolynomial.coeff_mul]
  simp only [hbf, hbg]
  refine Finset.sum_nbij'
    (fun x : (Fin p →₀ ℕ) × (Fin p →₀ ℕ) => ((⇑x.1 : Fin p → ℕ), (⇑x.2 : Fin p → ℕ)))
    (fun y : (Fin p → ℕ) × (Fin p → ℕ) =>
      (Finsupp.equivFunOnFinite.symm y.1, Finsupp.equivFunOnFinite.symm y.2))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_piAntidiagonal]; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h := congrArg (fun z : Fin p →₀ ℕ => (z : Fin p → ℕ)) hx
    simpa [Finsupp.coe_add] using h
  · intro y hy
    rw [mem_piAntidiagonal] at hy; rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext i
    have hi : y.1 i + y.2 i = β i := congrFun hy i
    simp [hi]
  · intro x _
    simp
  · intro y _
    simp
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hle : ∀ i, x.1 i ≤ β i := by
      intro i
      have h := congrArg (fun z : Fin p →₀ ℕ => z i) hx
      simp at h
      omega
    have hle' : ∀ i, x.2 i ≤ β i := by
      intro i
      have h := congrArg (fun z : Fin p →₀ ℕ => z i) hx
      simp at h
      omega
    have hsum1 : ∑ i, x.1 i ≤ ∑ i, β i := Finset.sum_le_sum fun i _ => hle i
    have hsum2 : ∑ i, x.2 i ≤ ∑ i, β i := Finset.sum_le_sum fun i _ => hle' i
    rw [finiteFastPolynomial_coeff, finiteFastPolynomial_coeff, if_pos hsum1, if_pos hsum2]

/-! ### Germs at the base point -/

private theorem ordinaryGermAt_congr' {n : ℕ} {b : Space n} {g₁ g₂ : Space n → ℂ}
    (h : g₁ =ᶠ[𝓝 b] g₂) : ordinaryGermAt b g₁ = ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  by_cases h₁ : AnalyticAt ℝ g₁ b
  · have h₂ : AnalyticAt ℝ g₂ b := h₁.congr h
    rw [dif_pos h₁, dif_pos h₂]
    exact (ComplexOrdinaryGerm.ofFun_eq_iff h₁ h₂).2 h
  · have h₂ : ¬AnalyticAt ℝ g₂ b := fun h₂ => h₁ (h₂.congr h.symm)
    rw [dif_neg h₁, dif_neg h₂]

private theorem ordinaryGermAt_add {n : ℕ} {b : Space n} {g₁ g₂ : Space n → ℂ}
    (h₁ : AnalyticAt ℝ g₁ b) (h₂ : AnalyticAt ℝ g₂ b) :
    ordinaryGermAt b (fun t => g₁ t + g₂ t) = ordinaryGermAt b g₁ + ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  have h₃ : AnalyticAt ℝ (fun t => g₁ t + g₂ t) b := h₁.add h₂
  rw [dif_pos h₁, dif_pos h₂, dif_pos h₃]
  rfl

private theorem ordinaryGermAt_mul {n : ℕ} {b : Space n} {g₁ g₂ : Space n → ℂ}
    (h₁ : AnalyticAt ℝ g₁ b) (h₂ : AnalyticAt ℝ g₂ b) :
    ordinaryGermAt b (fun t => g₁ t * g₂ t) = ordinaryGermAt b g₁ * ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  have h₃ : AnalyticAt ℝ (fun t => g₁ t * g₂ t) b := h₁.mul h₂
  rw [dif_pos h₁, dif_pos h₂, dif_pos h₃]
  rfl

private theorem ordinaryGermAt_zero {n : ℕ} (b : Space n) :
    ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  classical
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const]
  rfl

private theorem ordinaryGermAt_sum {n : ℕ} {b : Space n} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (G : ι → Space n → ℂ) (hG : ∀ i ∈ s, AnalyticAt ℝ (G i) b) :
    ordinaryGermAt b (fun t => ∑ i ∈ s, G i t) = ∑ i ∈ s, ordinaryGermAt b (G i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ordinaryGermAt_zero b
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, AnalyticAt ℝ (G i) b := fun i hi => hG i (Finset.mem_insert_of_mem hi)
    have hsum : AnalyticAt ℝ (fun t => ∑ i ∈ s, G i t) b := by
      apply Finset.analyticAt_fun_sum
      exact hs
    have hfun : (fun t => ∑ i ∈ insert a s, G i t) = fun t => G a t + ∑ i ∈ s, G i t := by
      funext t
      rw [Finset.sum_insert ha]
    rw [hfun, ordinaryGermAt_add (hG a (Finset.mem_insert_self a s)) hsum, ih hs,
      Finset.sum_insert ha]

/-- The germ at the base point of the small-argument Taylor coefficient of a product is the
convolution of the germs of the factors. -/
private theorem smallCoeffGerm_mul (P : FlagPresentation E) {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) (β : Fin P.count → ℕ) :
    P.smallCoeffGerm (fun y => f y * g y) β =
      ∑ x ∈ piAntidiagonal β, P.smallCoeffGerm f x.1 * P.smallCoeffGerm g x.2 := by
  obtain ⟨ρ₁, V₁, hρ₁, hV₁, hb₁, hf₁⟩ := hf
  obtain ⟨ρ₂, V₂, hρ₂, hV₂, hb₂, hg₂⟩ := hg
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  have hV : IsOpen (V₁ ∩ V₂) := hV₁.inter hV₂
  have hb : complexify b ∈ V₁ ∩ V₂ := ⟨hb₁, hb₂⟩
  have hf' : AnalyticOnNhd ℂ f (Metric.ball 0 (min ρ₁ ρ₂) ×ˢ (V₁ ∩ V₂)) :=
    hf₁.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) Set.inter_subset_left)
  have hg' : AnalyticOnNhd ℂ g (Metric.ball 0 (min ρ₁ ρ₂) ×ˢ (V₁ ∩ V₂)) :=
    hg₂.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _)) Set.inter_subset_right)
  have hcongr : (fun t : Space n => smallTaylorCoeff (fun y => f y * g y) (0, complexify t) β) =ᶠ[𝓝 b]
      fun t => ∑ x ∈ piAntidiagonal β,
        smallTaylorCoeff f (0, complexify t) x.1 * smallTaylorCoeff g (0, complexify t) x.2 := by
    filter_upwards [(complexify_analyticAt b).continuousAt.preimage_mem_nhds (hV.mem_nhds hb)]
      with t ht
    exact smallTaylorCoeff_mul_slice hρ hV hf' hg' ht β
  have hAf : ∀ x : Fin P.count → ℕ, AnalyticAt ℝ
      (fun t : Space n => smallTaylorCoeff f (0, complexify t) x) b :=
    fun x => smallTaylorCoeff_real_analyticAt hf' hρ x hb
  have hAg : ∀ x : Fin P.count → ℕ, AnalyticAt ℝ
      (fun t : Space n => smallTaylorCoeff g (0, complexify t) x) b :=
    fun x => smallTaylorCoeff_real_analyticAt hg' hρ x hb
  have key : ordinaryGermAt b (fun t => ∑ x ∈ piAntidiagonal β,
        smallTaylorCoeff f (0, complexify t) x.1 * smallTaylorCoeff g (0, complexify t) x.2) =
      ∑ x ∈ piAntidiagonal β, ordinaryGermAt b (fun t =>
        smallTaylorCoeff f (0, complexify t) x.1 * smallTaylorCoeff g (0, complexify t) x.2) :=
    ordinaryGermAt_sum _ _ (fun x _ => (hAf x.1).mul (hAg x.2))
  unfold FlagPresentation.smallCoeffGerm
  rw [ordinaryGermAt_congr' hcongr, key]
  apply Finset.sum_congr rfl
  intro x _
  exact ordinaryGermAt_mul (hAf x.1) (hAg x.2)

/-! ### Exponents -/

private theorem expCoord_add {m : ℕ} (x y : Space m) :
    exponentOfCoordinates m (x + y) = exponentOfCoordinates m x + exponentOfCoordinates m y := by
  induction m with
  | zero =>
    change (PUnit.unit : PUnit) = PUnit.unit + PUnit.unit
    exact Subsingleton.elim _ _
  | succ m ih =>
    have htail : Fin.tail (x + y) = Fin.tail x + Fin.tail y := by
      funext i
      rfl
    change toLex (x 0 + y 0, exponentOfCoordinates m (Fin.tail (x + y))) =
      toLex (x 0, exponentOfCoordinates m (Fin.tail x)) +
        toLex (y 0, exponentOfCoordinates m (Fin.tail y))
    rw [← toLex_add]
    apply toLex.injective
    simp [htail, ih]

private theorem expCoord_sum {m : ℕ} {ι : Type*} (s : Finset ι) (x : ι → Space m) :
    exponentOfCoordinates m (∑ i ∈ s, x i) = ∑ i ∈ s, exponentOfCoordinates m (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exponentOfCoordinates_zero m
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, expCoord_add, ih]

private theorem expCoord_nsmul {m : ℕ} (k : ℕ) (x : Space m) :
    exponentOfCoordinates m (k • x) = k • exponentOfCoordinates m x := by
  induction k with
  | zero => simpa using exponentOfCoordinates_zero m
  | succ k ih => rw [succ_nsmul, succ_nsmul, expCoord_add, ih]

/-- A lexicographically positive exponent has its first index below the band `m`. -/
private theorem flagFirstIndex_lt_of_pos {m : ℕ} {v : Space m}
    (hpos : 0 < exponentOfCoordinates m v) : flagFirstIndex v < m := by
  classical
  unfold flagFirstIndex
  split_ifs with h
  · obtain ⟨hl, _⟩ := Nat.find_spec h
    exact hl
  · exfalso
    have hv : v = 0 := by
      funext i
      by_contra hne
      exact h ⟨i.val, i.isLt, hne⟩
    rw [hv, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos

private theorem productExponent_add (P : FlagPresentation E) (β₁ β₂ : Fin P.count → ℕ) :
    P.productExponent (β₁ + β₂) = P.productExponent β₁ + P.productExponent β₂ := by
  unfold FlagPresentation.productExponent
  rw [← expCoord_add]
  congr 1
  simp only [Pi.add_apply, Nat.cast_add, add_smul, Finset.sum_add_distrib]

private theorem productExponent_mem_closure (P : FlagPresentation E) (β : Fin P.count → ℕ) :
    P.productExponent β ∈
      AddSubmonoid.closure (Set.range fun t => exponentOfCoordinates m (P.exponent t)) := by
  unfold FlagPresentation.productExponent
  have h : ∑ t, (β t : ℝ) • P.exponent t = ∑ t, β t • P.exponent t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.cast_smul_eq_nsmul]
  rw [h, expCoord_sum]
  refine AddSubmonoid.sum_mem _ fun t _ => ?_
  rw [expCoord_nsmul]
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self t)) _

/-- For each exponent only finitely many multi-indices have that product exponent. -/
private theorem productExponent_fiber_finite (P : FlagPresentation E)
    (ν : Hilbert16.Retest.FlagExponent m) :
    {β : Fin P.count → ℕ | P.productExponent β = ν}.Finite := by
  refine (P.matches_finite m le_rfl (exponentCoordinates m ν)).subset ?_
  intro β hβ
  have hβ' : P.productExponent β = ν := hβ
  have hsum : ∑ t, (β t : ℝ) • P.exponent t = exponentCoordinates m ν := by
    have h := congrArg (exponentCoordinates m) hβ'
    unfold FlagPresentation.productExponent at h
    rw [exponentCoordinates_ofCoordinates] at h
    exact h
  show P.Matches m le_rfl (exponentCoordinates m ν) β
  refine ⟨fun t ht => absurd (flagFirstIndex_lt_of_pos (P.exponent_positive t)) ht, fun l => ?_⟩
  have hl := congrFun hsum l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hl
  simpa using hl

/-! ### Coefficients of the flag evaluation -/

private theorem arrayOfCoeff_coeff_of {R : Type*} [Ring R] (g : Hilbert16.Retest.FlagExponent m → R)
    (hg : PrefixLeftFinite (Function.support g)) :
    (arrayOfCoeff g).coeff = g := by
  unfold arrayOfCoeff
  rw [dif_pos hg]

private theorem flagEvaluation_plf (P : FlagPresentation E)
    (h : (Fin P.count → ℂ) × ComplexSpace n → ℂ) :
    PrefixLeftFinite (Function.support fun ν : Hilbert16.Retest.FlagExponent m =>
      ∑ᶠ β : Fin P.count → ℕ, if P.productExponent β = ν then
        P.smallCoeffGerm h β * ∏ t, P.factorGerm t ^ β t else 0) := by
  have hfin : PrefixLeftFinite (Set.range fun t => exponentOfCoordinates m (P.exponent t)) :=
    PrefixLeftFinite.of_finite (Set.finite_range _)
  have hpos : ∀ a ∈ Set.range (fun t => exponentOfCoordinates m (P.exponent t)), 0 < a := by
    rintro a ⟨t, rfl⟩
    exact P.exponent_positive t
  refine (hfin.addSubmonoid_closure hpos).mono ?_
  intro ν hν
  by_contra hnot
  apply hν
  apply finsum_eq_zero_of_forall_eq_zero
  intro β
  split_ifs with hβ
  · have hmem := P.productExponent_mem_closure β
    rw [hβ] at hmem
    exact absurd hmem hnot
  · rfl

private theorem flagEvaluation_eq_array (P : FlagPresentation E)
    (h : (Fin P.count → ℂ) × ComplexSpace n → ℂ) :
    (P.flagEvaluation h).coeff = fun ν : Hilbert16.Retest.FlagExponent m =>
      ∑ᶠ β : Fin P.count → ℕ, if P.productExponent β = ν then
        P.smallCoeffGerm h β * ∏ t, P.factorGerm t ^ β t else 0 := by
  unfold FlagPresentation.flagEvaluation
  exact arrayOfCoeff_coeff_of _ (P.flagEvaluation_plf h)

/-- The coefficient of the flag evaluation at an exponent is the finite sum over the
multi-indices with that product exponent. -/
private theorem flagEvaluation_coeff_eq_sum (P : FlagPresentation E)
    (h : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (ν : Hilbert16.Retest.FlagExponent m) :
    (P.flagEvaluation h).coeff ν = ∑ β ∈ (P.productExponent_fiber_finite ν).toFinset,
      P.smallCoeffGerm h β * ∏ t, P.factorGerm t ^ β t := by
  have hsupp : Function.support (fun β : Fin P.count → ℕ =>
      if P.productExponent β = ν then P.smallCoeffGerm h β * ∏ t, P.factorGerm t ^ β t else 0) ⊆
      ↑((P.productExponent_fiber_finite ν).toFinset) := by
    intro β hβ
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hne
    exact hβ (if_neg hne)
  rw [P.flagEvaluation_eq_array h]
  show (∑ᶠ β : Fin P.count → ℕ, if P.productExponent β = ν then
      P.smallCoeffGerm h β * ∏ t, P.factorGerm t ^ β t else 0) = _
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  apply Finset.sum_congr rfl
  intro β hβ
  have hβ' : P.productExponent β = ν :=
    (Set.Finite.mem_toFinset (P.productExponent_fiber_finite ν)).mp hβ
  rw [if_pos hβ']

/-! ### Regrouping a convolution over the fibres of the exponent map -/

/-- A convolution of two finite-fibred sums regroups as the sum over the pairs of multi-indices
whose exponents add up. -/
private theorem regroup_convolution {p : ℕ} {M R : Type*} [AddCommMonoid M] [Ring R]
    (e : (Fin p → ℕ) → M) (he : ∀ x y, e (x + y) = e x + e y)
    (T : M → Finset (Fin p → ℕ)) (hT : ∀ ν β, β ∈ T ν ↔ e β = ν)
    (a b : (Fin p → ℕ) → R) (A B : M → R)
    (hA : ∀ ν, A ν = ∑ β ∈ T ν, a β) (hB : ∀ ν, B ν = ∑ β ∈ T ν, b β)
    (ν : M) (H : Finset (M × M))
    (hH : ∀ q, q ∈ H ↔ q.1 + q.2 = ν ∧ A q.1 ≠ 0 ∧ B q.2 ≠ 0) :
    ∑ q ∈ H, A q.1 * B q.2 = ∑ β ∈ T ν, ∑ x ∈ piAntidiagonal β, a x.1 * b x.2 := by
  classical
  obtain ⟨Q, hQdef⟩ : ∃ Q : Finset ((Fin p → ℕ) × (Fin p → ℕ)),
      Q = (T ν).biUnion fun β => piAntidiagonal β := ⟨_, rfl⟩
  have hQ : ∀ x, x ∈ Q ↔ e x.1 + e x.2 = ν := by
    intro x
    rw [hQdef, Finset.mem_biUnion]
    constructor
    · rintro ⟨β, hβ, hx⟩
      rw [mem_piAntidiagonal] at hx
      rw [← he, hx]
      exact (hT ν β).1 hβ
    · intro hx
      refine ⟨x.1 + x.2, (hT ν _).2 (by rw [he]; exact hx),
        mem_piAntidiagonal.mpr rfl⟩
  have hsumQ : ∑ β ∈ T ν, ∑ x ∈ piAntidiagonal β, a x.1 * b x.2 =
      ∑ x ∈ Q, a x.1 * b x.2 := by
    rw [hQdef, Finset.sum_biUnion]
    intro β₁ _ β₂ _ hne
    show Disjoint (piAntidiagonal β₁) (piAntidiagonal β₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_piAntidiagonal] at hx1 hx2
    exact hne (hx1.symm.trans hx2)
  have hfib : ∑ x ∈ Q, a x.1 * b x.2 =
      ∑ r ∈ Q.image (fun x => (e x.1, e x.2)), A r.1 * B r.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Q)
      (t := Q.image (fun x : (Fin p → ℕ) × (Fin p → ℕ) => (e x.1, e x.2)))
      (g := fun x : (Fin p → ℕ) × (Fin p → ℕ) => (e x.1, e x.2))
      (fun x hx => Finset.mem_image_of_mem _ hx)]
    apply Finset.sum_congr rfl
    intro r hr
    obtain ⟨x0, hx0, hπ0⟩ := Finset.mem_image.mp hr
    have hrν : r.1 + r.2 = ν := by
      rw [← hπ0]
      exact (hQ x0).1 hx0
    have hfiber : Q.filter (fun x => (e x.1, e x.2) = r) = T r.1 ×ˢ T r.2 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_product, hQ, hT]
      constructor
      · rintro ⟨_, hx⟩
        exact ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [h1, h2, hrν], Prod.ext h1 h2⟩
    rw [hfiber, Finset.sum_product, hA, hB, Finset.sum_mul_sum]
  have hsub1 : ∑ r ∈ Q.image (fun x => (e x.1, e x.2)), A r.1 * B r.2 =
      ∑ r ∈ Q.image (fun x => (e x.1, e x.2)) ∪ H, A r.1 * B r.2 := by
    apply Finset.sum_subset Finset.subset_union_left
    intro r hrU hrN
    have hrH : r ∈ H := (Finset.mem_union.mp hrU).resolve_left hrN
    obtain ⟨hrν, hA0, hB0⟩ := (hH r).1 hrH
    have hne1 : (T r.1).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hA0
      rw [hA, hemp, Finset.sum_empty]
    have hne2 : (T r.2).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hB0
      rw [hB, hemp, Finset.sum_empty]
    obtain ⟨β1, hβ1⟩ := hne1
    obtain ⟨β2, hβ2⟩ := hne2
    exfalso
    apply hrN
    refine Finset.mem_image.mpr ⟨(β1, β2), (hQ (β1, β2)).2 ?_, ?_⟩
    · show e β1 + e β2 = ν
      rw [(hT _ _).1 hβ1, (hT _ _).1 hβ2]
      exact hrν
    · show (e β1, e β2) = r
      exact Prod.ext ((hT _ _).1 hβ1) ((hT _ _).1 hβ2)
  have hsub2 : ∑ q ∈ H, A q.1 * B q.2 =
      ∑ r ∈ Q.image (fun x => (e x.1, e x.2)) ∪ H, A r.1 * B r.2 := by
    apply Finset.sum_subset Finset.subset_union_right
    intro r hrU hrN
    have hrI : r ∈ Q.image (fun x => (e x.1, e x.2)) :=
      (Finset.mem_union.mp hrU).resolve_right hrN
    obtain ⟨x0, hx0, hπ0⟩ := Finset.mem_image.mp hrI
    have hrν : r.1 + r.2 = ν := by
      rw [← hπ0]
      exact (hQ x0).1 hx0
    by_cases h1 : A r.1 = 0
    · rw [h1, zero_mul]
    · have h2 : B r.2 = 0 := by
        by_contra h2
        exact hrN ((hH r).2 ⟨hrν, h1, h2⟩)
      rw [h2, mul_zero]
  rw [hsub2, ← hsub1, ← hfib, ← hsumQ]

/-! ### The multiplicative structure of the exponent weights -/

private theorem phi_add (P : FlagPresentation E) (β₁ β₂ : Fin P.count → ℕ) :
    ∏ t, P.factorGerm t ^ (β₁ + β₂) t =
      (∏ t, P.factorGerm t ^ β₁ t) * ∏ t, P.factorGerm t ^ β₂ t := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  rw [Pi.add_apply, pow_add]

private theorem smallCoeffGerm_phi_mul (P : FlagPresentation E)
    {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) (β : Fin P.count → ℕ) :
    P.smallCoeffGerm (fun y => f y * g y) β * ∏ t, P.factorGerm t ^ β t =
      ∑ x ∈ piAntidiagonal β,
        (P.smallCoeffGerm f x.1 * ∏ t, P.factorGerm t ^ x.1 t) *
          (P.smallCoeffGerm g x.2 * ∏ t, P.factorGerm t ^ x.2 t) := by
  rw [P.smallCoeffGerm_mul hf hg β, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hβ : β = x.1 + x.2 := (mem_piAntidiagonal.mp hx).symm
  rw [hβ, P.phi_add]
  ring

end Auxiliary

/- Proof sketch. Coefficientwise: the Taylor coefficient of a product is the convolution
`c_β(fg) = ∑_{β₁+β₂=β} c_{β₁}(f) c_{β₂}(g)` (`multiTaylorCoefficient_mul`, Pending/CoefficientProduct.lean, applied in the small
variables at `(0, w)` for `w` near `complexify b`), germs are a ring hom, `productExponent` is additive
(`exponentOfCoordinates` is additive, `Finset.sum_add_distrib`) and the factor products multiply; the coefficient of a product
of arrays is the finite sum over exponent pairs (`CoefficientArray.coeff_mul`). Regroup the double finite sums. -/
/-- The flag evaluation is multiplicative on small-analytic functions. -/
theorem flagEvaluation_mul (P : FlagPresentation E) {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) :
    P.flagEvaluation (fun y => f y * g y) = P.flagEvaluation f * P.flagEvaluation g := by
  apply Hilbert16.Retest.CoefficientArray.ext
  funext ν
  rw [flagEvaluation_coeff_eq_sum, Hilbert16.Retest.CoefficientArray.coeff_mul]
  have hreg := regroup_convolution (p := P.count) P.productExponent (fun x y => P.productExponent_add x y)
    (fun ν => (P.productExponent_fiber_finite ν).toFinset)
    (fun ν β => by simp [Set.Finite.mem_toFinset])
    (fun β => P.smallCoeffGerm f β * ∏ t, P.factorGerm t ^ β t)
    (fun β => P.smallCoeffGerm g β * ∏ t, P.factorGerm t ^ β t)
    (P.flagEvaluation f).coeff (P.flagEvaluation g).coeff
    (fun ν' => P.flagEvaluation_coeff_eq_sum f ν')
    (fun ν' => P.flagEvaluation_coeff_eq_sum g ν') ν
    (Finset.antidiagonal (P.flagEvaluation f).toHahnSeries.isPWO_support
      (P.flagEvaluation g).toHahnSeries.isPWO_support ν)
    (fun q => by
      rw [Finset.mem_antidiagonal]
      exact ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩)
  rw [hreg]
  apply Finset.sum_congr rfl
  intro β _
  exact P.smallCoeffGerm_phi_mul hf hg β

end FlagPresentation

end Hilbert16.OneRateLayers
