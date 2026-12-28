import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrAnalytic
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrBound
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrJetConv
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrJetDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
/-! # Analyticity and bounds of the infinite-anchor jets of the slow increment -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators


private lemma incrJet_isOpen_innerRoom (threshold angle : ℝ) (upper : Bool) :
    IsOpen (additiveInnerRoom threshold angle upper) := by
  have h1 : IsOpen {q : ℂ | threshold < q.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {q : ℂ | -(angle * q.re) < (if upper then q.im else -q.im)} := by
    cases upper
    · exact isOpen_lt (continuous_const.mul Complex.continuous_re).neg Complex.continuous_im.neg
    · exact isOpen_lt (continuous_const.mul Complex.continuous_re).neg Complex.continuous_im
  exact h1.inter h2

private lemma incrJet_isOpen_boundedBox (S : AdditiveASpec) (r ρ : ℝ) :
    IsOpen (additiveABoundedBox S r ρ) := by
  have h1 : IsOpen {y : AdditiveABoundedPoint S | ‖y.1‖ < r} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h2 : IsOpen {y : AdditiveABoundedPoint S | ‖y.2.1‖ < r} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  have h3 : IsOpen {y : AdditiveABoundedPoint S | ‖y.2.2.1‖ < r} :=
    isOpen_lt
      (continuous_norm.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      continuous_const
  have h4 : IsOpen {y : AdditiveABoundedPoint S |
      ‖y.2.2.2 - complexify S.parameterCenter‖ < ρ} :=
    isOpen_lt
      (continuous_norm.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        continuous_const))
      continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

private lemma incrJet_isOpen_boundedImag (S : AdditiveASpec) (κ : ℝ) :
    IsOpen {y : AdditiveABoundedPoint S | |y.1.im| < κ} :=
  isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const

private lemma incrJet_isOpen_chargeRoom {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (κ r ρ : ℝ) : IsOpen (additiveAChargeRoom C κ r ρ) := by
  have h : additiveAChargeRoom C κ r ρ =
      additiveAComplexBoundedCLM C ⁻¹'
        (additiveABoundedBox S r ρ ∩ {y : AdditiveABoundedPoint S | |y.1.im| < κ}) := rfl
  rw [h]
  exact ((incrJet_isOpen_boundedBox S r ρ).inter
    (incrJet_isOpen_boundedImag S κ)).preimage (additiveAComplexBoundedCLM C).continuous

/-- The set where the slow increment entry is analytic in `(q, z, w)` with the cap of its disc. -/
private lemma incrJet_isOpen_entrySet {a : ℕ} (I : Set ℂ) (hI : IsOpen I)
    (W : Set (ComplexSpace a)) (hW : IsOpen W) (d : ℕ) (r R : ℝ) :
    IsOpen {x : ℂ × ℂ × ComplexSpace a | x.1 ∈ I ∧ ‖x.1‖ < 2 * R ∧ ‖x.2.1‖ < 2 * r ∧
      x.2.2 ∈ W ∧ ‖x.2.1‖ ^ d * R < 128 * ‖x.1‖} := by
  have h1 : IsOpen {x : ℂ × ℂ × ComplexSpace a | x.1 ∈ I} := hI.preimage continuous_fst
  have h2 : IsOpen {x : ℂ × ℂ × ComplexSpace a | ‖x.1‖ < 2 * R} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h3 : IsOpen {x : ℂ × ℂ × ComplexSpace a | ‖x.2.1‖ < 2 * r} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  have h4 : IsOpen {x : ℂ × ℂ × ComplexSpace a | x.2.2 ∈ W} :=
    hW.preimage (continuous_snd.comp continuous_snd)
  have h5 : IsOpen {x : ℂ × ℂ × ComplexSpace a | ‖x.2.1‖ ^ d * R < 128 * ‖x.1‖} :=
    isOpen_lt (((continuous_norm.comp (continuous_fst.comp continuous_snd)).pow d).mul
      continuous_const) (continuous_const.mul (continuous_norm.comp continuous_fst))
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- A polynomial factor is absorbed by half of an exponential decay rate. -/
private lemma incrJet_poly_exp {P c : ℝ} (hP : 0 < P) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 ≤ X →
      (1 + X) ^ P * Real.exp (-c * X) ≤ C * Real.exp (-(c / 2) * X) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + 2 * P / c := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = c / (2 * P) := ⟨_, rfl⟩
  have hPne : P ≠ 0 := hP.ne'
  have hcne : c ≠ 0 := hc.ne'
  have hM1 : 1 ≤ M := by
    rw [hM]
    have : 0 ≤ 2 * P / c := by positivity
    linarith
  have hMpos : 0 < M := by linarith
  have hMε : M * ε = 1 + ε := by
    rw [hM, hε]; field_simp; ring
  refine ⟨M ^ P, Real.rpow_pos_of_pos hMpos P, fun X hX => ?_⟩
  have h1 : 1 + X ≤ M * Real.exp (ε * X) := by
    have h2 : ε * X + 1 ≤ Real.exp (ε * X) := by linarith [Real.add_one_le_exp (ε * X)]
    have hεX : 0 ≤ ε * X := mul_nonneg (by rw [hε]; positivity) hX
    have h3 : 1 + X ≤ M * (ε * X + 1) := by
      have e : M * (ε * X + 1) = (M * ε) * X + M := by ring
      rw [e, hMε]
      nlinarith
    calc 1 + X ≤ M * (ε * X + 1) := h3
      _ ≤ M * Real.exp (ε * X) := mul_le_mul_of_nonneg_left h2 hMpos.le
  have h4 : (1 + X) ^ P ≤ M ^ P * Real.exp (c / 2 * X) := by
    calc (1 + X) ^ P ≤ (M * Real.exp (ε * X)) ^ P :=
          Real.rpow_le_rpow (by linarith) h1 hP.le
      _ = M ^ P * Real.exp (c / 2 * X) := by
          rw [Real.mul_rpow hMpos.le (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2
          rw [hε]
          field_simp
  calc (1 + X) ^ P * Real.exp (-c * X)
        ≤ (M ^ P * Real.exp (c / 2 * X)) * Real.exp (-c * X) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = M ^ P * Real.exp (-(c / 2) * X) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

/-- A jointly analytic function of `(q, z, w)` has analytic `z`-Taylor coefficients at `0`
in the direction `(0, 1, 0)`. -/
private lemma incrJet_iteratedDeriv_eq_fderiv {a : ℕ} (G : ℂ × ℂ × ComplexSpace a → ℂ)
    {O : Set (ℂ × ℂ × ComplexSpace a)} (hO : IsOpen O) (hG : AnalyticOnNhd ℂ G O)
    (q : ℂ) (w : ComplexSpace a) (hx : ((q, 0, w) : ℂ × ℂ × ComplexSpace a) ∈ O) (α : ℕ) :
    iteratedDeriv α (fun z => G (q, z, w)) 0 =
      iteratedFDeriv ℂ α G (q, 0, w) (fun _ => ((0 : ℂ), (1 : ℂ), (0 : ComplexSpace a))) := by
  let x₀ : ℂ × ℂ × ComplexSpace a := (q, 0, w)
  let v : ℂ × ℂ × ComplexSpace a := ((0 : ℂ), (1 : ℂ), (0 : ComplexSpace a))
  let g : ℂ →L[ℂ] (ℂ × ℂ × ComplexSpace a) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
  let s : Set (ℂ × ℂ × ComplexSpace a) := (fun y => x₀ + y) ⁻¹' O
  have hs : IsOpen s := hO.preimage (continuous_const.add continuous_id)
  have hgs : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  have hx0 : (0 : ℂ × ℂ × ComplexSpace a) ∈ s := by
    show x₀ + 0 ∈ O
    rw [add_zero]
    exact hx
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = v := by simp [g]
  have hgmem0 : (0 : ℂ) ∈ g ⁻¹' s := by
    show g 0 ∈ s
    rw [hg0]
    exact hx0
  have hGc : ContDiffOn ℂ ⊤ G O := hG.contDiffOn_of_completeSpace
  have hfs : ContDiffOn ℂ ⊤ (fun y => G (x₀ + y)) s :=
    hGc.comp ((contDiff_const.add contDiff_id).contDiffOn) (fun y hy => hy)
  have hfun : (fun z => G (q, z, w)) = (fun y => G (x₀ + y)) ∘ g := by
    funext z
    simp [g, x₀, v]
  have hcomp1 : iteratedFDerivWithin ℂ α ((fun y => G (x₀ + y)) ∘ g) (g ⁻¹' s) 0 =
      (iteratedFDerivWithin ℂ α (fun y => G (x₀ + y)) s (g 0)).compContinuousLinearMap
        (fun _ => g) :=
    ContinuousLinearMap.iteratedFDerivWithin_comp_right g hfs hs.uniqueDiffOn
      hgs.uniqueDiffOn (x := 0) (by rw [hg0]; exact hx0) le_top
  have hval1 : iteratedFDerivWithin ℂ α ((fun y => G (x₀ + y)) ∘ g) (g ⁻¹' s) 0 =
      iteratedFDeriv ℂ α ((fun y => G (x₀ + y)) ∘ g) 0 :=
    iteratedFDerivWithin_of_isOpen α hgs hgmem0
  have hval2 : iteratedFDerivWithin ℂ α (fun y => G (x₀ + y)) s (g 0) =
      iteratedFDeriv ℂ α (fun y => G (x₀ + y)) (g 0) :=
    iteratedFDerivWithin_of_isOpen α hs (by rw [hg0]; exact hx0)
  have hval3 : iteratedFDeriv ℂ α (fun y => G (x₀ + y)) 0 = iteratedFDeriv ℂ α G x₀ := by
    have h := iteratedFDeriv_comp_add_left (𝕜 := ℂ) (f := G) α x₀ (0 : ℂ × ℂ × ComplexSpace a)
    rw [add_zero] at h
    exact h
  calc iteratedDeriv α (fun z => G (q, z, w)) 0
      = iteratedFDeriv ℂ α ((fun y => G (x₀ + y)) ∘ g) 0 (fun _ => 1) := by
        rw [iteratedDeriv_eq_iteratedFDeriv, hfun]
    _ = iteratedFDerivWithin ℂ α ((fun y => G (x₀ + y)) ∘ g) (g ⁻¹' s) 0 (fun _ => 1) := by
        rw [hval1]
    _ = (iteratedFDerivWithin ℂ α (fun y => G (x₀ + y)) s (g 0)).compContinuousLinearMap
        (fun _ => g) (fun _ => 1) := by
        rw [hcomp1]
    _ = iteratedFDeriv ℂ α (fun y => G (x₀ + y)) 0 (fun _ => g 1) := by
        rw [hval2, hg0]
        rfl
    _ = iteratedFDeriv ℂ α G x₀ (fun _ => v) := by
        rw [hg1, hval3]

/-- The `z`-Taylor coefficient at `0` of a jointly analytic function is analytic in `(q, w)`. -/
private lemma incrJet_taylor_analyticAt {a : ℕ} (G : ℂ × ℂ × ComplexSpace a → ℂ)
    {O : Set (ℂ × ℂ × ComplexSpace a)} (hO : IsOpen O) (hG : AnalyticOnNhd ℂ G O) (α : ℕ)
    {q : ℂ} {w : ComplexSpace a} (hx : ((q, 0, w) : ℂ × ℂ × ComplexSpace a) ∈ O) :
    AnalyticAt ℂ (fun p : ℂ × ComplexSpace a => iteratedDeriv α (fun z => G (p.1, z, p.2)) 0)
      (q, w) := by
  let Ψ : ℂ × ComplexSpace a → ℂ × ℂ × ComplexSpace a := fun p => (p.1, 0, p.2)
  have hΨa : ∀ p : ℂ × ComplexSpace a, AnalyticAt ℂ Ψ p := fun p =>
    analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
  have hΨc : Continuous Ψ := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hΦ : AnalyticAt ℂ (iteratedFDeriv ℂ α G) ((q, 0, w) : ℂ × ℂ × ComplexSpace a) :=
    hG.iteratedFDeriv α _ hx
  have hΦΨ : AnalyticAt ℂ (fun p : ℂ × ComplexSpace a => iteratedFDeriv ℂ α G (Ψ p)) (q, w) :=
    hΦ.comp (f := Ψ) (x := (q, w)) (hΨa (q, w))
  have hA : AnalyticAt ℂ (fun p : ℂ × ComplexSpace a =>
      iteratedFDeriv ℂ α G (Ψ p) (fun _ => ((0 : ℂ), (1 : ℂ), (0 : ComplexSpace a)))) (q, w) :=
    ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin α => ℂ × ℂ × ComplexSpace a) ℂ
      (fun _ => ((0 : ℂ), (1 : ℂ), (0 : ComplexSpace a)))).analyticAt _).comp hΦΨ
  have hmem : Ψ ⁻¹' O ∈ nhds (q, w) := (hO.preimage hΨc).mem_nhds hx
  refine hA.congr ?_
  filter_upwards [hmem] with p hp
  exact (incrJet_iteratedDeriv_eq_fderiv G hO hG p.1 p.2 hp α).symm

/-- Locally uniform limits of functions analytic on an open subset of `ℂ × ℂⁿ` are analytic,
by transport to `ℂⁿ⁺¹` through `Fin.cons`. -/
private lemma incrJet_analyticOnNhd_of_tendsto {a : ℕ} {U : Set (ℂ × ComplexSpace a)}
    (hU : IsOpen U) {f : ℕ → ℂ × ComplexSpace a → ℂ} {g : ℂ × ComplexSpace a → ℂ}
    (hf : ∀ k, AnalyticOnNhd ℂ (f k) U) (hfg : TendstoUniformlyOn f g atTop U) :
    AnalyticOnNhd ℂ g U := by
  let φL : (Fin (a + 1) → ℂ) →L[ℂ] (ℂ × ComplexSpace a) :=
    (ContinuousLinearMap.proj (R := ℂ) (0 : Fin (a + 1))).prod
      (ContinuousLinearMap.pi fun j : Fin a => ContinuousLinearMap.proj (R := ℂ) j.succ)
  let φ : (Fin (a + 1) → ℂ) → ℂ × ComplexSpace a := fun x => (x 0, Fin.tail x)
  let χ : ℂ × ComplexSpace a → (Fin (a + 1) → ℂ) :=
    fun p => Fin.cons (α := fun _ : Fin (a + 1) => ℂ) p.1 p.2
  have hφa : ∀ x : Fin (a + 1) → ℂ, AnalyticAt ℂ φ x := fun x => φL.analyticAt x
  have hφc : Continuous φ := φL.continuous
  have hχa : ∀ p : ℂ × ComplexSpace a, AnalyticAt ℂ χ p := by
    intro p
    apply analyticAt_pi_iff.mpr
    intro i
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact analyticAt_fst
    | succ j =>
      simp only [Fin.cons_succ]
      exact ((ContinuousLinearMap.proj (R := ℂ) j : ComplexSpace a →L[ℂ] ℂ).analyticAt p.2).comp
        analyticAt_snd
  have hφχ : ∀ p : ℂ × ComplexSpace a, φ (χ p) = p := fun p => by
    simp [φ, χ]
  have hU' : IsOpen (φ ⁻¹' U) := hU.preimage hφc
  have hF : ∀ k, AnalyticOnNhd ℂ (f k ∘ φ) (φ ⁻¹' U) :=
    fun k x hx => (hf k (φ x) hx).comp (hφa x)
  have hfg' : TendstoUniformlyOn (fun k => f k ∘ φ) (g ∘ φ) atTop (φ ⁻¹' U) :=
    hfg.comp φ
  have hgφ : AnalyticOnNhd ℂ (g ∘ φ) (φ ⁻¹' U) :=
    Hilbert16.OneRateLayers.analyticOnNhd_of_tendstoUniformlyOn hU' hF hfg'
  intro p hp
  have key : AnalyticAt ℂ ((g ∘ φ) ∘ χ) p :=
    (hgφ (χ p) (by show φ (χ p) ∈ U; rw [hφχ]; exact hp)).comp (hχa p)
  have heq : (g ∘ φ) ∘ χ = g := funext fun p => by simp [hφχ]
  rw [heq] at key
  exact key

/-- The infinite-anchor jets of the slow increment are analytic and bounded on the inner room and the bounded room.
Proof sketch: on a neighbourhood of `(q₁, w₁)` the functions `(q, w) ↦ incrTaylor P upper ε (2^k) α q y` are analytic for `2^k > ‖q₁‖ + 1`
(an iterated `z`-derivative at `0` of the jointly analytic entry, `incrEntry_analytic`, `AnalyticAt.iteratedFDeriv`) and converge
uniformly (`incrTaylor_tendsto`), so the limit is analytic: holomorphic in each variable by `TendstoLocallyUniformlyOn.differentiableOn`
and continuous, hence analytic (`AdditivePrimitives/PolydiscCauchy.lean` or `DifferentiableOn.analyticOnNhd` for finite-dimensional
domains via the polydisc Cauchy integral). Bound: Cauchy at `R = 2 ‖q‖` (`‖innerTaylor‖ ≤ G (2/ρ)^α`, `ρ` bounded below since
`R/‖q‖ = 2`, `incrEntry_bounded`) plus the convergence bound. Source: `06-additive.tex:978–1001`. -/
theorem incrJet_analytic_bound {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) (ε : ℝ) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    (∃ c A P' : ℝ, 0 < c ∧ 0 < A ∧ 0 < P' ∧
      ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a), 1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
        ‖z‖ ^ d * R' < 128 * ‖q‖ →
          ‖incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w) - incrEntry P upper ε R' q z (additiveAComplexBoundedCLM C w)‖ ≤ A * (1 + R) ^ P' * Real.exp (-c * R)) →
    (∃ G : ℝ, 1 ≤ G ∧ ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      ‖incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w)‖ ≤ G) →
    ∀ α : ℕ, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => incrJet P upper ε α p.1 (additiveAComplexBoundedCLM C p.2))
        (additiveInnerRoom θ₀ α₀ upper ×ˢ room) ∧
      ∃ Cα : ℝ, ∀ (q : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room →
        ‖incrJet P upper ε α q (additiveAComplexBoundedCLM C w)‖ ≤ Cα := by
  intro d r room hanchor hG α
  have hd : 0 < d := additiveASlowDenominator_pos S
  have hr32 : (32 : ℝ) ≤ r := by
    have hr_def : r = 16 * (d : ℝ) + 32 := rfl
    rw [hr_def]
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hθ3 : (3 : ℝ) ≤ θ₀ := by
    have := le_max_left (1 : ℝ) L.geometry.threshold
    linarith
  have hqn : ∀ q : ℂ, q ∈ additiveInnerRoom θ₀ α₀ upper → 3 ≤ ‖q‖ := by
    intro q hq
    have h1 : θ₀ < q.re := hq.1
    have h2 : q.re ≤ ‖q‖ := Complex.re_le_norm q
    linarith
  have hinner_open : IsOpen (additiveInnerRoom θ₀ α₀ upper) :=
    incrJet_isOpen_innerRoom θ₀ α₀ upper
  have hroom_open : IsOpen room := incrJet_isOpen_chargeRoom C κ _ _
  -- The Taylor coefficients at a finite anchor are analytic in `(q, w)`.
  have hTaylor : ∀ (R : ℝ) (q : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper →
      ‖q‖ < 2 * R → 0 < R → w ∈ room →
      AnalyticAt ℂ (fun p : ℂ × ComplexSpace a =>
        incrTaylor P upper ε R α p.1 (additiveAComplexBoundedCLM C p.2)) (q, w) := by
    intro R q w hq hqR hR hw
    have hanal := incrEntry_analytic P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper ε R
    have hO := incrJet_isOpen_entrySet (additiveInnerRoom θ₀ α₀ upper) hinner_open room
      hroom_open d r R
    have hx : ((q, 0, w) : ℂ × ℂ × ComplexSpace a) ∈
        {x : ℂ × ℂ × ComplexSpace a | x.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖x.1‖ < 2 * R ∧
          ‖x.2.1‖ < 2 * r ∧ x.2.2 ∈ room ∧ ‖x.2.1‖ ^ d * R < 128 * ‖x.1‖} := by
      refine ⟨hq, hqR, ?_, hw, ?_⟩
      · show ‖(0 : ℂ)‖ < 2 * r
        rw [norm_zero]
        linarith
      · show ‖(0 : ℂ)‖ ^ d * R < 128 * ‖q‖
        rw [norm_zero, zero_pow hd.ne', zero_mul]
        linarith [hqn q hq]
    exact (incrJet_taylor_analyticAt _ hO hanal α hx).div_const
  -- First conjunct: joint analyticity, via locally uniform convergence along the anchors `2 ^ k`.
  have hanalytic : AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a =>
      incrJet P upper ε α p.1 (additiveAComplexBoundedCLM C p.2))
      (additiveInnerRoom θ₀ α₀ upper ×ˢ room) := by
    intro p₁ hp₁
    obtain ⟨hq₁, hw₁⟩ := hp₁
    obtain ⟨Aα, cc, Pp, hAα, hcc0, hPp, hconv⟩ :=
      incrTaylor_tendsto P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper ε hanchor α
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ‖p₁.1‖ + 1 := ⟨_, rfl⟩
    have hM1 : 1 ≤ M := by
      rw [hM]
      linarith [norm_nonneg p₁.1]
    obtain ⟨k0, hk0⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
    have hRk : ∀ k : ℕ, M < (2 : ℝ) ^ (k + k0) := fun k =>
      lt_of_lt_of_le hk0 (pow_le_pow_right₀ (by norm_num) (by omega))
    have hN : IsOpen ((additiveInnerRoom θ₀ α₀ upper ∩ Metric.ball 0 M) ×ˢ room) :=
      (hinner_open.inter Metric.isOpen_ball).prod hroom_open
    have hp₁N : p₁ ∈ (additiveInnerRoom θ₀ α₀ upper ∩ Metric.ball 0 M) ×ˢ room :=
      ⟨⟨hq₁, mem_ball_zero_iff.2 (by linarith [norm_nonneg p₁.1])⟩, hw₁⟩
    have hf : ∀ k : ℕ, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a =>
        incrTaylor P upper ε ((2 : ℝ) ^ (k + k0)) α p.1
          (additiveAComplexBoundedCLM C p.2))
        ((additiveInnerRoom θ₀ α₀ upper ∩ Metric.ball 0 M) ×ˢ room) := by
      intro k p hp
      have hpM : ‖p.1‖ < M := mem_ball_zero_iff.1 hp.1.2
      have hR := hRk k
      have hRpos : (0 : ℝ) < (2 : ℝ) ^ (k + k0) := by positivity
      exact hTaylor ((2 : ℝ) ^ (k + k0)) p.1 p.2 hp.1.1
        (by linarith [norm_nonneg p.1]) hRpos hp.2
    have hunif : TendstoUniformlyOn (fun (k : ℕ) (p : ℂ × ComplexSpace a) =>
        incrTaylor P upper ε ((2 : ℝ) ^ (k + k0)) α p.1
          (additiveAComplexBoundedCLM C p.2))
        (fun p : ℂ × ComplexSpace a =>
          incrJet P upper ε α p.1 (additiveAComplexBoundedCLM C p.2))
        atTop ((additiveInnerRoom θ₀ α₀ upper ∩ Metric.ball 0 M) ×ˢ room) := by
      obtain ⟨C2, hC2, hpoly2⟩ := incrJet_poly_exp hPp hcc0
      have hRt : Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + k0)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
          (tendsto_add_atTop_nat k0)
      have hup : Tendsto (fun k : ℕ => Aα * C2 * Real.exp (-(cc / 2) * (2 : ℝ) ^ (k + k0)))
          atTop (nhds 0) := by
        have h1 : Tendsto (fun k : ℕ => -(cc / 2) * (2 : ℝ) ^ (k + k0)) atTop atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hRt
        have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (Aα * C2)
        simpa using h2
      have hlim : Tendsto (fun k : ℕ => Aα * (1 + (2 : ℝ) ^ (k + k0)) ^ Pp *
          Real.exp (-cc * (2 : ℝ) ^ (k + k0))) atTop (nhds 0) := by
        refine squeeze_zero (fun k => ?_) (fun k => ?_) hup
        · have hX : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (k + k0) := by positivity
          exact mul_nonneg (mul_nonneg hAα.le (Real.rpow_nonneg hX _)) (Real.exp_pos _).le
        · have hX : (0 : ℝ) ≤ (2 : ℝ) ^ (k + k0) := by positivity
          have h3 := hpoly2 ((2 : ℝ) ^ (k + k0)) hX
          calc Aα * (1 + (2 : ℝ) ^ (k + k0)) ^ Pp * Real.exp (-cc * (2 : ℝ) ^ (k + k0))
              = Aα * ((1 + (2 : ℝ) ^ (k + k0)) ^ Pp * Real.exp (-cc * (2 : ℝ) ^ (k + k0))) := by
                ring
            _ ≤ Aα * (C2 * Real.exp (-(cc / 2) * (2 : ℝ) ^ (k + k0))) :=
                mul_le_mul_of_nonneg_left h3 hAα.le
            _ = Aα * C2 * Real.exp (-(cc / 2) * (2 : ℝ) ^ (k + k0)) := by ring
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [(tendsto_order.1 hlim).2 ε hε] with k hk
      intro p hp
      have hpM : ‖p.1‖ < M := mem_ball_zero_iff.1 hp.1.2
      have hR := hRk k
      have hRpos : (0 : ℝ) < (2 : ℝ) ^ (k + k0) := by positivity
      rw [dist_comm, dist_eq_norm]
      exact lt_of_le_of_lt (hconv ((2 : ℝ) ^ (k + k0)) p.1 p.2 hp.1.1
        (by linarith [norm_nonneg p.1]) (by linarith) hp.2) hk
    have hgN := incrJet_analyticOnNhd_of_tendsto hN
      (f := fun k p => incrTaylor P upper ε ((2 : ℝ) ^ (k + k0)) α p.1
        (additiveAComplexBoundedCLM C p.2))
      (g := fun p => incrJet P upper ε α p.1 (additiveAComplexBoundedCLM C p.2)) hf hunif
    exact hgN p₁ hp₁N
  refine ⟨hanalytic, ?_⟩
  -- Second conjunct: a uniform bound from the Cauchy estimate at the anchor `‖q‖ + 1`
  -- and the tail estimate of the anchors.
  obtain ⟨G, -, hGb⟩ := hG
  obtain ⟨Aα, cc, Pp, hAα, hcc0, hPp, hconv⟩ :=
    incrTaylor_tendsto P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper ε hanchor α
  obtain ⟨C1, hC1, hpoly⟩ := incrJet_poly_exp hPp hcc0
  refine ⟨G * 2 ^ α + Aα * C1, fun q w hq hw => ?_⟩
  have hq3 := hqn q hq
  have hqn0 : 0 ≤ ‖q‖ := norm_nonneg q
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ‖q‖ + 1 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by linarith
  have hqR : ‖q‖ < 2 * R := by linarith
  have hcauchy : ‖incrTaylor P upper ε R α q (additiveAComplexBoundedCLM C w)‖ ≤
      G * 2 ^ α := by
    have hanal := incrEntry_analytic P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper ε R
    have hcapz : ∀ z : ℂ, ‖z‖ < 1 → ‖z‖ ^ d * R < 128 * ‖q‖ := by
      intro z hzn
      have h1 : ‖z‖ ^ d ≤ 1 := pow_le_one₀ (norm_nonneg z) hzn.le
      have h2 : ‖z‖ ^ d * R ≤ R := mul_le_of_le_one_left (by linarith) h1
      linarith
    have hdiff : DifferentiableOn ℂ
        (fun z => incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w))
        (Metric.ball 0 1) := by
      intro z hz
      have hzn : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      have hA := hanal (q, z, w) ⟨hq, hqR, by linarith, hw, hcapz z hzn⟩
      have hg : AnalyticAt ℂ (fun y : ℂ => ((q, y, w) : ℂ × ℂ × ComplexSpace a)) z :=
        analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
      exact ((hA.comp (f := fun y : ℂ => ((q, y, w) : ℂ × ℂ × ComplexSpace a)) (x := z)
        hg).differentiableAt).differentiableWithinAt
    have hdc : DiffContOnCl ℂ
        (fun z => incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w))
        (Metric.ball 0 (1 / 2)) :=
      (hdiff.mono (Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball (by norm_num)))).diffContOnCl
    have hC : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2),
        ‖incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w)‖ ≤ G := by
      intro z hz
      have hzn : ‖z‖ = 1 / 2 := mem_sphere_zero_iff_norm.1 hz
      have hzn1 : ‖z‖ < 1 := by
        rw [hzn]
        norm_num
      exact hGb R q z w ⟨hq, hqR, by linarith, hcapz z hzn1⟩ hw
    have hCau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le α
      (by norm_num : (0 : ℝ) < 1 / 2) hdc hC
    unfold incrTaylor
    rw [norm_div, Complex.norm_natCast]
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ (α.factorial : ℝ) * G / (1 / 2 : ℝ) ^ α := hCau
      _ = G * 2 ^ α * (α.factorial : ℝ) := by
        rw [one_div, inv_pow, div_inv_eq_mul]
        ring
  have htail := hconv R q w hq hqR hR1 hw
  have htail' : Aα * (1 + R) ^ Pp * Real.exp (-cc * R) ≤ Aα * C1 := by
    have h1 := hpoly R (by linarith)
    have hcR : 0 ≤ cc / 2 * R := mul_nonneg (by linarith) (by linarith)
    have h2 : Real.exp (-(cc / 2) * R) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc Aα * (1 + R) ^ Pp * Real.exp (-cc * R)
        = Aα * ((1 + R) ^ Pp * Real.exp (-cc * R)) := by ring
      _ ≤ Aα * (C1 * Real.exp (-(cc / 2) * R)) := mul_le_mul_of_nonneg_left h1 hAα.le
      _ ≤ Aα * (C1 * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC1.le) hAα.le
      _ = Aα * C1 := by ring
  have htri : ‖incrJet P upper ε α q (additiveAComplexBoundedCLM C w)‖ ≤
      ‖incrTaylor P upper ε R α q (additiveAComplexBoundedCLM C w)‖ +
        ‖incrTaylor P upper ε R α q (additiveAComplexBoundedCLM C w) -
          incrJet P upper ε α q (additiveAComplexBoundedCLM C w)‖ := by
    have := norm_sub_le (incrTaylor P upper ε R α q (additiveAComplexBoundedCLM C w))
      (incrTaylor P upper ε R α q (additiveAComplexBoundedCLM C w) -
        incrJet P upper ε α q (additiveAComplexBoundedCLM C w))
    rwa [sub_sub_cancel] at this
  linarith

end Hilbert16.AdditiveA
