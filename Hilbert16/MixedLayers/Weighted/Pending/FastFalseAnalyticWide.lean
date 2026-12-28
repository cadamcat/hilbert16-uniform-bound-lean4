import Hilbert16.AdditivePrimitives.PolydiscCauchy
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartStateArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputCoordinate
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastJointWideRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastTsumAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

section FastFalseHelpers

open MeasureTheory
open scoped ENNReal NNReal BigOperators Topology

/-! ### Monomial bounds and geometric multi-index summability -/

private theorem norm_fastMonomial_le_of_norm_le {d : ℕ} (z : ComplexSpace d)
    (μ : Fin d → ℕ) {R : ℝ} (hR : 0 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖fastMonomial z μ‖ ≤ R ^ additiveFastDegree μ := by
  unfold fastMonomial additiveFastDegree
  have hcoord : ∀ i : Fin d, ‖z i‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mp hz
  calc
    ‖∏ i, z i ^ μ i‖ ≤ ∏ i, ‖z i ^ μ i‖ := Finset.norm_prod_le _ _
    _ = ∏ i, ‖z i‖ ^ μ i := by simp
    _ ≤ ∏ i, R ^ μ i := by
      refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (norm_nonneg _) _) ?_
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) (hcoord i) _
    _ = R ^ ∑ i, μ i := by rw [Finset.prod_pow_eq_pow_sum]

private theorem analyticOnNhd_fastMonomial_comp {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E}
    {amp : E → ComplexSpace d} (hamp : ∀ i, AnalyticOnNhd ℂ (fun q => amp q i) V)
    (μ : Fin d → ℕ) :
    AnalyticOnNhd ℂ (fun q => fastMonomial (amp q) μ) V := by
  unfold fastMonomial
  exact Finset.analyticOnNhd_fun_prod Finset.univ (fun i _ => (hamp i).pow (μ i))

private theorem analyticOnNhd_comp_fst {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {U₁ : Set E₁} {U₂ : Set E₂} {f : E₁ → E₃}
    (hf : AnalyticOnNhd ℂ f U₁) :
    AnalyticOnNhd ℂ (fun p : E₁ × E₂ => f p.1) (U₁ ×ˢ U₂) :=
  fun p hp => by
    simpa [Function.comp_def] using (hf p.1 hp.1).comp ((ContinuousLinearMap.fst ℂ E₁ E₂).analyticAt p)

private theorem analyticOnNhd_snd_local {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (V : Set (E₁ × E₂)) :
    AnalyticOnNhd ℂ (fun p : E₁ × E₂ => p.2) V :=
  fun p _ => by
    simpa using (ContinuousLinearMap.snd ℂ E₁ E₂).analyticAt p

private theorem summable_fastDegree_geometric_local (d : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun ν : Fin d → ℕ => r ^ additiveFastDegree ν) := by
  unfold additiveFastDegree
  induction d with
  | zero =>
      apply summable_of_hasFiniteSupport
      have hsub : Function.support (fun ν : Fin 0 → ℕ => r ^ (∑ i, ν i)) ⊆
          {fun _ => (0 : ℕ)} := by
        intro ν _
        exact funext fun i => Fin.elim0 i
      exact (Set.finite_singleton _).subset hsub
  | succ d ih =>
      have hgeom : Summable (fun j : ℕ => r ^ j) :=
        summable_geometric_of_lt_one hr0 hr1
      have hnorm1 : Summable (fun j : ℕ => ‖r ^ j‖) := by
        have heq : (fun j : ℕ => ‖r ^ j‖) = (fun j : ℕ => r ^ j) := by
          funext j
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)]
        rw [heq]
        exact hgeom
      have hnorm2 : Summable (fun u : Fin d → ℕ => ‖r ^ (∑ i, u i)‖) := by
        have heq : (fun u : Fin d → ℕ => ‖r ^ (∑ i, u i)‖) =
            (fun u : Fin d → ℕ => r ^ (∑ i, u i)) := by
          funext u
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)]
        rw [heq]
        exact ih
      have hProd : Summable (fun p : ℕ × (Fin d → ℕ) => r ^ p.1 * r ^ (∑ i, p.2 i)) :=
        summable_mul_of_summable_norm (f := fun j : ℕ => r ^ j)
          (g := fun u : Fin d → ℕ => r ^ (∑ i, u i)) hnorm1 hnorm2
      let e := Fin.snocEquiv (fun _ : Fin (d + 1) => ℕ)
      have heq : (fun ν : Fin (d + 1) → ℕ => r ^ (∑ i, ν i)) =
          (fun p : ℕ × (Fin d → ℕ) => r ^ p.1 * r ^ (∑ i, p.2 i)) ∘ e.symm := by
        funext ν
        simp only [Function.comp_apply]
        have h1 : e.symm ν = (ν (Fin.last d), fun i => ν (Fin.castSucc i)) := rfl
        rw [h1]
        show r ^ (∑ i, ν i) = r ^ (ν (Fin.last d)) * r ^ (∑ i, (fun i => ν (Fin.castSucc i)) i)
        rw [← pow_add, Fin.sum_univ_castSucc]
        ring
      rw [heq]
      obtain ⟨s, hs⟩ := hProd
      exact ((Equiv.hasSum_iff e.symm).mpr hs).summable

private theorem summable_nnreal_half_pow :
    Summable (fun r : ℕ => ((1 / 2 : ℝ≥0) ^ r : ℝ≥0)) := by
  rw [← NNReal.summable_coe]
  have heq : (fun r : ℕ => (((1 / 2 : ℝ≥0) ^ r : ℝ≥0) : ℝ)) = fun r => (1 / 2 : ℝ) ^ r := by
    funext r
    rw [NNReal.coe_pow]
    rfl
  rw [heq]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-! ### Convolution powers on multi-indices and `ℝ≥0∞` Cauchy products -/

private def finsuppPowNN {d : ℕ} (w : (Fin d →₀ ℕ) → ℝ≥0) : ℕ → (Fin d →₀ ℕ) → ℝ≥0
  | 0, α => if α = 0 then 1 else 0
  | r + 1, α => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, finsuppPowNN w r p.1 * w p.2

private theorem nnnorm_coeff_pow_le_finsuppPowNN {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (w : (Fin d →₀ ℕ) → ℝ≥0) (hP : ∀ α, ‖P.coeff α‖₊ ≤ w α) :
    ∀ r α, ‖(P ^ r).coeff α‖₊ ≤ finsuppPowNN w r α := by
  intro r
  induction r with
  | zero =>
      intro α
      rw [pow_zero, MvPolynomial.coeff_one]
      by_cases hα : α = 0
      · subst hα; simp [finsuppPowNN]
      · have h0 : (0 : Fin d →₀ ℕ) ≠ α := Ne.symm hα
        simp [finsuppPowNN, hα, h0]
  | succ r ih =>
      intro α
      rw [pow_succ, MvPolynomial.coeff_mul]
      refine (nnnorm_sum_le _ _).trans ?_
      simp only [finsuppPowNN, nnnorm_mul]
      exact Finset.sum_le_sum fun p _ => mul_le_mul' (ih p.1) (hP p.2)

private theorem ennreal_tsum_antidiagonal_mul {d : ℕ} (f g : (Fin d →₀ ℕ) → ℝ≥0∞) :
    (∑' α : Fin d →₀ ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, f p.1 * g p.2) =
      (∑' α, f α) * ∑' β, g β := by
  calc
    (∑' α, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, f p.1 * g p.2) =
        ∑' x : Σ α, Finset.HasAntidiagonal.antidiagonal α, f x.2.1.1 * g x.2.1.2 := by
      conv_lhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
      exact (ENNReal.tsum_sigma' (fun x : Σ α, Finset.HasAntidiagonal.antidiagonal α =>
        f x.2.1.1 * g x.2.1.2)).symm
    _ = ∑' p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ), f p.1 * g p.2 :=
      Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
        (fun p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) => f p.1 * g p.2)
    _ = (∑' α, f α) * ∑' β, g β := by
      calc
        (∑' p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ), f p.1 * g p.2) = ∑' α, ∑' β, f α * g β :=
          ENNReal.tsum_prod (f := fun α β => f α * g β)
        _ = ∑' α, f α * ∑' β, g β := by
          congr 1; funext α; exact ENNReal.tsum_mul_left
        _ = (∑' α, f α) * ∑' β, g β := ENNReal.tsum_mul_right

private theorem ennreal_tsum_finsuppPowNN {d : ℕ} (w : (Fin d →₀ ℕ) → ℝ≥0)
    (R : ℝ≥0) (r : ℕ) :
    (∑' α : Fin d →₀ ℕ, ((finsuppPowNN w r α * R ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) =
      (∑' α : Fin d →₀ ℕ, ((w α * R ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) ^ r := by
  induction r with
  | zero =>
      rw [pow_zero]
      have hterm : (fun α : Fin d →₀ ℕ =>
          ((finsuppPowNN w 0 α * R ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) =
          fun α => if α = 0 then (1 : ℝ≥0∞) else 0 := by
        funext α
        by_cases hα : α = 0 <;> simp [finsuppPowNN, hα]
      rw [hterm, tsum_ite_eq]
  | succ r ih =>
      have hterm (α : Fin d →₀ ℕ) :
          ((finsuppPowNN w (r + 1) α * R ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞) =
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
              ((finsuppPowNN w r p.1 * R ^ (∑ i, p.1 i) : ℝ≥0) : ℝ≥0∞) *
                ((w p.2 * R ^ (∑ i, p.2 i) : ℝ≥0) : ℝ≥0∞) := by
        simp only [finsuppPowNN, Finset.sum_mul, ENNReal.ofNNReal_finsetSum]
        apply Finset.sum_congr rfl
        intro p hp
        have hpadd : p.1 + p.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hsum : (∑ i, α i) = (∑ i, p.1 i) + ∑ i, p.2 i := by
          rw [← hpadd]
          simp [Finset.sum_add_distrib]
        rw [hsum, pow_add, ← ENNReal.coe_mul]
        congr 1
        ring
      simp_rw [hterm]
      rw [ennreal_tsum_antidiagonal_mul
        (fun α => ((finsuppPowNN w r α * R ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞))
        (fun β => ((w β * R ^ (∑ i, β i) : ℝ≥0) : ℝ≥0∞)), ih, pow_succ]

private theorem summable_real_of_ennreal_tsum_lt_top {ι : Type*} (u : ι → ℝ≥0)
    (h : (∑' i, (u i : ℝ≥0∞)) < ⊤) :
    Summable (fun i => (u i : ℝ)) :=
  NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp h.ne)

private theorem ennreal_tsum_le_of_real_tsum_le {d : ℕ}
    (u : (Fin d →₀ ℕ) → ℝ≥0) (g : (Fin d → ℕ) → ℝ) {B : ℝ}
    (hg_nonneg : ∀ μ, 0 ≤ g μ) (hg_sum : Summable g)
    (hu_le : ∀ α, (u α : ℝ) ≤ g (⇑α)) (hB : (∑' μ, g μ) ≤ B) :
    (∑' α : Fin d →₀ ℕ, (u α : ℝ≥0∞)) ≤ ENNReal.ofReal B := by
  let gNN : (Fin d → ℕ) → ℝ≥0 := fun μ => ⟨g μ, hg_nonneg μ⟩
  have hgNN_sum : Summable gNN := NNReal.summable_coe.mp hg_sum
  have hgNN_le : (∑' μ, gNN μ) ≤ Real.toNNReal B := by
    have hB0 : 0 ≤ B := (tsum_nonneg hg_nonneg).trans hB
    rw [← NNReal.coe_le_coe, NNReal.coe_tsum, Real.coe_toNNReal B hB0]
    exact hB
  calc
    (∑' α : Fin d →₀ ℕ, (u α : ℝ≥0∞)) ≤
        ∑' α : Fin d →₀ ℕ, (gNN (⇑α) : ℝ≥0∞) := by
      refine ENNReal.summable.tsum_le_tsum (fun α => ?_) ENNReal.summable
      exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (hu_le α))
    _ = ∑' μ : Fin d → ℕ, (gNN μ : ℝ≥0∞) :=
      Finsupp.equivFunOnFinite.tsum_eq (fun μ => (gNN μ : ℝ≥0∞))
    _ = ((∑' μ, gNN μ : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_tsum hgNN_sum).symm
    _ ≤ (Real.toNNReal B : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hgNN_le
    _ = ENNReal.ofReal B := rfl

/-! ### Charge lattice divisibility and damping-step superadditivity -/

private theorem prod_den_mul_rat_eq_int {d : ℕ} (f : Fin d → ℚ) (i : Fin d) :
    ∃ z : ℤ, ((∏ j : Fin d, (f j).den : ℕ) : ℚ) * f i = (z : ℚ) := by
  obtain ⟨q_div, hq_div⟩ :=
    Finset.dvd_prod_of_mem (fun j => (f j).den) (Finset.mem_univ i)
  refine ⟨(f i).num * (q_div : ℤ), ?_⟩
  have hden : ((f i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f i).den_ne_zero
  calc
    ((∏ j : Fin d, (f j).den : ℕ) : ℚ) * f i =
        (((f i).den * q_div : ℕ) : ℚ) * ((f i).num / (f i).den) := by
      rw [hq_div, (f i).num_div_den]
    _ = (((f i).num : ℚ) / ((f i).den : ℚ) * ((f i).den : ℚ)) * (q_div : ℚ) := by
      push_cast; ring
    _ = ((f i).num * (q_div : ℤ) : ℤ) := by
      rw [div_mul_cancel₀ _ hden]
      push_cast; ring

private def fastOmegaDen (Sp : MixedSpec) : ℕ :=
  (∏ j, (Sp.left.intercept j).den) * ∏ j, (Sp.right.intercept j).den

private theorem fastOmegaDen_pos (Sp : MixedSpec) : 0 < fastOmegaDen Sp := by
  unfold fastOmegaDen
  exact Nat.mul_pos
    (Finset.prod_pos fun j _ => (Sp.left.intercept j).den_pos)
    (Finset.prod_pos fun j _ => (Sp.right.intercept j).den_pos)

private theorem fastOmega_eq_inv_den (Sp : MixedSpec) :
    fastOmega Sp = 1 / (fastOmegaDen Sp : ℚ) := by
  unfold fastOmega fastOmegaDen
  push_cast
  rfl

private theorem leftCharge_mul_den_eq_int (Sp : MixedSpec) (μ : MixedFastIndex Sp) :
    ∃ z : ℤ, (fastOmegaDen Sp : ℚ) * mixedChartLeftCharge Sp μ = (z : ℚ) := by
  choose zL hzL using prod_den_mul_rat_eq_int Sp.left.intercept
  let pR : ℕ := ∏ j, (Sp.right.intercept j).den
  refine ⟨∑ j, zL j * (pR : ℤ) * (μ (Fin.castAdd Sp.right.count j) : ℤ), ?_⟩
  unfold mixedChartLeftCharge mixedLeftCost fastOmegaDen
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h1 := hzL j
  calc
    (((∏ i, (Sp.left.intercept i).den) * pR : ℕ) : ℚ) *
        (Sp.left.intercept j * (μ (Fin.castAdd Sp.right.count j) : ℚ)) =
      (((∏ i, (Sp.left.intercept i).den : ℕ) : ℚ) * Sp.left.intercept j) *
        (pR : ℚ) * (μ (Fin.castAdd Sp.right.count j) : ℚ) := by
      push_cast; ring
    _ = ((zL j * (pR : ℤ) * (μ (Fin.castAdd Sp.right.count j) : ℤ) : ℤ) : ℚ) := by
      rw [h1]; push_cast; ring

private theorem rightCharge_mul_den_eq_int (Sp : MixedSpec) (μ : MixedFastIndex Sp) :
    ∃ z : ℤ, (fastOmegaDen Sp : ℚ) * mixedChartRightCharge Sp μ = (z : ℚ) := by
  choose zR hzR using prod_den_mul_rat_eq_int Sp.right.intercept
  let pL : ℕ := ∏ j, (Sp.left.intercept j).den
  refine ⟨∑ j, (pL : ℤ) * zR j * (μ (Fin.natAdd Sp.left.count j) : ℤ), ?_⟩
  unfold mixedChartRightCharge mixedRightCost fastOmegaDen
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h1 := hzR j
  calc
    ((pL * ∏ i, (Sp.right.intercept i).den : ℕ) : ℚ) *
        (Sp.right.intercept j * (μ (Fin.natAdd Sp.left.count j) : ℚ)) =
      (pL : ℚ) * (((∏ i, (Sp.right.intercept i).den : ℕ) : ℚ) * Sp.right.intercept j) *
        (μ (Fin.natAdd Sp.left.count j) : ℚ) := by
      push_cast; ring
    _ = (((pL : ℤ) * zR j * (μ (Fin.natAdd Sp.left.count j) : ℤ) : ℤ) : ℚ) := by
      rw [h1]; push_cast; ring

private theorem mixedChartImbalance_eq_omega_mul_int (Sp : MixedSpec) (μ : MixedFastIndex Sp) :
    ∃ z : ℤ, mixedChartImbalance Sp μ = fastOmega Sp * (z : ℚ) := by
  obtain ⟨zL, hzL⟩ := leftCharge_mul_den_eq_int Sp μ
  obtain ⟨zR, hzR⟩ := rightCharge_mul_den_eq_int Sp μ
  refine ⟨zR - zL, ?_⟩
  have hP : (fastOmegaDen Sp : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (fastOmegaDen_pos Sp).ne'
  rw [fastOmega_eq_inv_den, one_div_mul_eq_div, eq_div_iff hP]
  calc
    mixedChartImbalance Sp μ * (fastOmegaDen Sp : ℚ) =
        (fastOmegaDen Sp : ℚ) * mixedChartRightCharge Sp μ -
          (fastOmegaDen Sp : ℚ) * mixedChartLeftCharge Sp μ := by
      unfold mixedChartImbalance; ring
    _ = ((zR - zL : ℤ) : ℚ) := by rw [hzR, hzL]; push_cast; ring

private theorem fastDampingSteps_superadd (Sp : MixedSpec) (hSp : Sp.damped = true)
    (input : Bool) (μ₁ μ₂ : MixedFastIndex Sp) :
    fastDampingSteps Sp input μ₁ + fastDampingSteps Sp input μ₂ ≤
      fastDampingSteps Sp input (μ₁ + μ₂) := by
  have hdamped := Sp.damped_rates hSp
  have hω_pos : (0 : ℚ) < fastOmega Sp := by
    rw [fastOmega_eq_inv_den]
    have : (0 : ℚ) < (fastOmegaDen Sp : ℚ) := Nat.cast_pos.mpr (fastOmegaDen_pos Sp)
    positivity
  have hcharge_nonneg : ∀ ν : MixedFastIndex Sp,
      0 ≤ (if input then mixedChartRightCharge Sp ν else mixedChartLeftCharge Sp ν) := by
    intro ν
    cases input
    · simp only [Bool.false_eq_true, ↓reduceIte, mixedChartLeftCharge, mixedLeftCost]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (hdamped.1 j).2.1.le (Nat.cast_nonneg _)
    · simp only [↓reduceIte, mixedChartRightCharge, mixedRightCost]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (hdamped.2 j).2.1.le (Nat.cast_nonneg _)
  have hcharge_add :
      (if input then mixedChartRightCharge Sp (μ₁ + μ₂) else mixedChartLeftCharge Sp (μ₁ + μ₂)) =
        (if input then mixedChartRightCharge Sp μ₁ else mixedChartLeftCharge Sp μ₁) +
          (if input then mixedChartRightCharge Sp μ₂ else mixedChartLeftCharge Sp μ₂) := by
    cases input <;>
      simp [mixedChartLeftCharge, mixedChartRightCharge, mixedLeftCost, mixedRightCost,
        Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  unfold fastDampingSteps
  rw [hcharge_add, add_div]
  have hx1 : (0 : ℚ) ≤ (if input then mixedChartRightCharge Sp μ₁ else mixedChartLeftCharge Sp μ₁) /
      fastOmega Sp := div_nonneg (hcharge_nonneg μ₁) hω_pos.le
  have hx2 : (0 : ℚ) ≤ (if input then mixedChartRightCharge Sp μ₂ else mixedChartLeftCharge Sp μ₂) /
      fastOmega Sp := div_nonneg (hcharge_nonneg μ₂) hω_pos.le
  apply Nat.le_floor
  push_cast
  exact add_le_add (Nat.floor_le hx1) (Nat.floor_le hx2)

private theorem one_le_fastDampingSteps_of_balanced_ne_zero (Sp : MixedSpec)
    (hSp : Sp.damped = true) (input : Bool) {μ : MixedFastIndex Sp}
    (hμ0 : μ ≠ 0) (hbal : mixedChartImbalance Sp μ = 0) :
    1 ≤ fastDampingSteps Sp input μ := by
  have hdamped := Sp.damped_rates hSp
  have hexists : ∃ i, μ i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hμ0 (funext hall)
  obtain ⟨i₀, hi₀⟩ := hexists
  have hpos_both : 0 < mixedChartLeftCharge Sp μ ∧ 0 < mixedChartRightCharge Sp μ := by
    have heq_charges : mixedChartRightCharge Sp μ = mixedChartLeftCharge Sp μ :=
      sub_eq_zero.mp hbal
    refine Fin.addCases (m := Sp.left.count) (n := Sp.right.count)
      (motive := fun i => μ i ≠ 0 → 0 < mixedChartLeftCharge Sp μ ∧ 0 < mixedChartRightCharge Sp μ)
      (fun j hj => ?_) (fun j hj => ?_) i₀ hi₀
    · have hterm_pos : (0 : ℚ) < Sp.left.intercept j * (μ (Fin.castAdd Sp.right.count j) : ℚ) :=
        mul_pos (hdamped.1 j).2.1 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj))
      have hL : 0 < mixedChartLeftCharge Sp μ := by
        unfold mixedChartLeftCharge mixedLeftCost
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
          (fun j' _ => mul_nonneg (hdamped.1 j').2.1.le (Nat.cast_nonneg _))
          (Finset.mem_univ j))
      exact ⟨hL, heq_charges.symm ▸ hL⟩
    · have hterm_pos : (0 : ℚ) < Sp.right.intercept j * (μ (Fin.natAdd Sp.left.count j) : ℚ) :=
        mul_pos (hdamped.2 j).2.1 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj))
      have hR : 0 < mixedChartRightCharge Sp μ := by
        unfold mixedChartRightCharge mixedRightCost
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
          (fun j' _ => mul_nonneg (hdamped.2 j').2.1.le (Nat.cast_nonneg _))
          (Finset.mem_univ j))
      exact ⟨heq_charges ▸ hR, hR⟩
  have hP_pos : (0 : ℚ) < (fastOmegaDen Sp : ℚ) := Nat.cast_pos.mpr (fastOmegaDen_pos Sp)
  unfold fastDampingSteps
  apply Nat.le_floor
  rw [Nat.cast_one, fastOmega_eq_inv_den, one_div, div_inv_eq_mul]
  cases input
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨zL, hzL⟩ := leftCharge_mul_den_eq_int Sp μ
    rw [mul_comm, hzL]
    have hz_pos : (0 : ℚ) < (zL : ℚ) := by rw [← hzL]; exact mul_pos hP_pos hpos_both.1
    have hz_int : 1 ≤ zL := by
      have : 0 < zL := by exact_mod_cast hz_pos
      omega
    exact_mod_cast hz_int
  · simp only [↓reduceIte]
    obtain ⟨zR, hzR⟩ := rightCharge_mul_den_eq_int Sp μ
    rw [mul_comm, hzR]
    have hz_pos : (0 : ℚ) < (zR : ℚ) := by rw [← hzR]; exact mul_pos hP_pos hpos_both.2
    have hz_int : 1 ≤ zR := by
      have : 0 < zR := by exact_mod_cast hz_pos
      omega
    exact_mod_cast hz_int

private theorem finsuppPowNN_le_dampingSteps (Sp : MixedSpec) (hSp : Sp.damped = true)
    (input : Bool) (w : (Fin (Sp.left.count + Sp.right.count) →₀ ℕ) → ℝ≥0)
    (hw : ∀ α, w α ≠ 0 → α ≠ 0 ∧ mixedChartImbalance Sp (⇑α) = 0) :
    ∀ r α, finsuppPowNN w r α ≠ 0 → r ≤ fastDampingSteps Sp input (⇑α) := by
  intro r
  induction r with
  | zero =>
      intro α _
      exact Nat.zero_le _
  | succ r ih =>
      intro α hne
      simp only [finsuppPowNN] at hne
      have hexists : ∃ p ∈ Finset.HasAntidiagonal.antidiagonal α,
          finsuppPowNN w r p.1 * w p.2 ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (Finset.sum_eq_zero hall)
      obtain ⟨p, hp_mem, hp_ne⟩ := hexists
      have hp_add : p.1 + p.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hp_mem
      have h1_ne : finsuppPowNN w r p.1 ≠ 0 := left_ne_zero_of_mul hp_ne
      have h2_ne : w p.2 ≠ 0 := right_ne_zero_of_mul hp_ne
      obtain ⟨hp2_zero, hp2_bal⟩ := hw p.2 h2_ne
      have hp2_fun_ne : (⇑p.2 : MixedFastIndex Sp) ≠ 0 := by
        intro h0
        apply hp2_zero
        ext i
        exact congrFun h0 i
      have h_step1 : r ≤ fastDampingSteps Sp input (⇑p.1) := ih p.1 h1_ne
      have h_step2 : 1 ≤ fastDampingSteps Sp input (⇑p.2) :=
        one_le_fastDampingSteps_of_balanced_ne_zero Sp hSp input hp2_fun_ne hp2_bal
      have h_coe_add : (⇑α : MixedFastIndex Sp) = ⇑p.1 + ⇑p.2 := by
        ext i
        simpa [Pi.add_apply] using congrArg (fun v : Fin _ →₀ ℕ => v i) hp_add.symm
      rw [h_coe_add]
      exact (Nat.add_le_add h_step1 h_step2).trans (fastDampingSteps_superadd Sp hSp input _ _)

/-! ### Exact expansion of `mixedStateComposition` and additive constant split -/

private theorem coeff_pow_eq_zero_of_sum_lt {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (hP0 : P.coeff 0 = 0) :
    ∀ (r : ℕ) (ν : Fin d →₀ ℕ), (∑ i, ν i) < r → (P ^ r).coeff ν = 0 := by
  intro r
  induction r with
  | zero =>
      intro ν hlt
      omega
  | succ r ih =>
      intro ν hlt
      rw [pow_succ, MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro q hq
      have hqadd : q.1 + q.2 = ν := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      have hsum : (∑ i, q.1 i) + (∑ i, q.2 i) = ∑ i, ν i := by
        rw [← hqadd]
        simp [Finset.sum_add_distrib]
      by_cases hq2 : q.2 = 0
      · rw [hq2, hP0, mul_zero]
      · have hexists : ∃ i₀ : Fin d, q.2 i₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hq2
          ext i
          exact hall i
        obtain ⟨i₀, hi₀⟩ := hexists
        have hpos : 1 ≤ ∑ i, q.2 i :=
          (Nat.one_le_iff_ne_zero.mpr hi₀).trans
            (Finset.single_le_sum (fun i _ => Nat.zero_le (q.2 i)) (Finset.mem_univ i₀))
        rw [ih q.1 (by omega), zero_mul]

private theorem eval₂_last_monomial_local {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (ν : Fin (d + 1) →₀ ℕ) (c : ℂ) :
    MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => if h : i.val < d then MvPolynomial.X ⟨i.val, h⟩ else P)
        (MvPolynomial.monomial ν c) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))) c *
        P ^ ν (Fin.last d) := by
  classical
  let f : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
  let g : Fin (d + 1) → MvPolynomial (Fin d) ℂ :=
    fun i => if h : i.val < d then MvPolynomial.X ⟨i.val, h⟩ else P
  have hcast (i : Fin d) : g (Fin.castSucc i) = MvPolynomial.X i := by simp [g]
  have hlast : g (Fin.last d) = P := by simp [g]
  have hmon : MvPolynomial.monomial f c =
      MvPolynomial.C c * ∏ i : Fin d, MvPolynomial.X i ^ ν (Fin.castSucc i) := by
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype f (fun i e => MvPolynomial.X i ^ e) (by intro i; simp)]
    simp [f, Finsupp.equivFunOnFinite]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
        MvPolynomial.C c * (∏ i : Fin d, MvPolynomial.X i ^ ν (Fin.castSucc i)) *
          P ^ ν (Fin.last d) := by
      rw [MvPolynomial.eval₂Hom_monomial]
      rw [Finsupp.prod_fintype ν (fun i e => g i ^ e) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp only [hcast, hlast]
      ac_rfl
    _ = MvPolynomial.monomial f c * P ^ ν (Fin.last d) := by rw [← hmon]

private theorem mixedStateComposition_eq_sum_of_zero (Sp : MixedSpec)
    (G : MixedFastIndex Sp → ℂ → ℂ) {φ : MixedFastIndex Sp → ℂ} (hφ0 : φ 0 = 0)
    (μ : MixedFastIndex Sp) :
    mixedStateComposition Sp G φ μ =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
        ∑ r ∈ Finset.range (additiveFastDegree μ + 1),
          (iteratedDeriv r (G (fun i => p.1 i)) 0 / (r.factorial : ℂ)) *
            (finiteFastPolynomial (additiveFastDegree μ) φ ^ r).coeff p.2 := by
  classical
  let d := Sp.left.count + Sp.right.count
  let N₀ := additiveFastDegree μ
  let α₀ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let P : MvPolynomial (Fin d) ℂ := finiteFastPolynomial N₀ φ
  have hP0 : P.coeff 0 = 0 := by
    change (finiteFastPolynomial N₀ φ).coeff 0 = 0
    rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero, zero_le, ↓reduceIte]
    exact hφ0
  have hα₀_sum : (∑ i : Fin d, α₀ i) = N₀ :=
    Finset.sum_congr rfl fun i _ => by simp [α₀, Finsupp.equivFunOnFinite]
  let I : Finset (Fin (d + 1) → Fin (N₀ + 1)) :=
    (Finset.univ : Finset (Fin (d + 1) → Fin (N₀ + 1))).filter
      (fun v => (∑ i, (v i).val) ≤ N₀)
  let fastOf (v : Fin (d + 1) → Fin (N₀ + 1)) : Fin d →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (v (Fin.castSucc i)).val)
  let termPR (pr : ((Fin d →₀ ℕ) × (Fin d →₀ ℕ)) × ℕ) : ℂ :=
    (iteratedDeriv pr.2 (G (fun i => pr.1.1 i)) 0 / (pr.2.factorial : ℂ)) *
      (P ^ pr.2).coeff pr.1.2
  have hLHS : mixedStateComposition Sp G φ μ =
      ∑ v ∈ I.filter (fun v => fastOf v ≤ α₀),
        termPR ((fastOf v, α₀ - fastOf v), (v (Fin.last d)).val) := by
    change (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => if h : i.val < d then MvPolynomial.X ⟨i.val, h⟩ else P)
        (∑ v ∈ I, MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
          (iteratedDeriv (v (Fin.last d)).val
            (G (fun i => (v (Fin.castAdd 1 i)).val)) 0 /
              ((v (Fin.last d)).val.factorial : ℂ)))).coeff α₀ = _
    rw [map_sum, MvPolynomial.coeff_sum]
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    rw [eval₂_last_monomial_local, MvPolynomial.coeff_monomial_mul']
    have heq_f : Finsupp.equivFunOnFinite.symm
        (fun i : Fin d => (Finsupp.equivFunOnFinite.symm (fun j => (v j).val)) (Fin.castSucc i)) =
        fastOf v := by
      ext i
      simp [fastOf, Finsupp.equivFunOnFinite]
    have heq_last : (Finsupp.equivFunOnFinite.symm (fun j => (v j).val)) (Fin.last d) =
        (v (Fin.last d)).val := by
      simp [Finsupp.equivFunOnFinite]
    have heq_G : (fun i : Fin d => (v (Fin.castAdd 1 i)).val) =
        (fun i : Fin d => (fastOf v) i) := by
      funext i
      simp [fastOf, Finsupp.equivFunOnFinite, Fin.castSucc]
    rw [heq_f, heq_last, heq_G]
  let J : Finset (((Fin d →₀ ℕ) × (Fin d →₀ ℕ)) × ℕ) :=
    (Finset.HasAntidiagonal.antidiagonal α₀ ×ˢ Finset.range (N₀ + 1)).filter
      (fun pr => (∑ i, pr.1.1 i) + pr.2 ≤ N₀)
  have hRHS : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α₀,
      ∑ r ∈ Finset.range (N₀ + 1), termPR (p, r)) = ∑ pr ∈ J, termPR pr := by
    rw [← Finset.sum_product', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro pr hpr
    by_cases hle : (∑ i, pr.1.1 i) + pr.2 ≤ N₀
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      have hanti : pr.1.1 + pr.1.2 = α₀ :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_product.mp hpr).1
      have hsum : (∑ i, pr.1.1 i) + (∑ i, pr.1.2 i) = N₀ := by
        rw [← hα₀_sum, ← hanti]
        simp [Finset.sum_add_distrib]
      have hlt : (∑ i, pr.1.2 i) < pr.2 := by omega
      simp [termPR, coeff_pow_eq_zero_of_sum_lt P hP0 pr.2 pr.1.2 hlt]
  rw [hLHS]
  change _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α₀,
    ∑ r ∈ Finset.range (N₀ + 1), termPR (p, r)
  rw [hRHS]
  refine Finset.sum_bij'
    (fun v _ => ((fastOf v, α₀ - fastOf v), (v (Fin.last d)).val))
    (fun pr hpr =>
      have hpr_le : (∑ i, pr.1.1 i) + pr.2 ≤ N₀ := (Finset.mem_filter.mp hpr).2
      Fin.snoc
        (fun i : Fin d => ⟨pr.1.1 i, Nat.lt_succ_of_le
          ((Finset.single_le_sum (fun j _ => Nat.zero_le (pr.1.1 j)) (Finset.mem_univ i)).trans
            (by omega))⟩)
        ⟨pr.2, Nat.lt_succ_of_le (by omega)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hvI, hv_le⟩ := Finset.mem_filter.mp hv
    have hv_sum : (∑ i, (v i).val) ≤ N₀ := (Finset.mem_filter.mp hvI).2
    have hv_split : (∑ i : Fin d, (fastOf v) i) + (v (Fin.last d)).val ≤ N₀ := by
      have h1 : (∑ i : Fin d, (fastOf v) i) = ∑ i : Fin d, (v (Fin.castSucc i)).val := by
        apply Finset.sum_congr rfl
        intro i _; simp [fastOf, Finsupp.equivFunOnFinite]
      rw [h1, ← Fin.sum_univ_castSucc (f := fun j => (v j).val)]
      exact hv_sum
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hv_split⟩
    · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_tsub_cancel_of_le hv_le)
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by omega))
  · intro pr hpr
    obtain ⟨hpr_prod, hpr_le⟩ := Finset.mem_filter.mp hpr
    have hanti : pr.1.1 + pr.1.2 = α₀ :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_product.mp hpr_prod).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simpa [Fin.snoc_castSucc, Fin.snoc_last] using hpr_le
    · intro i
      have hi : pr.1.1 i + pr.1.2 i = α₀ i := by
        simpa [Finsupp.add_apply] using congrArg (fun u : Fin d →₀ ℕ => u i) hanti
      simp only [fastOf, Finsupp.coe_equivFunOnFinite_symm, Fin.snoc_castSucc]
      omega
  · intro v _
    funext j
    refine Fin.lastCases ?_ ?_ j
    · apply Fin.ext; simp [Fin.snoc_last]
    · intro i; apply Fin.ext; simp [fastOf, Finsupp.equivFunOnFinite, Fin.snoc_castSucc]
  · intro pr hpr
    have hanti : pr.1.1 + pr.1.2 = α₀ :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp hpr).1).1
    have hfast_eq : fastOf (Fin.snoc
        (fun i : Fin d => ⟨pr.1.1 i, Nat.lt_succ_of_le
          ((Finset.single_le_sum (fun j _ => Nat.zero_le (pr.1.1 j)) (Finset.mem_univ i)).trans
            (by have := (Finset.mem_filter.mp hpr).2; omega))⟩)
        ⟨pr.2, Nat.lt_succ_of_le (by have := (Finset.mem_filter.mp hpr).2; omega)⟩) = pr.1.1 := by
      ext i
      simp [fastOf, Finsupp.equivFunOnFinite, Fin.snoc_castSucc]
    ext1
    · ext1
      · exact hfast_eq
      · change _ - fastOf _ = pr.1.2
        rw [hfast_eq, ← hanti, add_tsub_cancel_left]
    · simp [Fin.snoc_last]
  · intro v _; rfl

private theorem iteratedDeriv_eq_of_eqOn_open {f₁ f₂ : ℂ → ℂ} {V : Set ℂ}
    (hV : IsOpen V) (hEq : V.EqOn f₁ f₂) :
    ∀ r, ∀ z ∈ V, iteratedDeriv r f₁ z = iteratedDeriv r f₂ z := by
  intro r
  induction r with
  | zero =>
      intro z hz
      simpa using hEq hz
  | succ r ih =>
      intro z hz
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      exact Filter.EventuallyEq.deriv_eq
        (Filter.eventuallyEq_of_mem (hV.mem_nhds hz) (fun w hw => ih w hw))

private theorem iteratedDeriv_add_const_at_zero (f₀ : ℂ → ℂ) (c₀ : ℂ) (r : ℕ) :
    iteratedDeriv r (fun z => f₀ z + c₀) 0 =
      iteratedDeriv r f₀ 0 + if r = 0 then c₀ else 0 := by
  cases r with
  | zero => simp
  | succ r => simp [iteratedDeriv_succ']

private theorem mixedStateComposition_add_const_of_open (Sp : MixedSpec)
    {G₁ G₀ : MixedFastIndex Sp → ℂ → ℂ} {I_const : MixedFastIndex Sp → ℂ}
    {φ : MixedFastIndex Sp → ℂ} (hφ0 : φ 0 = 0) {V : Set ℂ} (hV : IsOpen V) (h0V : (0 : ℂ) ∈ V)
    (hG : ∀ κ, ∀ z ∈ V, G₁ κ z = G₀ κ z + I_const κ) (μ : MixedFastIndex Sp) :
    mixedStateComposition Sp G₁ φ μ = mixedStateComposition Sp G₀ φ μ + I_const μ := by
  classical
  let d := Sp.left.count + Sp.right.count
  let N₀ := additiveFastDegree μ
  let α₀ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let P : MvPolynomial (Fin d) ℂ := finiteFastPolynomial N₀ φ
  rw [mixedStateComposition_eq_sum_of_zero Sp G₁ hφ0 μ,
    mixedStateComposition_eq_sum_of_zero Sp G₀ hφ0 μ]
  have hterm (p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ)) (r : ℕ) :
      (iteratedDeriv r (G₁ (fun i => p.1 i)) 0 / (r.factorial : ℂ)) * (P ^ r).coeff p.2 =
        (iteratedDeriv r (G₀ (fun i => p.1 i)) 0 / (r.factorial : ℂ)) * (P ^ r).coeff p.2 +
          if r = 0 then I_const (fun i => p.1 i) * (1 : MvPolynomial (Fin d) ℂ).coeff p.2 else 0 := by
    have hderiv_eq : iteratedDeriv r (G₁ (fun i => p.1 i)) 0 =
        iteratedDeriv r (fun z => G₀ (fun i => p.1 i) z + I_const (fun i => p.1 i)) 0 :=
      iteratedDeriv_eq_of_eqOn_open hV (fun z hz => hG (fun i => p.1 i) z hz) r 0 h0V
    rw [hderiv_eq, iteratedDeriv_add_const_at_zero]
    cases r with
    | zero =>
        simp only [↓reduceIte, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero]
        ring
    | succ r =>
        simp
  have hsum_split :
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α₀,
        ∑ r ∈ Finset.range (N₀ + 1),
          (iteratedDeriv r (G₁ (fun i => p.1 i)) 0 / (r.factorial : ℂ)) * (P ^ r).coeff p.2) =
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α₀,
        ∑ r ∈ Finset.range (N₀ + 1),
          (iteratedDeriv r (G₀ (fun i => p.1 i)) 0 / (r.factorial : ℂ)) * (P ^ r).coeff p.2) +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α₀,
        ∑ r ∈ Finset.range (N₀ + 1),
          if r = 0 then I_const (fun i => p.1 i) * (1 : MvPolynomial (Fin d) ℂ).coeff p.2 else 0 := by
    simp_rw [hterm, Finset.sum_add_distrib]
  change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α₀,
      ∑ r ∈ Finset.range (N₀ + 1),
        (iteratedDeriv r (G₁ (fun i => p.1 i)) 0 / (r.factorial : ℂ)) * (P ^ r).coeff p.2) =
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α₀,
      ∑ r ∈ Finset.range (N₀ + 1),
        (iteratedDeriv r (G₀ (fun i => p.1 i)) 0 / (r.factorial : ℂ)) * (P ^ r).coeff p.2) +
      I_const μ
  rw [hsum_split]
  congr 1
  have hinner (p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ)) :
      (∑ r ∈ Finset.range (N₀ + 1),
        if r = 0 then I_const (fun i => p.1 i) * (1 : MvPolynomial (Fin d) ℂ).coeff p.2 else 0) =
      I_const (fun i => p.1 i) * (1 : MvPolynomial (Fin d) ℂ).coeff p.2 := by
    rw [Finset.sum_ite_eq' (Finset.range (N₀ + 1)) 0]
    simp
  simp_rw [hinner]
  rw [Finset.sum_eq_single (α₀, 0)]
  · have hfun : (fun i : Fin d => α₀ i) = μ := by
      funext i; simp [α₀, Finsupp.equivFunOnFinite]
    simp [hfun]
  · intro p hp hne
    have hp_add : p.1 + p.2 = α₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp2_ne : p.2 ≠ 0 := by
      intro hp2
      apply hne
      ext1
      · simpa [hp2] using hp_add
      · exact hp2
    have h0_ne : (0 : Fin d →₀ ℕ) ≠ p.2 := Ne.symm hp2_ne
    simp [MvPolynomial.coeff_one, h0_ne]
  · intro hnot
    exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero α₀))).elim

/-! ### Analyticity of polynomial powers, slice derivatives, and parametric integrals -/

private theorem analyticOnNhd_coeff_pow_local {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (P : E → MvPolynomial (Fin d) ℂ)
    (hP : ∀ α, AnalyticOnNhd ℂ (fun x => (P x).coeff α) U) :
    ∀ r α, AnalyticOnNhd ℂ (fun x => ((P x) ^ r).coeff α) U := by
  intro r
  induction r with
  | zero =>
      intro α
      by_cases hα : α = 0
      · subst hα
        simpa [MvPolynomial.coeff_one] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (1 : ℂ)) U)
      · have hne : (0 : Fin d →₀ ℕ) ≠ α := Ne.symm hα
        simpa [MvPolynomial.coeff_one, hne] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  | succ r ih =>
      intro α
      have hsum : AnalyticOnNhd ℂ
          (fun x => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal α,
            ((P x) ^ r).coeff q.1 * (P x).coeff q.2) U :=
        Finset.analyticOnNhd_fun_sum _ (fun q _ => (ih q.1).mul (hP q.2))
      simpa only [pow_succ, MvPolynomial.coeff_mul] using hsum

private theorem analyticOnNhd_mixedStateComposition_of_zero (Sp : MixedSpec) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (hU : IsOpen U)
    {G : E → MixedFastIndex Sp → ℂ → ℂ} {φ : E → MixedFastIndex Sp → ℂ}
    (hφ0 : ∀ x ∈ U, φ x 0 = 0) {μ : MixedFastIndex Sp}
    (hG : ∀ κ r, AnalyticOnNhd ℂ (fun x => iteratedDeriv r (G x κ) 0) U)
    (hφ : ∀ ν, AnalyticOnNhd ℂ (fun x => φ x ν) U) :
    AnalyticOnNhd ℂ (fun x => mixedStateComposition Sp (G x) (φ x) μ) U := by
  classical
  let d := Sp.left.count + Sp.right.count
  let N₀ := additiveFastDegree μ
  let α₀ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let P : E → MvPolynomial (Fin d) ℂ := fun x => finiteFastPolynomial N₀ (φ x)
  have hP_coeff : ∀ α : Fin d →₀ ℕ, AnalyticOnNhd ℂ (fun x => (P x).coeff α) U := by
    intro α
    have heq : (fun x => (P x).coeff α) =
        fun x => if ∑ i, α i ≤ N₀ then φ x (fun i => α i) else 0 := by
      funext x
      exact Hilbert16.OneRateLayers.finiteFastPolynomial_coeff N₀ (φ x) α
    rw [heq]
    by_cases hle : ∑ i, α i ≤ N₀
    · simpa [hle] using hφ (fun i => α i)
    · simpa [hle] using (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  have hP_pow := analyticOnNhd_coeff_pow_local P hP_coeff
  have hsum : AnalyticOnNhd ℂ
      (fun x => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α₀,
        ∑ r ∈ Finset.range (N₀ + 1),
          (iteratedDeriv r (G x (fun i => p.1 i)) 0 / (r.factorial : ℂ)) *
            ((P x) ^ r).coeff p.2) U := by
    refine Finset.analyticOnNhd_fun_sum _ fun p _ => ?_
    refine Finset.analyticOnNhd_fun_sum _ fun r _ => ?_
    exact ((hG (fun i => p.1 i) r).div_const (c := (r.factorial : ℂ))).mul (hP_pow r p.2)
  refine AnalyticOnNhd.congr hU hsum fun x hx => ?_
  exact (mixedStateComposition_eq_sum_of_zero Sp (G x) (hφ0 x hx) μ).symm

private theorem analyticOnNhd_mixedInputUnit_local (Sp : MixedSpec) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    {H_arr : MixedFastIndex Sp → E → ℂ} (hH0 : ∀ x, H_arr 0 x = 0)
    (hH_ana : ∀ ν, AnalyticOnNhd ℂ (H_arr ν) U) (μ : MixedFastIndex Sp) :
    AnalyticOnNhd ℂ (fun x =>
      mixedCoefficientAnalytic Complex.exp (fun ν => H_arr ν x) μ) U := by
  classical
  let d := Sp.left.count + Sp.right.count
  let N₀ := additiveFastDegree μ
  let α₀ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let P : E → MvPolynomial (Fin d) ℂ := fun x =>
    finiteFastPolynomial N₀ (fun ν => H_arr ν x) - MvPolynomial.C (H_arr 0 x)
  have hP_coeff : ∀ α : Fin d →₀ ℕ, AnalyticOnNhd ℂ (fun x => (P x).coeff α) U := by
    intro α
    have heq : (fun x => (P x).coeff α) =
        fun x => if ∑ i, α i ≤ N₀ then H_arr (fun i => α i) x else 0 := by
      funext x
      simp only [P, hH0 x, map_zero, sub_zero]
      exact Hilbert16.OneRateLayers.finiteFastPolynomial_coeff N₀ (fun ν => H_arr ν x) α
    rw [heq]
    by_cases hle : ∑ i, α i ≤ N₀
    · simpa [hle] using hH_ana (fun i => α i)
    · simpa [hle] using (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  have hP_pow := analyticOnNhd_coeff_pow_local P hP_coeff
  have hsum : AnalyticOnNhd ℂ
      (fun x => ∑ r ∈ Finset.range (N₀ + 1),
        (iteratedDeriv r Complex.exp (H_arr 0 x) / (r.factorial : ℂ)) *
          ((P x) ^ r).coeff α₀) U := by
    refine Finset.analyticOnNhd_fun_sum _ fun r _ => ?_
    have hmul_eq :
        (fun x : E => (iteratedDeriv r Complex.exp (H_arr 0 x) / (r.factorial : ℂ)) *
          ((P x) ^ r).coeff α₀) =
        fun x => (iteratedDeriv r Complex.exp 0 / (r.factorial : ℂ)) * ((P x) ^ r).coeff α₀ := by
      funext x; rw [hH0 x]
    rw [hmul_eq]
    exact analyticOnNhd_const.mul (hP_pow r α₀)
  have hEq : (fun x => mixedCoefficientAnalytic Complex.exp (fun ν => H_arr ν x) μ) =
      fun x => ∑ r ∈ Finset.range (N₀ + 1),
        (iteratedDeriv r Complex.exp (H_arr 0 x) / (r.factorial : ℂ)) *
          ((P x) ^ r).coeff α₀ := by
    funext x
    simp [mixedCoefficientAnalytic, N₀, α₀, P, MvPolynomial.coeff_C_mul]
  rw [hEq]
  exact hsum

private theorem iteratedDeriv_slice_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W_set : Set (E × ℂ)} (hW : IsOpen W_set) {G : E × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G W_set) (x : E) (hx : (x, 0) ∈ W_set) (r : ℕ) :
    iteratedDeriv r (fun v => G (x, v)) 0 =
      iteratedFDeriv ℂ r G (x, 0) (fun _ => (0, 1)) := by
  let pt : E × ℂ := (x, 0)
  let S_shift : Set (E × ℂ) := (fun z : E × ℂ => z + pt) ⁻¹' W_set
  let L_in : ℂ →L[ℂ] E × ℂ := ContinuousLinearMap.inr ℂ E ℂ
  let T_fn : E × ℂ → ℂ := fun z => G (z + pt)
  have hSopen : IsOpen S_shift := hW.preimage (continuous_id.add continuous_const)
  have hPreopen : IsOpen (L_in ⁻¹' S_shift) := hSopen.preimage L_in.continuous
  have haS : (0 : E × ℂ) ∈ S_shift := by
    change (0 : E × ℂ) + pt ∈ W_set
    simpa [pt] using hx
  have hL0 : L_in 0 ∈ S_shift := by
    change L_in 0 + pt ∈ W_set
    simpa [L_in, pt] using hx
  have hT : ContDiffOn ℂ r T_fn S_shift := by
    intro z hz
    have hshift : AnalyticAt ℂ (fun y : E × ℂ => y + pt) z := by fun_prop
    have hanalytic : AnalyticAt ℂ T_fn z :=
      AnalyticAt.comp (f := fun y : E × ℂ => y + pt) (hG (z + pt) hz) hshift
    exact hanalytic.contDiffAt.contDiffWithinAt
  have hcomp := L_in.iteratedFDerivWithin_comp_right (f := T_fn) hT hSopen.uniqueDiffOn
    hPreopen.uniqueDiffOn hL0 (i := r) le_rfl
  have hTwithin : iteratedFDerivWithin ℂ r T_fn S_shift (0, 0) = iteratedFDeriv ℂ r T_fn (0, 0) :=
    iteratedFDerivWithin_of_isOpen r hSopen (x := (0, 0)) (by
      change (0 : E × ℂ) + pt ∈ W_set
      simpa [pt] using hx)
  have hLinewithin :
      iteratedFDerivWithin ℂ r (T_fn ∘ L_in) (L_in ⁻¹' S_shift) 0 =
        iteratedFDeriv ℂ r (T_fn ∘ L_in) 0 :=
    iteratedFDerivWithin_of_isOpen r hPreopen (x := 0) (by simpa using haS)
  have hEval := congrArg (fun f => f (fun _ : Fin r => (1 : ℂ))) hcomp
  have hcompEval :
      iteratedFDeriv ℂ r (T_fn ∘ L_in) 0 (fun _ : Fin r => (1 : ℂ)) =
        iteratedFDeriv ℂ r T_fn (0, 0) (fun _ : Fin r => (0, 1)) := by
    rw [← hLinewithin, ← hTwithin]
    simpa [L_in, ContinuousMultilinearMap.compContinuousLinearMap_apply] using hEval
  have hslice : (fun v : ℂ => G (x, v)) = T_fn ∘ L_in := by
    funext v; simp [T_fn, L_in, pt]
  calc
    iteratedDeriv r (fun v => G (x, v)) 0 =
        iteratedFDeriv ℂ r (fun v => G (x, v)) 0 (fun _ : Fin r => (1 : ℂ)) := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
    _ = iteratedFDeriv ℂ r (T_fn ∘ L_in) 0 (fun _ : Fin r => (1 : ℂ)) := by rw [hslice]
    _ = iteratedFDeriv ℂ r T_fn 0 (fun _ : Fin r => (0, 1)) := hcompEval
    _ = iteratedFDeriv ℂ r G (x, 0) (fun _ : Fin r => (0, 1)) := by
      have hshift := iteratedFDeriv_comp_add_right (𝕜 := ℂ) (f := G) r pt (0 : E × ℂ)
      have heval := congrArg (fun f : ContinuousMultilinearMap ℂ (fun _ : Fin r => E × ℂ) ℂ =>
        f (fun _ : Fin r => (0, 1))) hshift
      simpa [T_fn, pt] using heval

private theorem analyticOnNhd_iteratedDeriv_snd_local {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (hU : IsOpen U)
    {ρ : ℝ} (hρ : 0 < ρ) {G : E × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (U ×ˢ Metric.ball (0 : ℂ) ρ)) (r : ℕ) :
    AnalyticOnNhd ℂ (fun x => iteratedDeriv r (fun z => G (x, z)) 0) U := by
  let W_set : Set (E × ℂ) := U ×ˢ Metric.ball (0 : ℂ) ρ
  have hW : IsOpen W_set := hU.prod Metric.isOpen_ball
  let dir : Fin r → E × ℂ := fun _ => (0, 1)
  let ev : ContinuousMultilinearMap ℂ (fun _ : Fin r => E × ℂ) ℂ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => f dir
        map_add' := by intro f g; simp
        map_smul' := by intro c f; simp }
      (∏ i, ‖dir i‖) (by intro f; simpa [mul_comm] using f.le_opNorm dir)
  have hder : AnalyticOnNhd ℂ (fun y : E × ℂ => iteratedFDeriv ℂ r G y dir) W_set := by
    have hc := ev.comp_analyticOnNhd (hG.iteratedFDeriv_of_isOpen hW r)
    exact AnalyticOnNhd.congr hW hc (fun y _ => by simp [ev, LinearMap.mkContinuous_apply])
  have hpair : AnalyticOnNhd ℂ (fun x : E => (x, (0 : ℂ))) U := by
    have hp := (ContinuousLinearMap.inl ℂ E ℂ).analyticOnNhd U
    exact AnalyticOnNhd.congr hU hp (fun x _ => by simp)
  have hmaps : Set.MapsTo (fun x : E => (x, (0 : ℂ))) U W_set :=
    fun x hx => ⟨hx, Metric.mem_ball_self hρ⟩
  have hcomp : AnalyticOnNhd ℂ (fun x : E => iteratedFDeriv ℂ r G (x, 0) dir) U := by
    simpa [Function.comp_def] using hder.comp hpair hmaps
  exact AnalyticOnNhd.congr hU hcomp fun x hx =>
    (iteratedDeriv_slice_local hW hG x (hmaps hx) r).symm

private theorem analyticOnNhd_scaled_integral_finite {d : ℕ} {U' : Set (Fin d → ℂ)}
    (hU' : IsOpen U') {R : ℝ} (v_fn : (Fin d → ℂ) →L[ℂ] ℂ)
    (hv : ∀ y ∈ U', ‖v_fn y‖ < R) {H : (Fin d → ℂ) × ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (U' ×ˢ Metric.ball (0 : ℂ) R)) :
    AnalyticOnNhd ℂ (fun y => ∫ s in (0 : ℝ)..1, H (y, v_fn y * (s : ℂ))) U' := by
  refine Hilbert16.AdditivePrimitives.PolydiscCauchy.analyticOnNhd_of_differentiableOn_finite
    hU' fun y₀ hy₀ => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU' y₀ hy₀
  have hε2 : 0 < ε / 2 := half_pos hε
  have hcl : Metric.closedBall y₀ (ε / 2) ⊆ U' :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  let L_map (s : ℝ) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) × ℂ :=
    ContinuousLinearMap.inl ℂ (Fin d → ℂ) ℂ +
      (s : ℂ) • (ContinuousLinearMap.inr ℂ (Fin d → ℂ) ℂ).comp v_fn
  have hL_apply (s : ℝ) (y : Fin d → ℂ) : L_map s y = (y, v_fn y * (s : ℂ)) := by
    simp [L_map, mul_comm]
  have hL_cont : Continuous L_map :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hL_norm (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : ‖L_map s‖ ≤ 1 + ‖v_fn‖ := by
    have hs_abs : ‖(s : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2
    have hinl : ‖ContinuousLinearMap.inl ℂ (Fin d → ℂ) ℂ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
        simp [Prod.norm_def]
    have hinr : ‖(ContinuousLinearMap.inr ℂ (Fin d → ℂ) ℂ).comp v_fn‖ ≤ ‖v_fn‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      simpa [Prod.norm_def] using v_fn.le_opNorm y
    calc
      ‖L_map s‖ ≤ ‖ContinuousLinearMap.inl ℂ (Fin d → ℂ) ℂ‖ +
          ‖(s : ℂ) • (ContinuousLinearMap.inr ℂ (Fin d → ℂ) ℂ).comp v_fn‖ :=
        norm_add_le _ _
      _ = ‖ContinuousLinearMap.inl ℂ (Fin d → ℂ) ℂ‖ +
          ‖(s : ℂ)‖ * ‖(ContinuousLinearMap.inr ℂ (Fin d → ℂ) ℂ).comp v_fn‖ := by
        rw [norm_smul]
      _ ≤ 1 + 1 * ‖v_fn‖ := by
        gcongr
      _ = 1 + ‖v_fn‖ := by ring
  have hmem_seg : ∀ y ∈ U', ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (y, v_fn y * (s : ℂ)) ∈ U' ×ˢ Metric.ball (0 : ℂ) R := by
    intro y hy s hs
    refine ⟨hy, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    calc
      ‖v_fn y‖ * s ≤ ‖v_fn y‖ * 1 :=
        mul_le_mul_of_nonneg_left hs.2 (norm_nonneg _)
      _ < R := by simpa using hv y hy
  let ψ : ℝ × (Fin d → ℂ) → (Fin d → ℂ) × ℂ := fun p => (p.2, v_fn p.2 * (p.1 : ℂ))
  have hψ_cont : Continuous ψ :=
    continuous_snd.prodMk ((v_fn.continuous.comp continuous_snd).mul
      (Complex.continuous_ofReal.comp continuous_fst))
  let T_tube : Set ((Fin d → ℂ) × ℂ) :=
    ψ '' (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall y₀ (ε / 2))
  have hTc : IsCompact T_tube :=
    (isCompact_Icc.prod (isCompact_closedBall y₀ (ε / 2))).image hψ_cont
  have hTU : T_tube ⊆ U' ×ˢ Metric.ball (0 : ℂ) R := by
    rintro _ ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
    exact hmem_seg y (hcl hy) s hs
  have hOpen_prod : IsOpen (U' ×ˢ Metric.ball (0 : ℂ) R) := hU'.prod Metric.isOpen_ball
  have hfd : ContinuousOn (fderiv ℂ H) (U' ×ˢ Metric.ball (0 : ℂ) R) :=
    (hH.fderiv_of_isOpen hOpen_prod).continuousOn
  obtain ⟨M_raw, hM_raw⟩ := (hTc.image_of_continuousOn (hfd.mono hTU)).isBounded.exists_norm_le
  let M_bd : ℝ := max M_raw 0
  have hIoc : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one]
    exact Set.Ioc_subset_Icc_self
  have hF_cont : ∀ y ∈ U', ContinuousOn (fun s : ℝ => H (y, v_fn y * (s : ℂ)))
      (Set.Icc (0 : ℝ) 1) := by
    intro y hy
    refine hH.continuousOn.comp
      (continuous_const.prodMk (continuous_const.mul Complex.continuous_ofReal)).continuousOn ?_
    intro s hs
    exact hmem_seg y hy s hs
  let F'_map (y : Fin d → ℂ) (s : ℝ) : (Fin d → ℂ) →L[ℂ] ℂ :=
    (fderiv ℂ H (y, v_fn y * (s : ℂ))).comp (L_map s)
  have hF'0_cont : ContinuousOn (F'_map y₀) (Set.Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun s : ℝ => fderiv ℂ H (y₀, v_fn y₀ * (s : ℂ)))
        (Set.Icc (0 : ℝ) 1) :=
      hfd.comp
        (continuous_const.prodMk (continuous_const.mul Complex.continuous_ofReal)).continuousOn
        (fun s hs => hmem_seg y₀ hy₀ s hs)
    exact h1.clm_comp hL_cont.continuousOn
  have hhas : HasFDerivAt (fun y => ∫ s in (0 : ℝ)..1, H (y, v_fn y * (s : ℂ)))
      (∫ s in (0 : ℝ)..1, F'_map y₀ s) y₀ := by
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y s => H (y, v_fn y * (s : ℂ)))
      (F' := F'_map)
      (s := Metric.ball y₀ (ε / 2))
      (bound := fun _ : ℝ => M_bd * (1 + ‖v_fn‖))
      (Metric.ball_mem_nhds y₀ hε2) ?_
      ((hF_cont y₀ hy₀).intervalIntegrable_of_Icc zero_le_one) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [hU'.mem_nhds hy₀] with y hy
      exact (hF_cont y hy).aestronglyMeasurable_of_subset_isCompact
        isCompact_Icc measurableSet_uIoc hIoc
    · exact hF'0_cont.aestronglyMeasurable_of_subset_isCompact
        isCompact_Icc measurableSet_uIoc hIoc
    · refine Filter.Eventually.of_forall fun s hs y hy => ?_
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := hIoc hs
      have hy_T : (y, v_fn y * (s : ℂ)) ∈ T_tube :=
        ⟨(s, y), ⟨hs_Icc, Metric.ball_subset_closedBall hy⟩, rfl⟩
      have hfd_le : ‖fderiv ℂ H (y, v_fn y * (s : ℂ))‖ ≤ M_bd :=
        (hM_raw _ ⟨_, hy_T, rfl⟩).trans (le_max_left _ _)
      calc
        ‖F'_map y s‖ ≤ ‖fderiv ℂ H (y, v_fn y * (s : ℂ))‖ * ‖L_map s‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M_bd * (1 + ‖v_fn‖) :=
          mul_le_mul hfd_le (hL_norm s hs_Icc) (norm_nonneg _) (le_max_right _ _)
    · refine Filter.Eventually.of_forall fun s hs y hy => ?_
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := hIoc hs
      have hyU : y ∈ U' := hcl (Metric.ball_subset_closedBall hy)
      have hpt_mem : (y, v_fn y * (s : ℂ)) ∈ U' ×ˢ Metric.ball (0 : ℂ) R :=
        hmem_seg y hyU s hs_Icc
      have hH_diff : HasFDerivAt H (fderiv ℂ H (y, v_fn y * (s : ℂ))) (L_map s y) := by
        rw [hL_apply]
        exact (hH _ hpt_mem).differentiableAt.hasFDerivAt
      have hcomp := hH_diff.comp y (L_map s).hasFDerivAt
      simpa only [Function.comp_def, hL_apply, F'_map] using hcomp
  exact hhas.differentiableAt.differentiableWithinAt

private theorem analyticOnNhd_scaled_integral_finDim {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {R : ℝ} (v_fn : E →L[ℂ] ℂ)
    (hv : ∀ q ∈ U, ‖v_fn q‖ < R) {H : E × ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (U ×ˢ Metric.ball (0 : ℂ) R)) :
    AnalyticOnNhd ℂ (fun q => ∫ s in (0 : ℝ)..1, H (q, v_fn q * (s : ℂ))) U := by
  let d : ℕ := Module.finrank ℂ E
  let e : E ≃L[ℂ] (Fin d → ℂ) := (Module.finBasis ℂ E).equivFunL
  let U' : Set (Fin d → ℂ) := e.symm ⁻¹' U
  have hU' : IsOpen U' := hU.preimage e.symm.continuous
  let v' : (Fin d → ℂ) →L[ℂ] ℂ := v_fn.comp e.symm.toContinuousLinearMap
  have hv' : ∀ y ∈ U', ‖v' y‖ < R := fun y hy => hv (e.symm y) hy
  let H' : (Fin d → ℂ) × ℂ → ℂ := fun p => H (e.symm p.1, p.2)
  have hH' : AnalyticOnNhd ℂ H' (U' ×ˢ Metric.ball (0 : ℂ) R) := by
    have hmap : AnalyticOnNhd ℂ (fun p : (Fin d → ℂ) × ℂ => (e.symm p.1, p.2))
        (U' ×ˢ Metric.ball (0 : ℂ) R) :=
      (e.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.fst ℂ (Fin d → ℂ) ℂ)).analyticOnNhd _ |>.prod
        ((ContinuousLinearMap.snd ℂ (Fin d → ℂ) ℂ).analyticOnNhd _)
    exact hH.comp hmap (fun p hp => ⟨hp.1, hp.2⟩)
  have hInt' := analyticOnNhd_scaled_integral_finite hU' v' hv' hH'
  intro q hq
  have hqe : e q ∈ U' := by simpa [U'] using hq
  have hcomp := (hInt' (e q) hqe).comp (e.toContinuousLinearMap.analyticAt q)
  have heq : (fun x : E => ∫ s in (0 : ℝ)..1, H' (e x, v' (e x) * (s : ℂ))) =
      fun x : E => ∫ s in (0 : ℝ)..1, H (x, v_fn x * (s : ℂ)) := by
    funext x
    simp [H', v']
  change AnalyticAt ℂ (fun x : E => ∫ s in (0 : ℝ)..1, H' (e x, v' (e x) * (s : ℂ))) q at hcomp
  simpa [heq] using hcomp

private theorem norm_iteratedDeriv_exp_zero_div_le_one (r : ℕ) :
    ‖iteratedDeriv r Complex.exp 0 / (r.factorial : ℂ)‖ ≤ 1 := by
  simp only [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp, Complex.exp_zero,
    norm_div, norm_one, Complex.norm_natCast]
  rw [div_le_one₀ (by positivity)]
  exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero r))

/-! ### Retained ratio analyticity, pole gap, and normal convergence of chart layers -/

private theorem analyticOnNhd_poleRatio_on_wide {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ) :
    AnalyticOnNhd ℂ (fun q => (fastPoleRatio g (fastExtension D)).value q.1)
      (fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p) := by
  let W_room :=
    fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p
  let E_ext := fastExtension D
  let Q_rat := fastPoleRatio g E_ext
  let π_slot (t : Fin (Fintype.card (FastSlotIndex g))) :
      (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj t).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.fst ℂ _ _))
  let π_ord :
      (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) →L[ℂ]
        ComplexSpace n :=
    (ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.fst ℂ _ _)
  have hmaps_ord : Set.MapsTo π_ord W_room E_ext.domain :=
    fun q hq => hq.1.1.1.1
  have hbg (l : Fin m) : AnalyticOnNhd ℂ (fun q => E_ext.background q.1.2 l) W_room :=
    (E_ext.background_analytic l).comp (π_ord.analyticOnNhd W_room) hmaps_ord
  have hunit : AnalyticOnNhd ℂ (fun q => Q_rat.unit q.1.2) W_room := by
    change AnalyticOnNhd ℂ (fun q =>
      ((g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ) : ℂ) *
        Complex.exp (E_ext.background q.1.2 (g.leadingNode 1) -
          E_ext.background q.1.2 (g.leadingNode (otherMixedClock 1)) -
          E_ext.background q.1.2 g.ratioNode)) W_room
    exact analyticOnNhd_const.mul
      (((hbg (g.leadingNode 1)).sub (hbg (g.leadingNode (otherMixedClock 1)))).sub
        (hbg g.ratioNode)).cexp
  have hnum_sum : AnalyticOnNhd ℂ
      (fun q => 1 + ∑ t, Q_rat.numerator t q.1.2 * q.1.1 t) W_room :=
    analyticOnNhd_const.add
      (Finset.analyticOnNhd_fun_sum Finset.univ fun t _ =>
        analyticOnNhd_const.mul ((π_slot t).analyticOnNhd W_room))
  have hden_sum : AnalyticOnNhd ℂ
      (fun q => 1 + ∑ t, Q_rat.denominator t q.1.2 * q.1.1 t) W_room :=
    analyticOnNhd_const.add
      (Finset.analyticOnNhd_fun_sum Finset.univ fun t _ =>
        analyticOnNhd_const.mul ((π_slot t).analyticOnNhd W_room))
  have hden : AnalyticOnNhd ℂ
      (fun q => q.1.1 Q_rat.inverseSlot * (1 + ∑ t, Q_rat.denominator t q.1.2 * q.1.1 t)) W_room :=
    ((π_slot Q_rat.inverseSlot).analyticOnNhd W_room).mul hden_sum
  have hden_ne : ∀ q ∈ W_room,
      q.1.1 Q_rat.inverseSlot * (1 + ∑ t, Q_rat.denominator t q.1.2 * q.1.1 t) ≠ 0 := by
    intro q hq
    have hreg := (hq.2.2.2.2.2.2.1 rfl).1
    exact mul_ne_zero hreg.1 hreg.2
  exact (hunit.mul hnum_sum).div hden hden_ne

private theorem analyticOnNhd_fastAmplitudes_coord {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (V : Set E)
    (π_pt : E →L[ℂ] MixedCoefficientPoint S)
    (i : Fin (S.left.count + S.right.count)) :
    AnalyticOnNhd ℂ (fun q => fastAmplitudes (π_pt q) i) V := by
  refine Fin.addCases (m := S.left.count) (n := S.right.count)
    (motive := fun idx => AnalyticOnNhd ℂ (fun q => fastAmplitudes (π_pt q) idx) V)
    (fun j => ?_) (fun j => ?_) i
  · have heq : (fun q => fastAmplitudes (π_pt q) (Fin.castAdd S.right.count j)) =
        ((ContinuousLinearMap.proj j).comp
          ((ContinuousLinearMap.fst ℂ _ _).comp π_pt)) := by
      funext q
      simp [fastAmplitudes, Fin.append_left]
    rw [heq]
    exact ContinuousLinearMap.analyticOnNhd _ V
  · have heq : (fun q => fastAmplitudes (π_pt q) (Fin.natAdd S.left.count j)) =
        ((ContinuousLinearMap.proj j).comp
          ((ContinuousLinearMap.fst ℂ _ _).comp
            ((ContinuousLinearMap.snd ℂ _ _).comp π_pt))) := by
      funext q
      simp [fastAmplitudes, Fin.append_right]
    rw [heq]
    exact ContinuousLinearMap.analyticOnNhd _ V

private theorem exists_pole_gap_at_point (M₀ : ℕ) (hM₀ : 1 ≤ M₀) (c₀ D₀ : ℂ)
    (hD₀ : ‖D₀‖ < 1 / 2)
    (hpole : ∀ z : ℂ, ‖z‖ ≤ ‖D₀‖ → mixedChartPoleFree S M₀ c₀ z) :
    ∃ d₁ : ℝ, ‖D₀‖ < d₁ ∧ d₁ ≤ 1 / 2 ∧
      ∀ μ : MixedFastIndex S, ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ M₀ →
        d₁ ≤ ‖c₀ + (mixedChartImbalance S μ : ℂ) / (l : ℂ)‖ := by
  classical
  have hpoint : ∀ μ : MixedFastIndex S, ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ M₀ →
      ‖D₀‖ < ‖c₀ + (mixedChartImbalance S μ : ℂ) / (l : ℂ)‖ := by
    intro μ l hl hlM
    by_contra hle
    push Not at hle
    have hlC : (l : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hl
    have hfree := hpole (c₀ + (mixedChartImbalance S μ : ℂ) / (l : ℂ)) hle μ l hl hlM
    apply hfree
    calc
      (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c₀ - (c₀ + (mixedChartImbalance S μ : ℂ) / (l : ℂ))) =
          (mixedChartImbalance S μ : ℂ) - (l : ℂ) * ((mixedChartImbalance S μ : ℂ) / (l : ℂ)) := by
        ring
      _ = 0 := by rw [mul_div_cancel₀ _ hlC, sub_self]
  let ω : ℚ := fastOmega S
  have hω_pos : (0 : ℝ) < (ω : ℝ) := fastOmega_pos S
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let K_box : ℕ := ⌈(‖c₀‖ + 1) * (M₀ : ℝ) / (ω : ℝ)⌉₊ + 1
  let B_fin : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)).erase 0) ×ˢ
      Finset.Icc (-(K_box : ℤ)) (K_box : ℤ)
  let B_filt : Finset (ℤ × ℤ) :=
    B_fin.filter (fun lz => ∃ μ : MixedFastIndex S, mixedChartImbalance S μ = ω * (lz.2 : ℚ))
  let distFn (lz : ℤ × ℤ) : ℝ := ‖c₀ + ((ω * (lz.2 : ℚ) : ℚ) : ℂ) / (lz.1 : ℂ)‖
  have houtside : ∀ (l z : ℤ), l ≠ 0 → l.natAbs ≤ M₀ → (K_box : ℤ) < |z| →
      (1 / 2 : ℝ) ≤ ‖c₀ + ((ω * (z : ℚ) : ℚ) : ℂ) / (l : ℂ)‖ := by
    intro l z hl hlM hz_big
    have hl_norm_pos : (0 : ℝ) < ‖(l : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast abs_pos.mpr hl
    have hl_norm_le : ‖(l : ℂ)‖ ≤ (M₀ : ℝ) := by
      rw [Complex.norm_intCast]
      have : |l| ≤ (M₀ : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hlM
      exact_mod_cast this
    have hz_norm_ge : (K_box : ℝ) ≤ ‖(z : ℂ)‖ := by
      rw [Complex.norm_intCast]
      have : (K_box : ℤ) ≤ |z| := hz_big.le
      exact_mod_cast this
    have hK_ge : (‖c₀‖ + 1) * (M₀ : ℝ) / (ω : ℝ) ≤ (K_box : ℝ) := by
      calc
        (‖c₀‖ + 1) * (M₀ : ℝ) / (ω : ℝ) ≤
            (⌈(‖c₀‖ + 1) * (M₀ : ℝ) / (ω : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (K_box : ℝ) := by simp [K_box]
    have hquot_ge : ‖c₀‖ + 1 ≤ ‖((ω * (z : ℚ) : ℚ) : ℂ) / (l : ℂ)‖ := by
      rw [norm_div, Rat.cast_mul, Rat.cast_intCast, norm_mul,
        show ‖(ω : ℂ)‖ = (ω : ℝ) by
          rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_of_nonneg hω_pos.le]]
      rw [le_div_iff₀ hl_norm_pos]
      calc
        (‖c₀‖ + 1) * ‖(l : ℂ)‖ ≤ (‖c₀‖ + 1) * (M₀ : ℝ) :=
          mul_le_mul_of_nonneg_left hl_norm_le (by positivity)
        _ = ((‖c₀‖ + 1) * (M₀ : ℝ) / (ω : ℝ)) * (ω : ℝ) :=
          (div_mul_cancel₀ _ hω_pos.ne').symm
        _ ≤ (K_box : ℝ) * (ω : ℝ) :=
          mul_le_mul_of_nonneg_right hK_ge hω_pos.le
        _ ≤ ‖(z : ℂ)‖ * (ω : ℝ) :=
          mul_le_mul_of_nonneg_right hz_norm_ge hω_pos.le
        _ = (ω : ℝ) * ‖(z : ℂ)‖ := mul_comm _ _
    have htri : ‖((ω * (z : ℚ) : ℚ) : ℂ) / (l : ℂ)‖ ≤
        ‖c₀ + ((ω * (z : ℚ) : ℚ) : ℂ) / (l : ℂ)‖ + ‖c₀‖ := by
      have := norm_sub_le (c₀ + ((ω * (z : ℚ) : ℚ) : ℂ) / (l : ℂ)) c₀
      simpa [add_sub_cancel_left] using this
    linarith
  by_cases hne : B_filt.Nonempty
  · obtain ⟨lz₀, hlz₀_mem, hlz₀_min⟩ := Finset.exists_min_image B_filt distFn hne
    obtain ⟨hlz₀_fin, μ₀, hμ₀⟩ := Finset.mem_filter.mp hlz₀_mem
    have hl₀_mem := (Finset.mem_product.mp hlz₀_fin).1
    have hl₀_ne : lz₀.1 ≠ 0 := (Finset.mem_erase.mp hl₀_mem).1
    have hl₀_abs : lz₀.1.natAbs ≤ M₀ := by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_erase.mp hl₀_mem).2
      have habs : (lz₀.1.natAbs : ℤ) ≤ (M₀ : ℤ) := by
        rw [Int.natCast_natAbs]
        exact abs_le.mpr ⟨h1, h2⟩
      exact_mod_cast habs
    have hmin_gt : ‖D₀‖ < distFn lz₀ := by
      simpa [distFn, hμ₀] using hpoint μ₀ lz₀.1 hl₀_ne hl₀_abs
    refine ⟨min (distFn lz₀) (1 / 2), lt_min hmin_gt hD₀, min_le_right _ _, ?_⟩
    intro μ l hl hlM
    obtain ⟨z, hz⟩ := mixedChartImbalance_eq_omega_mul_int S μ
    rw [hz]
    by_cases hz_in : |z| ≤ (K_box : ℤ)
    · have hl_in : l ∈ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)).erase 0 := by
        refine Finset.mem_erase.mpr ⟨hl, Finset.mem_Icc.mpr ?_⟩
        exact abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hlM)
      have hz_Icc : z ∈ Finset.Icc (-(K_box : ℤ)) (K_box : ℤ) :=
        Finset.mem_Icc.mpr (abs_le.mp hz_in)
      have hmem_filt : (l, z) ∈ B_filt :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hl_in, hz_Icc⟩, ⟨μ, hz⟩⟩
      exact (min_le_left _ _).trans (hlz₀_min (l, z) hmem_filt)
    · push Not at hz_in
      exact (min_le_right _ _).trans (houtside l z hl hlM hz_in)
  · refine ⟨1 / 2, hD₀, le_rfl, ?_⟩
    intro μ l hl hlM
    obtain ⟨z, hz⟩ := mixedChartImbalance_eq_omega_mul_int S μ
    rw [hz]
    have hz_out : (K_box : ℤ) < |z| := by
      by_contra hz_in
      push Not at hz_in
      apply hne
      refine ⟨(l, z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ⟨μ, hz⟩⟩⟩
      · exact Finset.mem_erase.mpr ⟨hl, Finset.mem_Icc.mpr
          (abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hlM))⟩
      · exact Finset.mem_Icc.mpr (abs_le.mp hz_in)
    exact houtside l z hl hlM hz_out

private theorem analyticOnNhd_graphLayerEval {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ) :
    let N₀ := fastCutoff κ.cutoff p
    let M₀ := fastFiberOrder ν
    let χ := Φ.chart N₀ M₀ (Nat.le_add_left 1 _) (le_max_right _ _)
    AnalyticOnNhd ℂ (fun q =>
      fastLayerEval S false
        (fun μ => χ.graph μ ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2))
        (fastAmplitudes q.2) (fastSlotAt g q.1.1 .shift trivial))
      (fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p) := by
  intro N₀ M₀ χ
  let W_room :=
    fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p
  have hW_open : IsOpen W_room :=
    fastJointWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p
  have hc_ana : AnalyticOnNhd ℂ (fun q => (fastPoleRatio g (fastExtension D)).value q.1) W_room :=
    analyticOnNhd_poleRatio_on_wide g Φ κ ν p
  let π_pt :
      (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) →L[ℂ]
        MixedCoefficientPoint S :=
    ContinuousLinearMap.snd ℂ _ _
  let π_η :
      (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) →L[ℂ]
        ComplexSpace S.ordinaryDimension :=
    (ContinuousLinearMap.snd ℂ _ _).comp
      ((ContinuousLinearMap.snd ℂ _ _).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp π_pt))
  let π_D :
      (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (fastSlotEquiv g ⟨.shift, trivial⟩)).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.fst ℂ _ _))
  have hx_ana : AnalyticOnNhd ℂ
      (fun q => ((fastPoleRatio g (fastExtension D)).value q.1, (0 : ℂ), q.2.2.2.2)) W_room :=
    hc_ana.prod (analyticOnNhd_const.prod (π_η.analyticOnNhd W_room))
  have hx_maps : Set.MapsTo
      (fun q => ((fastPoleRatio g (fastExtension D)).value q.1, (0 : ℂ), q.2.2.2.2))
      W_room (mixedFastChartDomain S N₀ M₀ (4 * Φ.parameterRadius)) := by
    intro q hq
    have hdom := (hq.2.2.2.2.2.2.1 rfl).2.1
    refine ⟨hdom.1, hdom.2.1, hdom.2.2.1, ?_, hdom.2.2.2.2.1, hdom.2.2.2.2.2⟩
    have h1 := hdom.2.2.2.1
    have h2 := κ.parameter_le
    have h3 := Φ.parameter_positive
    linarith
  have hamp_ana : ∀ i, AnalyticOnNhd ℂ (fun q => fastAmplitudes q.2 i) W_room :=
    analyticOnNhd_fastAmplitudes_coord W_room π_pt
  unfold fastLayerEval
  refine analyticOnNhd_tsum_of_summable_bound hW_open (fun μ => ?_) χ.graph_summable (fun μ q hq => ?_)
  · exact ((χ.graph_analytic μ).comp hx_ana hx_maps).mul
      (analyticOnNhd_fastMonomial_comp hamp_ana μ) |>.mul
        ((π_D.analyticOnNhd W_room).pow (fastDampingSteps S false μ))
  · have hamp_le : ‖fastAmplitudes q.2‖ ≤ 4 * Φ.amplitude := by
      have h1 := hq.2.1
      have h2 := κ.amplitude_le
      have h3 := Φ.amplitude_positive
      linarith
    have hD_le : ‖fastSlotAt g q.1.1 .shift trivial‖ ≤ 1 := by
      have h1 := hq.2.2.2.2.1 (fastSlotEquiv g ⟨.shift, trivial⟩)
      have h2 := κ.slot_le
      change ‖q.1.1 (fastSlotEquiv g ⟨.shift, trivial⟩)‖ ≤ 1
      linarith
    have hg_le : ‖χ.graph μ ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2)‖ ≤
        χ.graphMajorant μ := χ.graph_bound μ _ (hx_maps hq)
    have hmon_le : ‖fastMonomial (fastAmplitudes q.2) μ‖ ≤
        (4 * Φ.amplitude) ^ additiveFastDegree μ :=
      norm_fastMonomial_le_of_norm_le _ μ (by linarith [Φ.amplitude_positive]) hamp_le
    have hpow_le : ‖(fastSlotAt g q.1.1 .shift trivial) ^ fastDampingSteps S false μ‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hD_le
    rw [norm_mul, norm_mul]
    calc
      ‖χ.graph μ ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2)‖ *
          ‖fastMonomial (fastAmplitudes q.2) μ‖ *
          ‖(fastSlotAt g q.1.1 .shift trivial) ^ fastDampingSteps S false μ‖ ≤
        χ.graphMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ * 1 := by
        have := (χ.majorants_nonnegative μ).1
        have := Φ.amplitude_positive
        gcongr
      _ = χ.graphMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ := mul_one _

private theorem analyticOnNhd_betaQuotient_on_open {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ)
    {U : Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S)}
    (hU_open : IsOpen U) (hUW : U ⊆
      fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
    (hU_nonempty : U.Nonempty) :
    let N₀ := fastCutoff κ.cutoff p
    let M₀ := fastFiberOrder ν
    let χ := Φ.chart N₀ M₀ (Nat.le_add_left 1 _) (le_max_right _ _)
    AnalyticOnNhd ℂ (fun q =>
      fastBetaQuotient S
        (fun μ => χ.beta μ ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2))
        (fastAmplitudes q.2) (fastSlotAt g q.1.1 .shift trivial)) U := by
  intro N₀ M₀ χ
  obtain ⟨q₀, hq₀U⟩ := hU_nonempty
  have hc_ana : AnalyticOnNhd ℂ (fun q => (fastPoleRatio g (fastExtension D)).value q.1) U :=
    (analyticOnNhd_poleRatio_on_wide g Φ κ ν p).mono hUW
  let π_pt :
      (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) →L[ℂ]
        MixedCoefficientPoint S :=
    ContinuousLinearMap.snd ℂ _ _
  let π_η :
      (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) →L[ℂ]
        ComplexSpace S.ordinaryDimension :=
    (ContinuousLinearMap.snd ℂ _ _).comp
      ((ContinuousLinearMap.snd ℂ _ _).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp π_pt))
  let π_D :
      (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (fastSlotEquiv g ⟨.shift, trivial⟩)).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.fst ℂ _ _))
  have hx_ana : AnalyticOnNhd ℂ
      (fun q => ((fastPoleRatio g (fastExtension D)).value q.1, (0 : ℂ), q.2.2.2.2)) U :=
    hc_ana.prod (analyticOnNhd_const.prod (π_η.analyticOnNhd U))
  have hx_maps : Set.MapsTo
      (fun q => ((fastPoleRatio g (fastExtension D)).value q.1, (0 : ℂ), q.2.2.2.2))
      U (mixedFastChartDomain S N₀ M₀ (4 * Φ.parameterRadius)) := by
    intro q hqU
    have hdom := ((hUW hqU).2.2.2.2.2.2.1 rfl).2.1
    refine ⟨hdom.1, hdom.2.1, hdom.2.2.1, ?_, hdom.2.2.2.2.1, hdom.2.2.2.2.2⟩
    linarith [hdom.2.2.2.1, κ.parameter_le, Φ.parameter_positive]
  have hβ_nonneg : ∀ μ, 0 ≤ χ.betaMajorant μ := fun μ =>
    (norm_nonneg _).trans (χ.beta_bound μ _ (hx_maps hq₀U))
  have hamp_ana : ∀ i, AnalyticOnNhd ℂ (fun q => fastAmplitudes q.2 i) U :=
    analyticOnNhd_fastAmplitudes_coord U π_pt
  unfold fastBetaQuotient
  refine analyticOnNhd_tsum_of_summable_bound hU_open (fun μ => ?_) χ.beta_summable (fun μ q hqU => ?_)
  · exact ((χ.beta_analytic μ).comp hx_ana hx_maps).mul
      (analyticOnNhd_fastMonomial_comp hamp_ana μ) |>.mul
        ((π_D.analyticOnNhd U).pow (fastDampingSteps S false μ - 1))
  · have hq := hUW hqU
    have hamp_le : ‖fastAmplitudes q.2‖ ≤ 4 * Φ.amplitude := by
      linarith [hq.2.1, κ.amplitude_le, Φ.amplitude_positive]
    have hD_le : ‖fastSlotAt g q.1.1 .shift trivial‖ ≤ 1 := by
      have h1 := hq.2.2.2.2.1 (fastSlotEquiv g ⟨.shift, trivial⟩)
      change ‖q.1.1 (fastSlotEquiv g ⟨.shift, trivial⟩)‖ ≤ 1
      linarith [κ.slot_le]
    have hβ_le := χ.beta_bound μ _ (hx_maps hqU)
    have hmon_le := norm_fastMonomial_le_of_norm_le _ μ (by linarith [Φ.amplitude_positive]) hamp_le
    have hpow_le : ‖(fastSlotAt g q.1.1 .shift trivial) ^ (fastDampingSteps S false μ - 1)‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hD_le
    rw [norm_mul, norm_mul]
    calc
      ‖χ.beta μ ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2)‖ *
          ‖fastMonomial (fastAmplitudes q.2) μ‖ *
          ‖(fastSlotAt g q.1.1 .shift trivial) ^ (fastDampingSteps S false μ - 1)‖ ≤
        χ.betaMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ * 1 := by
        have := hβ_nonneg μ
        have := Φ.amplitude_positive
        gcongr
      _ = χ.betaMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ := mul_one _

set_option maxHeartbeats 1600000 in
private theorem analyticOnNhd_detuningLayerEval {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ) (input : Bool)
    (Arr : MixedChartArray S)
    {U : Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S)}
    (hU_open : IsOpen U) (hUW : U ⊆
      fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
    (hU_nonempty : U.Nonempty)
    {ρ₀ ρ₁ τ B_c : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀₁ : ρ₀ < ρ₁)
    (hτ_pos : 0 < τ) (hBc_nonneg : 0 ≤ B_c)
    (hc_bound : ∀ q ∈ U, ‖(fastPoleRatio g (fastExtension D)).value q.1‖ ≤ B_c)
    (hD_bound : ∀ q ∈ U, ‖fastSlotAt g q.1.1 .shift trivial‖ ≤ min 1 (2 * ρ₀))
    (hdom_ball : ∀ q ∈ U, ∀ z ∈ Metric.ball (0 : ℂ) ρ₁,
      ((fastPoleRatio g (fastExtension D)).value q.1, z, q.2.2.2.2) ∈
        mixedFastChartDomain S (fastCutoff κ.cutoff p) (fastFiberOrder ν) (4 * Φ.parameterRadius) ∧
      mixedChartPoleMargin S (fastFiberOrder ν)
        ((fastPoleRatio g (fastExtension D)).value q.1, z, q.2.2.2.2) τ)
    (hArr_ana : ∀ κ_idx, AnalyticOnNhd ℂ (Arr κ_idx)
      (mixedFastChartDomain S (fastCutoff κ.cutoff p) (fastFiberOrder ν) (4 * Φ.parameterRadius)))
    {K_m : ℝ} {p_m : ℕ} (hKm_pos : 0 < K_m)
    (hArr_mero : ∀ x,
      x ∈ mixedFastChartDomain S (fastCutoff κ.cutoff p) (fastFiberOrder ν) (4 * Φ.parameterRadius) →
      mixedChartPoleMargin S (fastFiberOrder ν) x τ →
      Summable (fun κ_idx => ‖Arr κ_idx x‖ * Φ.amplitude ^ additiveFastDegree κ_idx) ∧
      (∑' κ_idx, ‖Arr κ_idx x‖ * Φ.amplitude ^ additiveFastDegree κ_idx) ≤
        K_m * (1 + ‖x.1‖ + τ⁻¹) ^ p_m) :
    let N₀ := fastCutoff κ.cutoff p
    let M₀ := fastFiberOrder ν
    let χ := Φ.chart N₀ M₀ (Nat.le_add_left 1 _) (le_max_right _ _)
    AnalyticOnNhd ℂ (fun q =>
      fastLayerEval S input
        (fun μ => mixedDetuningSubstitution S Arr χ.beta
          ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2) μ)
        (fastAmplitudes q.2) (fastSlotAt g q.1.1 .shift trivial)) U ∧
    (∀ q ∈ U, Summable (fun μ =>
      mixedDetuningSubstitution S Arr χ.beta
        ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2) μ *
        fastMonomial (fastAmplitudes q.2) μ *
        (fastSlotAt g q.1.1 .shift trivial) ^ fastDampingSteps S input μ)) := by
  intro N₀ M₀ χ
  let d := S.left.count + S.right.count
  obtain ⟨q₀, hq₀U⟩ := hU_nonempty
  have hρ₁_pos : 0 < ρ₁ := hρ₀_pos.trans hρ₀₁
  have hx0_dom : ∀ q ∈ U,
      ((fastPoleRatio g (fastExtension D)).value q.1, (0 : ℂ), q.2.2.2.2) ∈
        mixedFastChartDomain S N₀ M₀ (4 * Φ.parameterRadius) :=
    fun q hq => (hdom_ball q hq 0 (Metric.mem_ball_self hρ₁_pos)).1
  have hβ_nonneg : ∀ μ, 0 ≤ χ.betaMajorant μ := fun μ =>
    (norm_nonneg _).trans (χ.beta_bound μ _ (hx0_dom q₀ hq₀U))
  -- Analyticity of each term on U
  have hc_ana : AnalyticOnNhd ℂ (fun q => (fastPoleRatio g (fastExtension D)).value q.1) U :=
    (analyticOnNhd_poleRatio_on_wide g Φ κ ν p).mono hUW
  let π_pt :
      (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) →L[ℂ]
        MixedCoefficientPoint S :=
    ContinuousLinearMap.snd ℂ _ _
  let π_η :
      (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) →L[ℂ]
        ComplexSpace S.ordinaryDimension :=
    (ContinuousLinearMap.snd ℂ _ _).comp
      ((ContinuousLinearMap.snd ℂ _ _).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp π_pt))
  let π_D :
      (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (fastSlotEquiv g ⟨.shift, trivial⟩)).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.fst ℂ _ _))
  have hx0_ana : AnalyticOnNhd ℂ
      (fun q => ((fastPoleRatio g (fastExtension D)).value q.1, (0 : ℂ), q.2.2.2.2)) U :=
    hc_ana.prod (analyticOnNhd_const.prod (π_η.analyticOnNhd U))
  have hamp_ana : ∀ i, AnalyticOnNhd ℂ (fun q => fastAmplitudes q.2 i) U :=
    analyticOnNhd_fastAmplitudes_coord U π_pt
  have hxz_ana : AnalyticOnNhd ℂ
      (fun p_qz : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          MixedCoefficientPoint S) × ℂ =>
        ((fastPoleRatio g (fastExtension D)).value p_qz.1.1, p_qz.2, p_qz.1.2.2.2.2))
      (U ×ˢ Metric.ball (0 : ℂ) ρ₁) :=
    (analyticOnNhd_comp_fst hc_ana).prod
      ((analyticOnNhd_snd_local _).prod (analyticOnNhd_comp_fst (π_η.analyticOnNhd U)))
  have hArr_deriv_ana : ∀ κ_idx r, AnalyticOnNhd ℂ
      (fun q => iteratedDeriv r
        (fun z => Arr κ_idx ((fastPoleRatio g (fastExtension D)).value q.1, z, q.2.2.2.2)) 0) U := by
    intro κ_idx r
    have hcomp_joint : AnalyticOnNhd ℂ
        (fun p_qz : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
            MixedCoefficientPoint S) × ℂ =>
          Arr κ_idx ((fastPoleRatio g (fastExtension D)).value p_qz.1.1, p_qz.2, p_qz.1.2.2.2.2))
        (U ×ˢ Metric.ball (0 : ℂ) ρ₁) :=
      (hArr_ana κ_idx).comp hxz_ana (fun p_qz hp => (hdom_ball p_qz.1 hp.1 p_qz.2 hp.2).1)
    exact analyticOnNhd_iteratedDeriv_snd_local hU_open hρ₁_pos hcomp_joint r
  have hβ_ana : ∀ ν_idx, AnalyticOnNhd ℂ
      (fun q => χ.beta ν_idx ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2)) U :=
    fun ν_idx => (χ.beta_analytic ν_idx).comp hx0_ana hx0_dom
  have hsub_ana : ∀ μ, AnalyticOnNhd ℂ
      (fun q => mixedDetuningSubstitution S Arr χ.beta
        ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2) μ) U := by
    intro μ
    unfold mixedDetuningSubstitution
    exact analyticOnNhd_mixedStateComposition_of_zero S hU_open
      (fun q _ => χ.beta_support 0 _ (Or.inr (Or.inr rfl))) hArr_deriv_ana hβ_ana
  -- Uniform Cauchy bound on z-Taylor coefficients at 0
  let B_mero : ℝ := K_m * (1 + B_c + τ⁻¹) ^ p_m
  have hBmero_nonneg : 0 ≤ B_mero := by positivity
  have hcauchy : ∀ q ∈ U, ∀ κ_idx r,
      ‖iteratedDeriv r
          (fun z => Arr κ_idx ((fastPoleRatio g (fastExtension D)).value q.1, z, q.2.2.2.2)) 0 /
        (r.factorial : ℂ)‖ ≤
      B_mero * (Φ.amplitude⁻¹) ^ additiveFastDegree κ_idx * (ρ₀⁻¹) ^ r := by
    intro q hqU κ_idx r
    let slice : ℂ → ℂ :=
      fun z => Arr κ_idx ((fastPoleRatio g (fastExtension D)).value q.1, z, q.2.2.2.2)
    have hslice_ana : AnalyticOnNhd ℂ slice (Metric.ball (0 : ℂ) ρ₁) := by
      have hmap_z : AnalyticOnNhd ℂ
          (fun z : ℂ => ((fastPoleRatio g (fastExtension D)).value q.1, z, q.2.2.2.2))
          (Metric.ball (0 : ℂ) ρ₁) :=
        analyticOnNhd_const.prod (analyticOnNhd_id.prod analyticOnNhd_const)
      exact (hArr_ana κ_idx).comp hmap_z (fun z hz => (hdom_ball q hqU z hz).1)
    have hcl_sub : closure (Metric.ball (0 : ℂ) ρ₀) ⊆ Metric.ball (0 : ℂ) ρ₁ :=
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hρ₀₁)
    have hdiffCont : DiffContOnCl ℂ slice (Metric.ball (0 : ℂ) ρ₀) :=
      (hslice_ana.differentiableOn.mono hcl_sub).diffContOnCl
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) ρ₀,
        ‖slice z‖ ≤ B_mero * (Φ.amplitude⁻¹) ^ additiveFastDegree κ_idx := by
      intro z hz
      have hz_ball : z ∈ Metric.ball (0 : ℂ) ρ₁ :=
        Metric.closedBall_subset_ball hρ₀₁ (Metric.sphere_subset_closedBall hz)
      obtain ⟨hdom_z, hmar_z⟩ := hdom_ball q hqU z hz_ball
      obtain ⟨hsum_z, htsum_z⟩ := hArr_mero _ hdom_z hmar_z
      have hterm_z : ‖slice z‖ * Φ.amplitude ^ additiveFastDegree κ_idx ≤ B_mero := by
        calc
          ‖slice z‖ * Φ.amplitude ^ additiveFastDegree κ_idx ≤
              ∑' κ', ‖Arr κ' ((fastPoleRatio g (fastExtension D)).value q.1, z, q.2.2.2.2)‖ *
                Φ.amplitude ^ additiveFastDegree κ' :=
            hsum_z.le_tsum κ_idx (fun κ' _ =>
              mul_nonneg (norm_nonneg _) (pow_nonneg Φ.amplitude_positive.le _))
          _ ≤ K_m * (1 + ‖(fastPoleRatio g (fastExtension D)).value q.1‖ + τ⁻¹) ^ p_m := htsum_z
          _ ≤ K_m * (1 + B_c + τ⁻¹) ^ p_m := by
            gcongr
            exact hc_bound q hqU
      have hamp_pow_pos : 0 < Φ.amplitude ^ additiveFastDegree κ_idx :=
        pow_pos Φ.amplitude_positive _
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hamp_pow_pos]
      exact hterm_z
    have hderiv_le :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le r hρ₀_pos hdiffCont hsphere
    have hrfact_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hrfact_pos]
    calc
      ‖iteratedDeriv r slice 0‖ ≤
          (r.factorial : ℝ) * (B_mero * (Φ.amplitude⁻¹) ^ additiveFastDegree κ_idx) / ρ₀ ^ r :=
        hderiv_le
      _ = (B_mero * (Φ.amplitude⁻¹) ^ additiveFastDegree κ_idx * (ρ₀⁻¹) ^ r) *
          (r.factorial : ℝ) := by
        rw [inv_pow, div_eq_mul_inv]
        ring
  -- Construct q-independent summable majorant via ℝ≥0 / ℝ≥0∞
  let amp_r : ℝ≥0 := ⟨2 * κ.amplitude, by positivity [κ.amplitude_pos]⟩
  let d_max : ℝ≥0 := ⟨min 1 (2 * ρ₀), by positivity⟩
  let B_NN : ℝ≥0 := ⟨B_mero, hBmero_nonneg⟩
  let inv_amp : ℝ≥0 := ⟨Φ.amplitude⁻¹, inv_nonneg.mpr Φ.amplitude_positive.le⟩
  let inv_ρ₀ : ℝ≥0 := ⟨ρ₀⁻¹, inv_nonneg.mpr hρ₀_pos.le⟩
  let w_β : (Fin d →₀ ℕ) → ℝ≥0 := fun α =>
    if α ≠ 0 ∧ mixedChartImbalance S (⇑α) = 0 then
      ⟨χ.betaMajorant (⇑α), hβ_nonneg (⇑α)⟩
    else 0
  have hw_β_supp : ∀ α, w_β α ≠ 0 → α ≠ 0 ∧ mixedChartImbalance S (⇑α) = 0 := by
    intro α hne
    by_contra hnot
    simp [w_β, hnot] at hne
  let u_NN : (Fin d →₀ ℕ) → ℝ≥0 := fun α =>
    ∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α,
      ∑ r ∈ Finset.range ((∑ i, α i) + 1),
        (B_NN * (amp_r * inv_amp) ^ (∑ i, p_anti.1 i)) *
          (finsuppPowNN w_β r p_anti.2 * amp_r ^ (∑ i, p_anti.2 i) * (d_max * inv_ρ₀) ^ r)
  -- Prove ∑' α, (u_NN α : ℝ≥0∞) < ⊤
  have hu_lt_top : (∑' α : Fin d →₀ ℕ, (u_NN α : ℝ≥0∞)) < ⊤ := by
    let f_κ : (Fin d →₀ ℕ) → ℝ≥0∞ := fun α =>
      ((B_NN * (amp_r * inv_amp) ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)
    let g_ν : ℕ → (Fin d →₀ ℕ) → ℝ≥0∞ := fun r α =>
      ((finsuppPowNN w_β r α * amp_r ^ (∑ i, α i) * (d_max * inv_ρ₀) ^ r : ℝ≥0) : ℝ≥0∞)
    have hu_le_r : ∀ α : Fin d →₀ ℕ,
        (u_NN α : ℝ≥0∞) ≤ ∑' r : ℕ, ∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α,
          f_κ p_anti.1 * g_ν r p_anti.2 := by
      intro α
      simp only [u_NN, ENNReal.ofNNReal_finsetSum]
      calc
        (∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α,
            ∑ r ∈ Finset.range ((∑ i, α i) + 1), f_κ p_anti.1 * g_ν r p_anti.2) =
            ∑ r ∈ Finset.range ((∑ i, α i) + 1),
              ∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α,
                f_κ p_anti.1 * g_ν r p_anti.2 := Finset.sum_comm
        _ ≤ ∑' r : ℕ, ∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α,
              f_κ p_anti.1 * g_ν r p_anti.2 := ENNReal.sum_le_tsum _
    have hS_κ_lt : (∑' α : Fin d →₀ ℕ, f_κ α) < ⊤ := by
      have hratio_lt : ((amp_r * inv_amp : ℝ≥0) : ℝ) < 1 := by
        change (2 * κ.amplitude) * Φ.amplitude⁻¹ < 1
        rw [← div_eq_mul_inv, div_lt_one Φ.amplitude_positive]
        linarith [κ.amplitude_le, κ.amplitude_pos]
      have hgeom := (summable_fastDegree_geometric_local d
        (NNReal.coe_nonneg (amp_r * inv_amp)) hratio_lt).mul_left B_mero
      have hgeom_NN : Summable (fun μ : Fin d → ℕ =>
          B_NN * (amp_r * inv_amp) ^ additiveFastDegree μ) := by
        rw [← NNReal.summable_coe]
        have hgeom_eq : (fun μ : Fin d → ℕ =>
            ((B_NN * (amp_r * inv_amp) ^ additiveFastDegree μ : ℝ≥0) : ℝ)) =
            fun μ => B_mero * ((amp_r * inv_amp : ℝ≥0) : ℝ) ^ additiveFastDegree μ := by
          funext μ
          rw [NNReal.coe_mul, NNReal.coe_pow]
          rfl
        rw [hgeom_eq]
        exact hgeom
      have heq_tsum : (∑' α : Fin d →₀ ℕ, f_κ α) =
          ∑' μ : Fin d → ℕ, ((B_NN * (amp_r * inv_amp) ^ additiveFastDegree μ : ℝ≥0) : ℝ≥0∞) :=
        Finsupp.equivFunOnFinite.tsum_eq
          (fun μ => ((B_NN * (amp_r * inv_amp) ^ additiveFastDegree μ : ℝ≥0) : ℝ≥0∞))
      rw [heq_tsum, ← ENNReal.coe_tsum hgeom_NN]
      exact ENNReal.coe_lt_top
    have hb_le : (∑' α : Fin d →₀ ℕ, ((w_β α * amp_r ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) ≤
        ENNReal.ofReal (1 / 4) := by
      refine ennreal_tsum_le_of_real_tsum_le
        (fun α => w_β α * amp_r ^ (∑ i, α i))
        (fun μ => χ.betaMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ)
        (fun μ => mul_nonneg (hβ_nonneg μ) (pow_nonneg (by linarith [Φ.amplitude_positive]) _))
        χ.beta_summable (fun α => ?_) χ.beta_small.le
      have hamp_le : (amp_r : ℝ) ≤ 4 * Φ.amplitude := by
        change 2 * κ.amplitude ≤ 4 * Φ.amplitude
        linarith [κ.amplitude_le, Φ.amplitude_positive]
      have hw_le : (w_β α : ℝ) ≤ χ.betaMajorant (⇑α) := by
        by_cases h : α ≠ 0 ∧ mixedChartImbalance S (⇑α) = 0
        · obtain ⟨h1, h2⟩ := h
          simp [w_β, h1, h2]
          exact le_rfl
        · simp [w_β, h, hβ_nonneg (⇑α)]
      change (w_β α : ℝ) * (amp_r : ℝ) ^ (∑ i, α i) ≤
        χ.betaMajorant (⇑α) * (4 * Φ.amplitude) ^ additiveFastDegree (⇑α)
      exact mul_le_mul hw_le
        (pow_le_pow_left₀ (NNReal.coe_nonneg amp_r) hamp_le _)
        (pow_nonneg (NNReal.coe_nonneg amp_r) _)
        (hβ_nonneg (⇑α))
    have hdρ_le : ((d_max * inv_ρ₀ : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
      have hle2 : ((d_max * inv_ρ₀ : ℝ≥0) : ℝ) ≤ 2 := by
        change min 1 (2 * ρ₀) * ρ₀⁻¹ ≤ 2
        calc
          min 1 (2 * ρ₀) * ρ₀⁻¹ ≤ (2 * ρ₀) * ρ₀⁻¹ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (inv_nonneg.mpr hρ₀_pos.le)
          _ = 2 := mul_inv_cancel_right₀ hρ₀_pos.ne' 2
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hle2
    have hS_r_lt : (∑' r : ℕ, ∑' α : Fin d →₀ ℕ, g_ν r α) < ⊤ := by
      have hg_eq : ∀ r : ℕ, (∑' α : Fin d →₀ ℕ, g_ν r α) ≤
          (((1 / 2 : ℝ≥0) : ℝ≥0∞)) ^ r := by
        intro r
        have hpull : (∑' α : Fin d →₀ ℕ, g_ν r α) =
            ((∑' α : Fin d →₀ ℕ, ((w_β α * amp_r ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) *
              ((d_max * inv_ρ₀ : ℝ≥0) : ℝ≥0∞)) ^ r := by
          calc
            (∑' α : Fin d →₀ ℕ, g_ν r α) =
                (∑' α : Fin d →₀ ℕ,
                  ((finsuppPowNN w_β r α * amp_r ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) *
                  (((d_max * inv_ρ₀ : ℝ≥0) : ℝ≥0∞) ^ r) := by
              simp only [g_ν, ENNReal.coe_mul, ENNReal.coe_pow]
              exact ENNReal.tsum_mul_right
            _ = (∑' α : Fin d →₀ ℕ, ((w_β α * amp_r ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) ^ r *
                  (((d_max * inv_ρ₀ : ℝ≥0) : ℝ≥0∞) ^ r) := by
              rw [ennreal_tsum_finsuppPowNN]
            _ = _ := (mul_pow _ _ r).symm
        rw [hpull]
        refine pow_le_pow_left' ?_ r
        calc
          (∑' α : Fin d →₀ ℕ, ((w_β α * amp_r ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) *
              ((d_max * inv_ρ₀ : ℝ≥0) : ℝ≥0∞) ≤
              ENNReal.ofReal (1 / 4) * ENNReal.ofReal 2 := mul_le_mul' hb_le hdρ_le
          _ = ENNReal.ofReal (1 / 2) := by
              rw [← ENNReal.ofReal_mul (by norm_num)]
              congr 1
              norm_num
          _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_coe_nnreal]
              congr 1
      calc
        (∑' r : ℕ, ∑' α : Fin d →₀ ℕ, g_ν r α) ≤
            ∑' r : ℕ, (((1 / 2 : ℝ≥0) ^ r : ℝ≥0) : ℝ≥0∞) := by
          refine ENNReal.summable.tsum_le_tsum (fun r => ?_) ENNReal.summable
          rw [ENNReal.coe_pow]
          exact hg_eq r
        _ = ((∑' r : ℕ, (1 / 2 : ℝ≥0) ^ r : ℝ≥0) : ℝ≥0∞) :=
            (ENNReal.coe_tsum summable_nnreal_half_pow).symm
        _ < ⊤ := ENNReal.coe_lt_top
    calc
      (∑' α : Fin d →₀ ℕ, (u_NN α : ℝ≥0∞)) ≤
          ∑' α : Fin d →₀ ℕ, ∑' r : ℕ, ∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α,
            f_κ p_anti.1 * g_ν r p_anti.2 :=
        ENNReal.summable.tsum_le_tsum hu_le_r ENNReal.summable
      _ = ∑' r : ℕ, ∑' α : Fin d →₀ ℕ, ∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α,
            f_κ p_anti.1 * g_ν r p_anti.2 := ENNReal.tsum_comm
      _ = ∑' r : ℕ, (∑' α : Fin d →₀ ℕ, f_κ α) * (∑' β : Fin d →₀ ℕ, g_ν r β) := by
        congr 1
        funext r
        exact ennreal_tsum_antidiagonal_mul f_κ (g_ν r)
      _ = (∑' α : Fin d →₀ ℕ, f_κ α) * ∑' r : ℕ, ∑' β : Fin d →₀ ℕ, g_ν r β :=
        ENNReal.tsum_mul_left
      _ < ⊤ := ENNReal.mul_lt_top hS_κ_lt hS_r_lt
  let e_fin : (Fin d → ℕ) ≃ (Fin d →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have hu_summable : Summable (fun μ : MixedFastIndex S =>
      (u_NN (Finsupp.equivFunOnFinite.symm μ) : ℝ)) :=
    (e_fin.summable_iff (f := fun α => (u_NN α : ℝ))).mpr
      (summable_real_of_ennreal_tsum_lt_top u_NN hu_lt_top)
  have hterm_ana : ∀ μ, AnalyticOnNhd ℂ (fun q =>
      mixedDetuningSubstitution S Arr χ.beta
        ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2) μ *
        fastMonomial (fastAmplitudes q.2) μ *
        (fastSlotAt g q.1.1 .shift trivial) ^ fastDampingSteps S input μ) U :=
    fun μ => (hsub_ana μ).mul (analyticOnNhd_fastMonomial_comp hamp_ana μ) |>.mul
      ((π_D.analyticOnNhd U).pow (fastDampingSteps S input μ))
  have hterm_bound : ∀ μ, ∀ q ∈ U,
      ‖mixedDetuningSubstitution S Arr χ.beta
          ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2) μ *
        fastMonomial (fastAmplitudes q.2) μ *
        (fastSlotAt g q.1.1 .shift trivial) ^ fastDampingSteps S input μ‖ ≤
      (u_NN (Finsupp.equivFunOnFinite.symm μ) : ℝ) := by
    intro μ q hqU
    let α₀ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
    let P_β : MvPolynomial (Fin d) ℂ :=
      finiteFastPolynomial (additiveFastDegree μ)
        (fun ν_idx => χ.beta ν_idx ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2))
    have hPβ_le : ∀ α : Fin d →₀ ℕ, ‖P_β.coeff α‖₊ ≤ w_β α := by
      intro α
      change ‖(finiteFastPolynomial (additiveFastDegree μ) _).coeff α‖₊ ≤ w_β α
      rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
      split_ifs with hdeg
      · by_cases hsupp : α ≠ 0 ∧ mixedChartImbalance S (⇑α) = 0
        · obtain ⟨hα0, himb⟩ := hsupp
          have hw_eq : (w_β α : ℝ) = χ.betaMajorant (⇑α) := by
            simp [w_β, hα0, himb]; rfl
          rw [← NNReal.coe_le_coe, coe_nnnorm, hw_eq]
          exact χ.beta_bound (⇑α) _ (hx0_dom q hqU)
        · have hzero : χ.beta (⇑α)
              ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2) = 0 := by
            apply χ.beta_support
            by_cases hα0 : α = 0
            · right; right; ext i; simp [hα0]
            · left; exact fun himb => hsupp ⟨hα0, himb⟩
          simp [hzero]
      · simp
    have hpow_coeff := nnnorm_coeff_pow_le_finsuppPowNN P_β w_β hPβ_le
    have hexp_sub : mixedDetuningSubstitution S Arr χ.beta
        ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2) μ =
        ∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α₀,
          ∑ r ∈ Finset.range (additiveFastDegree μ + 1),
            (iteratedDeriv r
              (fun z => Arr (fun i => p_anti.1 i)
                ((fastPoleRatio g (fastExtension D)).value q.1, z, q.2.2.2.2)) 0 /
              (r.factorial : ℂ)) * (P_β ^ r).coeff p_anti.2 :=
      mixedStateComposition_eq_sum_of_zero S _
        (χ.beta_support 0 _ (Or.inr (Or.inr rfl))) μ
    have hamp_le : ‖fastAmplitudes q.2‖ ≤ (amp_r : ℝ) := (hUW hqU).2.1.le
    have hmon_le : ‖fastMonomial (fastAmplitudes q.2) μ‖ ≤
        (amp_r : ℝ) ^ additiveFastDegree μ :=
      norm_fastMonomial_le_of_norm_le _ μ (NNReal.coe_nonneg amp_r) hamp_le
    have hDv_le : ‖(fastSlotAt g q.1.1 .shift trivial) ^ fastDampingSteps S input μ‖ ≤
        (d_max : ℝ) ^ fastDampingSteps S input μ := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hD_bound q hqU) _
    have hα₀_deg : (∑ i, α₀ i) = additiveFastDegree μ :=
      Finset.sum_congr rfl fun _ _ => rfl
    rw [norm_mul, norm_mul, hexp_sub]
    calc
      ‖∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α₀,
          ∑ r ∈ Finset.range (additiveFastDegree μ + 1),
            (iteratedDeriv r
              (fun z => Arr (fun i => p_anti.1 i)
                ((fastPoleRatio g (fastExtension D)).value q.1, z, q.2.2.2.2)) 0 /
              (r.factorial : ℂ)) * (P_β ^ r).coeff p_anti.2‖ *
          ‖fastMonomial (fastAmplitudes q.2) μ‖ *
          ‖(fastSlotAt g q.1.1 .shift trivial) ^ fastDampingSteps S input μ‖ ≤
        (∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α₀,
          ∑ r ∈ Finset.range (additiveFastDegree μ + 1),
            ‖iteratedDeriv r
              (fun z => Arr (fun i => p_anti.1 i)
                ((fastPoleRatio g (fastExtension D)).value q.1, z, q.2.2.2.2)) 0 /
              (r.factorial : ℂ)‖ * ‖(P_β ^ r).coeff p_anti.2‖) *
          (amp_r : ℝ) ^ additiveFastDegree μ *
          (d_max : ℝ) ^ fastDampingSteps S input μ := by
        have hsum_norm :
            ‖∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α₀,
              ∑ r ∈ Finset.range (additiveFastDegree μ + 1),
                (iteratedDeriv r
                  (fun z => Arr (fun i => p_anti.1 i)
                    ((fastPoleRatio g (fastExtension D)).value q.1, z, q.2.2.2.2)) 0 /
                  (r.factorial : ℂ)) * (P_β ^ r).coeff p_anti.2‖ ≤
            ∑ p_anti ∈ Finset.HasAntidiagonal.antidiagonal α₀,
              ∑ r ∈ Finset.range (additiveFastDegree μ + 1),
                ‖iteratedDeriv r
                  (fun z => Arr (fun i => p_anti.1 i)
                    ((fastPoleRatio g (fastExtension D)).value q.1, z, q.2.2.2.2)) 0 /
                  (r.factorial : ℂ)‖ * ‖(P_β ^ r).coeff p_anti.2‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p_anti _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
          rw [norm_mul]
        gcongr
      _ ≤ (u_NN α₀ : ℝ) := by
        simp only [u_NN, hα₀_deg, NNReal.coe_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun p_anti hp_anti => ?_
        have hp_add : p_anti.1 + p_anti.2 = α₀ :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp hp_anti
        have hdeg_split : additiveFastDegree μ = (∑ i, p_anti.1 i) + ∑ i, p_anti.2 i := by
          rw [← hα₀_deg, ← hp_add]
          simp [Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun r _ => ?_
        have hc_r := hcauchy q hqU (fun i => p_anti.1 i) r
        have hp_r : ‖(P_β ^ r).coeff p_anti.2‖ ≤ (finsuppPowNN w_β r p_anti.2 : ℝ) :=
          NNReal.coe_le_coe.mpr (hpow_coeff r p_anti.2)
        have hd_step : (finsuppPowNN w_β r p_anti.2 : ℝ) *
            (d_max : ℝ) ^ fastDampingSteps S input μ ≤
            (finsuppPowNN w_β r p_anti.2 : ℝ) * (d_max : ℝ) ^ r := by
          by_cases hpow0 : finsuppPowNN w_β r p_anti.2 = 0
          · simp [hpow0]
          · have hr_le_p2 : r ≤ fastDampingSteps S input (⇑p_anti.2) :=
              finsuppPowNN_le_dampingSteps S κ.damped input w_β hw_β_supp r p_anti.2 hpow0
            have hμ_eq_add : μ = (⇑p_anti.1) + (⇑p_anti.2) := by
              funext i
              change α₀ i = p_anti.1 i + p_anti.2 i
              rw [← hp_add, Finsupp.add_apply]
            have hr_le_μ : r ≤ fastDampingSteps S input μ := by
              rw [hμ_eq_add]
              exact (hr_le_p2.trans (Nat.le_add_left _ _)).trans
                (fastDampingSteps_superadd S κ.damped input _ _)
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (NNReal.coe_nonneg d_max) (min_le_left 1 (2 * ρ₀)) hr_le_μ)
              (NNReal.coe_nonneg _)
        have hΦ_amp_pos : 0 < Φ.amplitude := Φ.amplitude_positive
        calc
          ‖iteratedDeriv r
              (fun z => Arr (fun i => p_anti.1 i)
                ((fastPoleRatio g (fastExtension D)).value q.1, z, q.2.2.2.2)) 0 /
              (r.factorial : ℂ)‖ * ‖(P_β ^ r).coeff p_anti.2‖ *
              (amp_r : ℝ) ^ additiveFastDegree μ *
              (d_max : ℝ) ^ fastDampingSteps S input μ ≤
            (B_mero * (Φ.amplitude⁻¹) ^ (∑ i, p_anti.1 i) * (ρ₀⁻¹) ^ r) *
              (finsuppPowNN w_β r p_anti.2 : ℝ) *
              ((amp_r : ℝ) ^ (∑ i, p_anti.1 i) * (amp_r : ℝ) ^ (∑ i, p_anti.2 i)) *
              (d_max : ℝ) ^ fastDampingSteps S input μ := by
            rw [hdeg_split, pow_add]
            have hc_r' : ‖iteratedDeriv r
                (fun z => Arr (fun i => p_anti.1 i)
                  ((fastPoleRatio g (fastExtension D)).value q.1, z, q.2.2.2.2)) 0 /
                (r.factorial : ℂ)‖ ≤
                B_mero * (Φ.amplitude⁻¹) ^ (∑ i, p_anti.1 i) * (ρ₀⁻¹) ^ r := hc_r
            gcongr
          _ = (B_mero * (Φ.amplitude⁻¹) ^ (∑ i, p_anti.1 i) * (ρ₀⁻¹) ^ r *
                (amp_r : ℝ) ^ (∑ i, p_anti.1 i) * (amp_r : ℝ) ^ (∑ i, p_anti.2 i)) *
              ((finsuppPowNN w_β r p_anti.2 : ℝ) *
                (d_max : ℝ) ^ fastDampingSteps S input μ) := by ring
          _ ≤ (B_mero * (Φ.amplitude⁻¹) ^ (∑ i, p_anti.1 i) * (ρ₀⁻¹) ^ r *
                (amp_r : ℝ) ^ (∑ i, p_anti.1 i) * (amp_r : ℝ) ^ (∑ i, p_anti.2 i)) *
              ((finsuppPowNN w_β r p_anti.2 : ℝ) * (d_max : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left hd_step (by positivity)
          _ = (((B_NN * (amp_r * inv_amp) ^ (∑ i, p_anti.1 i)) *
                (finsuppPowNN w_β r p_anti.2 * amp_r ^ (∑ i, p_anti.2 i) *
                  (d_max * inv_ρ₀) ^ r) : ℝ≥0) : ℝ) := by
            have hB_NN : (B_NN : ℝ) = B_mero := rfl
            have hinv_amp : (inv_amp : ℝ) = Φ.amplitude⁻¹ := rfl
            have hinv_ρ₀ : (inv_ρ₀ : ℝ) = ρ₀⁻¹ := rfl
            simp only [NNReal.coe_mul, NNReal.coe_pow]
            rw [hB_NN, hinv_amp, hinv_ρ₀, mul_pow, mul_pow]
            ring
  refine ⟨?_, fun q hqU => hu_summable.of_norm_bounded (fun μ => hterm_bound μ q hqU)⟩
  unfold fastLayerEval
  exact analyticOnNhd_tsum_of_summable_bound hU_open hterm_ana hu_summable hterm_bound

set_option maxHeartbeats 1600000 in
private theorem analyticOnNhd_inputIntegralOnly {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ)
    {U : Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S)}
    (hU_open : IsOpen U) (hUW : U ⊆
      fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p) :
    let N₀ := fastCutoff κ.cutoff p
    let M₀ := fastFiberOrder ν
    let χ := Φ.chart N₀ M₀ (Nat.le_add_left 1 _) (le_max_right _ _)
    AnalyticOnNhd ℂ (fun q =>
      ∑' μ,
        (q.2.2.2.1 * ∫ s in (0 : ℝ)..1,
          mixedInputUnit χ.inputLog
            ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2)
            (q.2.2.2.1 * (s : ℂ)) μ) *
        fastMonomial (fastAmplitudes q.2) μ *
        (fastSlotAt g q.1.1 .shift trivial) ^ fastDampingSteps S true μ) U ∧
    (∀ q ∈ U, Summable (fun μ =>
      (q.2.2.2.1 * ∫ s in (0 : ℝ)..1,
        mixedInputUnit χ.inputLog
          ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2)
          (q.2.2.2.1 * (s : ℂ)) μ) *
      fastMonomial (fastAmplitudes q.2) μ *
      (fastSlotAt g q.1.1 .shift trivial) ^ fastDampingSteps S true μ)) := by
  intro N₀ M₀ χ
  let d := S.left.count + S.right.count
  let R_v : ℝ := 4 * Φ.stateRadius
  have hc_ana : AnalyticOnNhd ℂ (fun q => (fastPoleRatio g (fastExtension D)).value q.1) U :=
    (analyticOnNhd_poleRatio_on_wide g Φ κ ν p).mono hUW
  let π_pt :
      (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) →L[ℂ]
        MixedCoefficientPoint S :=
    ContinuousLinearMap.snd ℂ _ _
  let π_v :
      (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ _ _).comp
      ((ContinuousLinearMap.snd ℂ _ _).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp π_pt))
  let π_η :
      (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) →L[ℂ]
        ComplexSpace S.ordinaryDimension :=
    (ContinuousLinearMap.snd ℂ _ _).comp
      ((ContinuousLinearMap.snd ℂ _ _).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp π_pt))
  let π_D :
      (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (fastSlotEquiv g ⟨.shift, trivial⟩)).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.fst ℂ _ _))
  have hv_lt : ∀ q ∈ U, ‖π_v q‖ < R_v := by
    intro q hqU
    have h1 := (hUW hqU).2.2.1
    change ‖q.2.2.2.1‖ < 4 * Φ.stateRadius
    linarith [κ.state_le, Φ.state_positive]
  have hx0_dom : ∀ q ∈ U,
      ((fastPoleRatio g (fastExtension D)).value q.1, (0 : ℂ), q.2.2.2.2) ∈
        mixedFastChartDomain S N₀ M₀ (4 * Φ.parameterRadius) := by
    intro q hqU
    have hdom := ((hUW hqU).2.2.2.2.2.2.1 rfl).2.1
    refine ⟨hdom.1, hdom.2.1, hdom.2.2.1, ?_, hdom.2.2.2.2.1, hdom.2.2.2.2.2⟩
    linarith [hdom.2.2.2.1, κ.parameter_le, Φ.parameter_positive]
  have hx0_ana : AnalyticOnNhd ℂ
      (fun q => ((fastPoleRatio g (fastExtension D)).value q.1, (0 : ℂ), q.2.2.2.2)) U :=
    hc_ana.prod (analyticOnNhd_const.prod (π_η.analyticOnNhd U))
  have hamp_ana : ∀ i, AnalyticOnNhd ℂ (fun q => fastAmplitudes q.2 i) U :=
    analyticOnNhd_fastAmplitudes_coord U π_pt
  let H_arr (ν_idx : MixedFastIndex S) :
      ((((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          MixedCoefficientPoint S) × ℂ) → ℂ :=
    fun p_qw => χ.inputLog ν_idx
      (((fastPoleRatio g (fastExtension D)).value p_qw.1.1, (0 : ℂ), p_qw.1.2.2.2.2), p_qw.2)
  have hH_ana : ∀ ν_idx, AnalyticOnNhd ℂ (H_arr ν_idx) (U ×ˢ Metric.ball (0 : ℂ) R_v) := by
    intro ν_idx
    have hmap_ana : AnalyticOnNhd ℂ
        (fun p_qw : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
            MixedCoefficientPoint S) × ℂ =>
          (((fastPoleRatio g (fastExtension D)).value p_qw.1.1, (0 : ℂ), p_qw.1.2.2.2.2), p_qw.2))
        (U ×ˢ Metric.ball (0 : ℂ) R_v) :=
      (analyticOnNhd_comp_fst hx0_ana).prod (analyticOnNhd_snd_local _)
    exact (χ.input_analytic ν_idx).comp hmap_ana fun p_qw hp =>
      ⟨hx0_dom p_qw.1 hp.1, by simpa [Metric.mem_ball, dist_zero_right, R_v] using hp.2⟩
  have hUnit_ana : ∀ μ, AnalyticOnNhd ℂ
      (fun p_qw : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          MixedCoefficientPoint S) × ℂ =>
        mixedInputUnit χ.inputLog
          ((fastPoleRatio g (fastExtension D)).value p_qw.1.1, 0, p_qw.1.2.2.2.2) p_qw.2 μ)
      (U ×ˢ Metric.ball (0 : ℂ) R_v) :=
    fun μ => analyticOnNhd_mixedInputUnit_local S (fun p_qw => χ.input_zero _ p_qw.2) hH_ana μ
  have hInt_ana : ∀ μ, AnalyticOnNhd ℂ (fun q =>
      q.2.2.2.1 * ∫ s in (0 : ℝ)..1,
        mixedInputUnit χ.inputLog
          ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2)
          (q.2.2.2.1 * (s : ℂ)) μ) U :=
    fun μ => (π_v.analyticOnNhd U).mul
      (analyticOnNhd_scaled_integral_finDim hU_open π_v hv_lt (hUnit_ana μ))
  -- Construct q-independent summable majorant for the input integral series
  let v_max : ℝ≥0 := ⟨2 * κ.state, by positivity [κ.state_pos]⟩
  let amp4 : ℝ≥0 := ⟨4 * Φ.amplitude, by positivity [Φ.amplitude_positive]⟩
  let w_in : (Fin d →₀ ℕ) → ℝ≥0 := fun α =>
    ⟨χ.inputMajorant (⇑α), (χ.majorants_nonnegative (⇑α)).2⟩
  let u_in : (Fin d →₀ ℕ) → ℝ≥0 := fun α =>
    v_max * (∑ r ∈ Finset.range ((∑ i, α i) + 1), finsuppPowNN w_in r α) * amp4 ^ (∑ i, α i)
  have hu_in_lt_top : (∑' α : Fin d →₀ ℕ, (u_in α : ℝ≥0∞)) < ⊤ := by
    have hin_le : (∑' α : Fin d →₀ ℕ, ((w_in α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) ≤
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      have h16 : (∑' α : Fin d →₀ ℕ, ((w_in α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) ≤
          ENNReal.ofReal (1 / 16) := by
        refine ennreal_tsum_le_of_real_tsum_le
          (fun α => w_in α * amp4 ^ (∑ i, α i))
          (fun μ => χ.inputMajorant μ * (4 * Φ.amplitude) ^ additiveFastDegree μ)
          (fun μ => mul_nonneg (χ.majorants_nonnegative μ).2
            (pow_nonneg (by linarith [Φ.amplitude_positive]) _))
          χ.input_summable (fun α => ?_) χ.input_small.le
        change χ.inputMajorant (⇑α) * (4 * Φ.amplitude) ^ (∑ i, α i) ≤
          χ.inputMajorant (⇑α) * (4 * Φ.amplitude) ^ additiveFastDegree (⇑α)
        rfl
      calc
        (∑' α : Fin d →₀ ℕ, ((w_in α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) ≤
            ENNReal.ofReal (1 / 16) := h16
        _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal (by norm_num)
        _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_coe_nnreal]
            congr 1
    have hu_le_r : ∀ α : Fin d →₀ ℕ,
        (u_in α : ℝ≥0∞) ≤ (v_max : ℝ≥0∞) *
          ∑' r : ℕ, ((finsuppPowNN w_in r α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞) := by
      intro α
      have heq_u : u_in α = v_max * ∑ r ∈ Finset.range ((∑ i, α i) + 1),
          finsuppPowNN w_in r α * amp4 ^ (∑ i, α i) := by
        simp [u_in, Finset.sum_mul, mul_assoc]
      rw [heq_u, ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum]
      exact mul_le_mul_of_nonneg_left (ENNReal.sum_le_tsum _) zero_le
    have hS_r_lt : (∑' r : ℕ, ∑' α : Fin d →₀ ℕ,
        ((finsuppPowNN w_in r α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) < ⊤ := by
      calc
        (∑' r : ℕ, ∑' α : Fin d →₀ ℕ,
            ((finsuppPowNN w_in r α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) =
          ∑' r : ℕ, (∑' α : Fin d →₀ ℕ, ((w_in α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞)) ^ r := by
          congr 1
          funext r
          exact ennreal_tsum_finsuppPowNN w_in amp4 r
        _ ≤ ∑' r : ℕ, (((1 / 2 : ℝ≥0) ^ r : ℝ≥0) : ℝ≥0∞) := by
          refine ENNReal.summable.tsum_le_tsum (fun r => ?_) ENNReal.summable
          rw [ENNReal.coe_pow]
          exact pow_le_pow_left' hin_le r
        _ = ((∑' r : ℕ, (1 / 2 : ℝ≥0) ^ r : ℝ≥0) : ℝ≥0∞) :=
            (ENNReal.coe_tsum summable_nnreal_half_pow).symm
        _ < ⊤ := ENNReal.coe_lt_top
    calc
      (∑' α : Fin d →₀ ℕ, (u_in α : ℝ≥0∞)) ≤
          ∑' α : Fin d →₀ ℕ, (v_max : ℝ≥0∞) *
            ∑' r : ℕ, ((finsuppPowNN w_in r α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.summable.tsum_le_tsum hu_le_r ENNReal.summable
      _ = (v_max : ℝ≥0∞) * ∑' α : Fin d →₀ ℕ,
            ∑' r : ℕ, ((finsuppPowNN w_in r α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.tsum_mul_left
      _ = (v_max : ℝ≥0∞) * ∑' r : ℕ, ∑' α : Fin d →₀ ℕ,
            ((finsuppPowNN w_in r α * amp4 ^ (∑ i, α i) : ℝ≥0) : ℝ≥0∞) := by
        congr 1
        exact ENNReal.tsum_comm
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hS_r_lt
  let e_fin : (Fin d → ℕ) ≃ (Fin d →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have hu_in_summable : Summable (fun μ : MixedFastIndex S =>
      (u_in (Finsupp.equivFunOnFinite.symm μ) : ℝ)) :=
    (e_fin.summable_iff (f := fun α => (u_in α : ℝ))).mpr
      (summable_real_of_ennreal_tsum_lt_top u_in hu_in_lt_top)
  have hterm_ana : ∀ μ, AnalyticOnNhd ℂ (fun q =>
      (q.2.2.2.1 * ∫ s in (0 : ℝ)..1,
        mixedInputUnit χ.inputLog
          ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2)
          (q.2.2.2.1 * (s : ℂ)) μ) *
      fastMonomial (fastAmplitudes q.2) μ *
      (fastSlotAt g q.1.1 .shift trivial) ^ fastDampingSteps S true μ) U :=
    fun μ => (hInt_ana μ).mul (analyticOnNhd_fastMonomial_comp hamp_ana μ) |>.mul
      ((π_D.analyticOnNhd U).pow (fastDampingSteps S true μ))
  have hterm_bound : ∀ μ, ∀ q ∈ U,
      ‖(q.2.2.2.1 * ∫ s in (0 : ℝ)..1,
          mixedInputUnit χ.inputLog
            ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2)
            (q.2.2.2.1 * (s : ℂ)) μ) *
        fastMonomial (fastAmplitudes q.2) μ *
        (fastSlotAt g q.1.1 .shift trivial) ^ fastDampingSteps S true μ‖ ≤
      (u_in (Finsupp.equivFunOnFinite.symm μ) : ℝ) := by
    intro μ q hqU
    let α₀ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
    have hα₀_deg : (∑ i, α₀ i) = additiveFastDegree μ :=
      Finset.sum_congr rfl fun _ _ => rfl
    let C_μ : ℝ := ((∑ r ∈ Finset.range ((∑ i, α₀ i) + 1), finsuppPowNN w_in r α₀ : ℝ≥0) : ℝ)
    have hCμ_nonneg : 0 ≤ C_μ := NNReal.coe_nonneg _
    have hint_le : ‖∫ s in (0 : ℝ)..1,
        mixedInputUnit χ.inputLog
          ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2)
          (q.2.2.2.1 * (s : ℂ)) μ‖ ≤ C_μ := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := C_μ)
        (f := fun s => mixedInputUnit χ.inputLog
          ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2)
          (q.2.2.2.1 * (s : ℂ)) μ) ?_
      · simpa using h
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs_nonneg : 0 ≤ s := hs.1.le
      have hv_s : ‖q.2.2.2.1 * (s : ℂ)‖ < 4 * Φ.stateRadius := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs_nonneg]
        calc
          ‖q.2.2.2.1‖ * s ≤ ‖q.2.2.2.1‖ * 1 :=
            mul_le_mul_of_nonneg_left hs.2 (norm_nonneg _)
          _ = ‖π_v q‖ := by rw [mul_one]; rfl
          _ < 4 * Φ.stateRadius := hv_lt q hqU
      let x₀ := ((fastPoleRatio g (fastExtension D)).value q.1, (0 : ℂ), q.2.2.2.2)
      let P_s : MvPolynomial (Fin d) ℂ :=
        finiteFastPolynomial (additiveFastDegree μ)
          (fun ν_idx => χ.inputLog ν_idx (x₀, q.2.2.2.1 * (s : ℂ)))
      have hPs_le : ∀ α : Fin d →₀ ℕ, ‖P_s.coeff α‖₊ ≤ w_in α := by
        intro α
        change ‖(finiteFastPolynomial (additiveFastDegree μ) _).coeff α‖₊ ≤ w_in α
        rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
        split_ifs with hdeg
        · rw [← NNReal.coe_le_coe, coe_nnnorm]
          exact χ.input_bound (⇑α) x₀ (q.2.2.2.1 * (s : ℂ)) (hx0_dom q hqU) hv_s
        · simp
      have hpow_s := nnnorm_coeff_pow_le_finsuppPowNN P_s w_in hPs_le
      have hunit_eq : mixedInputUnit χ.inputLog x₀ (q.2.2.2.1 * (s : ℂ)) μ =
          ∑ r ∈ Finset.range (additiveFastDegree μ + 1),
            (iteratedDeriv r Complex.exp 0 / (r.factorial : ℂ)) * (P_s ^ r).coeff α₀ := by
        simp [mixedInputUnit, mixedCoefficientAnalytic, χ.input_zero, α₀, P_s,
          MvPolynomial.coeff_C_mul]; rfl
      rw [hunit_eq]
      calc
        ‖∑ r ∈ Finset.range (additiveFastDegree μ + 1),
            (iteratedDeriv r Complex.exp 0 / (r.factorial : ℂ)) * (P_s ^ r).coeff α₀‖ ≤
          ∑ r ∈ Finset.range (additiveFastDegree μ + 1),
            ‖iteratedDeriv r Complex.exp 0 / (r.factorial : ℂ)‖ * ‖(P_s ^ r).coeff α₀‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
          rw [norm_mul]
        _ ≤ ∑ r ∈ Finset.range (additiveFastDegree μ + 1),
            1 * (finsuppPowNN w_in r α₀ : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hexp_r := norm_iteratedDeriv_exp_zero_div_le_one r
          have hp_r : ‖(P_s ^ r).coeff α₀‖ ≤ (finsuppPowNN w_in r α₀ : ℝ) :=
            NNReal.coe_le_coe.mpr (hpow_s r α₀)
          gcongr
        _ = C_μ := by
          dsimp only [C_μ]
          rw [NNReal.coe_sum, hα₀_deg]
          simp
    have hv_le : ‖q.2.2.2.1‖ ≤ (v_max : ℝ) := (hUW hqU).2.2.1.le
    have hamp_le : ‖fastAmplitudes q.2‖ ≤ (amp4 : ℝ) := by
      change ‖fastAmplitudes q.2‖ ≤ 4 * Φ.amplitude
      linarith [(hUW hqU).2.1, κ.amplitude_le, Φ.amplitude_positive]
    have hmon_le : ‖fastMonomial (fastAmplitudes q.2) μ‖ ≤ (amp4 : ℝ) ^ additiveFastDegree μ :=
      norm_fastMonomial_le_of_norm_le _ μ (NNReal.coe_nonneg amp4) hamp_le
    have hD_le : ‖(fastSlotAt g q.1.1 .shift trivial) ^ fastDampingSteps S true μ‖ ≤ 1 := by
      rw [norm_pow]
      refine pow_le_one₀ (norm_nonneg _) ?_
      have h1 := (hUW hqU).2.2.2.2.1 (fastSlotEquiv g ⟨.shift, trivial⟩)
      change ‖q.1.1 (fastSlotEquiv g ⟨.shift, trivial⟩)‖ ≤ 1
      linarith [κ.slot_le]
    rw [norm_mul, norm_mul, norm_mul]
    calc
      ‖q.2.2.2.1‖ *
          ‖∫ s in (0 : ℝ)..1,
            mixedInputUnit χ.inputLog
              ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2)
              (q.2.2.2.1 * (s : ℂ)) μ‖ *
          ‖fastMonomial (fastAmplitudes q.2) μ‖ *
          ‖(fastSlotAt g q.1.1 .shift trivial) ^ fastDampingSteps S true μ‖ ≤
        (v_max : ℝ) * C_μ * (amp4 : ℝ) ^ additiveFastDegree μ * 1 := by
        gcongr
      _ = (u_in α₀ : ℝ) := by
        dsimp only [u_in, C_μ]
        rw [mul_one, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow, hα₀_deg]
  refine ⟨analyticOnNhd_tsum_of_summable_bound hU_open hterm_ana hu_in_summable hterm_bound,
    fun q hqU => hu_in_summable.of_norm_bounded (fun μ => hterm_bound μ q hqU)⟩

private theorem analyticOnNhd_inputDetuningLayerEval {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ)
    {U : Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S)}
    (hU_open : IsOpen U) (hUW : U ⊆
      fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
    (hU_nonempty : U.Nonempty)
    {ρ₀ ρ₁ τ B_c : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀₁ : ρ₀ < ρ₁)
    (hτ_pos : 0 < τ) (hBc_nonneg : 0 ≤ B_c)
    (hc_bound : ∀ q ∈ U, ‖(fastPoleRatio g (fastExtension D)).value q.1‖ ≤ B_c)
    (hD_bound : ∀ q ∈ U, ‖fastSlotAt g q.1.1 .shift trivial‖ ≤ min 1 (2 * ρ₀))
    (hdom_ball : ∀ q ∈ U, ∀ z ∈ Metric.ball (0 : ℂ) ρ₁,
      ((fastPoleRatio g (fastExtension D)).value q.1, z, q.2.2.2.2) ∈
        mixedFastChartDomain S (fastCutoff κ.cutoff p) (fastFiberOrder ν) (4 * Φ.parameterRadius) ∧
      mixedChartPoleMargin S (fastFiberOrder ν)
        ((fastPoleRatio g (fastExtension D)).value q.1, z, q.2.2.2.2) τ)
    {K_m : ℝ} {p_m : ℕ} (hKm_pos : 0 < K_m)
    (hconst_mero : ∀ x,
      x ∈ mixedFastChartDomain S (fastCutoff κ.cutoff p) (fastFiberOrder ν) (4 * Φ.parameterRadius) →
      mixedChartPoleMargin S (fastFiberOrder ν) x τ →
      let χ := Φ.chart (fastCutoff κ.cutoff p) (fastFiberOrder ν)
        (Nat.le_add_left 1 _) (le_max_right _ _)
      Summable (fun κ_idx => ‖χ.inputConstant κ_idx x‖ * Φ.amplitude ^ additiveFastDegree κ_idx) ∧
      (∑' κ_idx, ‖χ.inputConstant κ_idx x‖ * Φ.amplitude ^ additiveFastDegree κ_idx) ≤
        K_m * (1 + ‖x.1‖ + τ⁻¹) ^ p_m) :
    let N₀ := fastCutoff κ.cutoff p
    let M₀ := fastFiberOrder ν
    let χ := Φ.chart N₀ M₀ (Nat.le_add_left 1 _) (le_max_right _ _)
    AnalyticOnNhd ℂ (fun q =>
      fastLayerEval S true
        (fun μ => mixedInputDetuningSubstitution S χ.inputLog χ.inputConstant χ.beta
          ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2) q.2.2.2.1 μ)
        (fastAmplitudes q.2) (fastSlotAt g q.1.1 .shift trivial)) U := by
  intro N₀ M₀ χ
  have hρ₁_pos : 0 < ρ₁ := hρ₀_pos.trans hρ₀₁
  have hconst := analyticOnNhd_detuningLayerEval g Φ κ ν p true χ.inputConstant
    hU_open hUW hU_nonempty hρ₀_pos hρ₀₁ hτ_pos hBc_nonneg hc_bound hD_bound hdom_ball
    χ.constant_analytic hKm_pos hconst_mero
  have hint := analyticOnNhd_inputIntegralOnly g Φ κ ν p hU_open hUW
  refine AnalyticOnNhd.congr hU_open (hconst.1.add hint.1) fun q hqU => ?_
  let x₀ : MixedChartParameter S :=
    ((fastPoleRatio g (fastExtension D)).value q.1, (0 : ℂ), q.2.2.2.2)
  have hx0_dom : x₀ ∈ mixedFastChartDomain S N₀ M₀ (4 * Φ.parameterRadius) :=
    (hdom_ball q hqU 0 (Metric.mem_ball_self hρ₁_pos)).1
  have hcoord_eq : ∀ ν_idx, ∀ z ∈ Metric.ball (0 : ℂ) ρ₁,
      mixedInputCoordinate χ.inputLog χ.inputConstant (x₀.1, z, x₀.2.2) q.2.2.2.1 ν_idx =
        χ.inputConstant ν_idx (x₀.1, z, x₀.2.2) +
          (q.2.2.2.1 * ∫ s in (0 : ℝ)..1,
            mixedInputUnit χ.inputLog x₀ (q.2.2.2.1 * (s : ℂ)) ν_idx) := by
    intro ν_idx z hz
    unfold mixedInputCoordinate
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hv_s : ‖q.2.2.2.1 * (s : ℂ)‖ < 4 * Φ.stateRadius := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      have h1 := (hUW hqU).2.2.1
      calc
        ‖q.2.2.2.1‖ * s ≤ ‖q.2.2.2.1‖ * 1 :=
          mul_le_mul_of_nonneg_left hs.2 (norm_nonneg _)
        _ < 4 * Φ.stateRadius := by linarith [κ.state_le, Φ.state_positive]
    have hlog_eq : (fun κ_idx => χ.inputLog κ_idx ((x₀.1, z, x₀.2.2), q.2.2.2.1 * (s : ℂ))) =
        fun κ_idx => χ.inputLog κ_idx (x₀, q.2.2.2.1 * (s : ℂ)) := by
      funext κ_idx
      exact (χ.scalar_independent κ_idx x₀.1 z 0 x₀.2.2 (q.2.2.2.1 * (s : ℂ))
        (hdom_ball q hqU z hz).1 hx0_dom hv_s).2.1
    simp only [mixedInputUnit, hlog_eq]
  have hsub_split : ∀ μ,
      mixedInputDetuningSubstitution S χ.inputLog χ.inputConstant χ.beta x₀ q.2.2.2.1 μ =
        mixedDetuningSubstitution S χ.inputConstant χ.beta x₀ μ +
          (q.2.2.2.1 * ∫ s in (0 : ℝ)..1,
            mixedInputUnit χ.inputLog x₀ (q.2.2.2.1 * (s : ℂ)) μ) := by
    intro μ
    exact mixedStateComposition_add_const_of_open S
      (χ.beta_support 0 x₀ (Or.inr (Or.inr rfl))) Metric.isOpen_ball
      (Metric.mem_ball_self hρ₁_pos) hcoord_eq μ
  simp only [Pi.add_apply]
  symm
  unfold fastLayerEval
  have hterm_split :
      (fun μ => mixedInputDetuningSubstitution S χ.inputLog χ.inputConstant χ.beta
          ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2) q.2.2.2.1 μ *
        fastMonomial (fastAmplitudes q.2) μ *
        (fastSlotAt g q.1.1 .shift trivial) ^ fastDampingSteps S true μ) =
      fun μ =>
        (mixedDetuningSubstitution S χ.inputConstant χ.beta
            ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2) μ *
          fastMonomial (fastAmplitudes q.2) μ *
          (fastSlotAt g q.1.1 .shift trivial) ^ fastDampingSteps S true μ) +
        ((q.2.2.2.1 * ∫ s in (0 : ℝ)..1,
          mixedInputUnit χ.inputLog
            ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2) (q.2.2.2.1 * (s : ℂ)) μ) *
          fastMonomial (fastAmplitudes q.2) μ *
          (fastSlotAt g q.1.1 .shift trivial) ^ fastDampingSteps S true μ) := by
    funext μ
    change mixedInputDetuningSubstitution S χ.inputLog χ.inputConstant χ.beta x₀ q.2.2.2.1 μ *
        fastMonomial (fastAmplitudes q.2) μ *
        (fastSlotAt g q.1.1 .shift trivial) ^ fastDampingSteps S true μ = _
    rw [hsub_split μ]
    ring
  rw [hterm_split, (hconst.2 q hqU).tsum_add (hint.2 q hqU)]

end FastFalseHelpers

/-- On stage `false` the presentation values at a free coefficient point are holomorphic on the joint wide rooms: the
layer series of the cutoff charts converge normally there. Source: `08-mixed.tex:664–675,791–815,1007–1022`. -/
theorem fastBaseValueAt_false_analytic_joint {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ) :
    AnalyticOnNhd ℂ (fun q => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p q.1 q.2)
      (fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p) := by
  open scoped BigOperators Topology in
  classical
  let W_room :=
    fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p
  have hW_open : IsOpen W_room :=
    fastJointWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p
  by_cases hν : ∃ j : ℕ, (j : ℝ) = ν
  · let j₀ : ℕ := hν.choose
    have hj₀ : (j₀ : ℝ) = ν := hν.choose_spec
    let N₀ : ℕ := fastCutoff κ.cutoff p
    let M₀ : ℕ := fastFiberOrder ν
    have hN₀ : 1 ≤ N₀ := Nat.le_add_left 1 _
    have hM₀ : 1 ≤ M₀ := le_max_right _ _
    let χ := Φ.chart N₀ M₀ hN₀ hM₀
    by_cases hj₀_zero : j₀ = 0
    · have hgraph := analyticOnNhd_graphLayerEval g Φ κ ν p
      refine AnalyticOnNhd.congr hW_open hgraph fun q _ => ?_
      simp [fastBaseValueAt, hν, fastChargeTerm, j₀, hj₀_zero]
    · have hj₀_ge_1 : 1 ≤ j₀ := Nat.one_le_iff_ne_zero.mpr hj₀_zero
      have hj₀_le_M₀ : j₀ ≤ M₀ := by
        unfold M₀ fastFiberOrder
        refine le_max_of_le_left ?_
        rw [← hj₀, Nat.ceil_natCast]
      obtain ⟨K_m, p_m, hKm_pos, hmero_all⟩ := Φ.meromorphic_bounds M₀ hM₀
      have hc_wide : AnalyticOnNhd ℂ
          (fun q => (fastPoleRatio g (fastExtension D)).value q.1) W_room :=
        analyticOnNhd_poleRatio_on_wide g Φ κ ν p
      let π_D :
          (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
            MixedCoefficientPoint S) →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj (fastSlotEquiv g ⟨.shift, trivial⟩)).comp
          ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.fst ℂ _ _))
      let π_q :
          (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
            MixedCoefficientPoint S) →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj (fastSlotEquiv g ⟨.charge, trivial⟩)).comp
          ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.fst ℂ _ _))
      intro q₀ hq₀W
      let c₀ : ℂ := (fastPoleRatio g (fastExtension D)).value q₀.1
      let D₀ : ℂ := fastSlotAt g q₀.1.1 .shift trivial
      have hD₀_lt : ‖D₀‖ < 1 / 2 := by
        have h1 := hq₀W.2.2.2.2.1 (fastSlotEquiv g ⟨.shift, trivial⟩)
        change ‖q₀.1.1 (fastSlotEquiv g ⟨.shift, trivial⟩)‖ < 1 / 2
        linarith [κ.slot_le]
      have hpole₀ : ∀ z : ℂ, ‖z‖ ≤ ‖D₀‖ → mixedChartPoleFree S M₀ c₀ z :=
        (hq₀W.2.2.2.2.2.2.1 rfl).2.2
      obtain ⟨d₁, hd₁_gt, hd₁_le, hd₁_gap⟩ :=
        exists_pole_gap_at_point M₀ hM₀ c₀ D₀ hD₀_lt hpole₀
      let ρ₀ : ℝ := (‖D₀‖ + d₁) / 2
      have hD₀_nonneg : 0 ≤ ‖D₀‖ := norm_nonneg D₀
      have hρ₀_pos : 0 < ρ₀ := by dsimp [ρ₀]; linarith
      have hD₀_lt_ρ₀ : ‖D₀‖ < ρ₀ := by dsimp [ρ₀]; linarith
      let σ : ℝ := (d₁ - ‖D₀‖) / 8
      have hσ_pos : 0 < σ := by dsimp [σ]; linarith
      let ρ₁ : ℝ := ρ₀ + σ
      have hρ₀₁ : ρ₀ < ρ₁ := by dsimp [ρ₁]; linarith
      have hρ₁_lt_1 : ρ₁ < 1 := by dsimp [ρ₁, ρ₀, σ]; linarith
      let τ : ℝ := min 1 (2 * σ)
      have hτ_pos : 0 < τ := lt_min zero_lt_one (by linarith)
      have hτ_le_1 : τ ≤ 1 := min_le_left _ _
      have hτ_le_2σ : τ ≤ 2 * σ := min_le_right _ _
      let B_c : ℝ := ‖c₀‖ + σ
      have hBc_nonneg : 0 ≤ B_c := by dsimp [B_c]; linarith [norm_nonneg c₀]
      let U : Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          MixedCoefficientPoint S) :=
        {q | q ∈ W_room ∧ ‖(fastPoleRatio g (fastExtension D)).value q.1 - c₀‖ < σ ∧
          ‖fastSlotAt g q.1.1 .shift trivial‖ < 2 * ρ₀}
      have hUW : U ⊆ W_room := fun _ hq => hq.1
      have hq₀U : q₀ ∈ U := by
        refine ⟨hq₀W, ?_, ?_⟩
        · change ‖c₀ - c₀‖ < σ
          simp [hσ_pos]
        · change ‖D₀‖ < 2 * ρ₀
          linarith
      have hU_open : IsOpen U := by
        rw [isOpen_iff_mem_nhds]
        intro q hqU
        have h1 : W_room ∈ 𝓝 q := hW_open.mem_nhds hqU.1
        have h2 : {q' | ‖(fastPoleRatio g (fastExtension D)).value q'.1 - c₀‖ < σ} ∈ 𝓝 q :=
          (((hc_wide q hqU.1).continuousAt.sub continuousAt_const).norm).preimage_mem_nhds
            (isOpen_Iio.mem_nhds hqU.2.1)
        have h3 : {q' | ‖fastSlotAt g q'.1.1 .shift trivial‖ < 2 * ρ₀} ∈ 𝓝 q :=
          (π_D.continuous.continuousAt.norm).preimage_mem_nhds
            (isOpen_Iio.mem_nhds hqU.2.2)
        exact Filter.inter_mem h1 (Filter.inter_mem h2 h3)
      have hc_bound : ∀ q ∈ U, ‖(fastPoleRatio g (fastExtension D)).value q.1‖ ≤ B_c := by
        intro q hqU
        have htri := norm_add_le ((fastPoleRatio g (fastExtension D)).value q.1 - c₀) c₀
        rw [sub_add_cancel] at htri
        linarith [hqU.2.1]
      have hD_bound : ∀ q ∈ U, ‖fastSlotAt g q.1.1 .shift trivial‖ ≤ min 1 (2 * ρ₀) := by
        intro q hqU
        refine le_min ?_ hqU.2.2.le
        have h1 := hqU.1.2.2.2.2.1 (fastSlotEquiv g ⟨.shift, trivial⟩)
        change ‖q.1.1 (fastSlotEquiv g ⟨.shift, trivial⟩)‖ ≤ 1
        linarith [κ.slot_le]
      have hdom_ball : ∀ q ∈ U, ∀ z ∈ Metric.ball (0 : ℂ) ρ₁,
          ((fastPoleRatio g (fastExtension D)).value q.1, z, q.2.2.2.2) ∈
            mixedFastChartDomain S N₀ M₀ (4 * Φ.parameterRadius) ∧
          mixedChartPoleMargin S M₀
            ((fastPoleRatio g (fastExtension D)).value q.1, z, q.2.2.2.2) τ := by
        intro q hqU z hz_ball
        have hz_lt : ‖z‖ < ρ₁ := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
        have hmar : mixedChartPoleMargin S M₀
            ((fastPoleRatio g (fastExtension D)).value q.1, z, q.2.2.2.2) τ := by
          intro μ l hl hlM
          have hl_ge_1 : (1 : ℝ) ≤ ‖(l : ℂ)‖ := by
            rw [Complex.norm_intCast]
            have : (1 : ℤ) ≤ |l| := Int.one_le_abs hl
            exact_mod_cast this
          have hl_ne_0 : (l : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hl
          let c_q : ℂ := (fastPoleRatio g (fastExtension D)).value q.1
          let p_pole : ℂ := c₀ + (mixedChartImbalance S μ : ℂ) / (l : ℂ)
          have hfact : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c_q - z) =
              (l : ℂ) * (p_pole + ((c_q - c₀) - z)) := by
            dsimp [p_pole]
            calc
              (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c_q - z) =
                  (l : ℂ) * ((mixedChartImbalance S μ : ℂ) / (l : ℂ)) + (l : ℂ) * (c_q - z) := by
                rw [mul_div_cancel₀ _ hl_ne_0]
              _ = (l : ℂ) * ((c₀ + (mixedChartImbalance S μ : ℂ) / (l : ℂ)) + ((c_q - c₀) - z)) := by
                ring
          have hdiff_lt : ‖(c_q - c₀) - z‖ < σ + ρ₁ :=
            (norm_sub_le _ _).trans_lt (add_lt_add hqU.2.1 hz_lt)
          have hpole_ge : d₁ ≤ ‖p_pole‖ := hd₁_gap μ l hl hlM
          have hrev : ‖p_pole‖ ≤ ‖p_pole + ((c_q - c₀) - z)‖ + ‖(c_q - c₀) - z‖ := by
            have := norm_sub_le (p_pole + ((c_q - c₀) - z)) ((c_q - c₀) - z)
            simpa [add_sub_cancel_right] using this
          have hshift_ge : τ ≤ ‖p_pole + ((c_q - c₀) - z)‖ := by
            have hgap_eq : d₁ - (σ + ρ₁) = 2 * σ := by
              dsimp [σ, ρ₁, ρ₀]
              ring
            linarith
          change τ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c_q - z)‖
          rw [hfact, norm_mul]
          calc
            τ = 1 * τ := (one_mul τ).symm
            _ ≤ ‖(l : ℂ)‖ * ‖p_pole + ((c_q - c₀) - z)‖ := by
              gcongr
        refine ⟨?_, hmar⟩
        have hdom0 := (hqU.1.2.2.2.2.2.2.1 rfl).2.1
        refine ⟨hdom0.1, hdom0.2.1, hz_lt.trans hρ₁_lt_1, ?_, ?_, hdom0.2.2.2.2.2⟩
        · linarith [hdom0.2.2.2.1, κ.parameter_le, Φ.parameter_positive]
        · intro μ l hl hlM
          exact norm_pos_iff.mp (hτ_pos.trans_le (hmar μ l hl hlM))
      have hβ_q := analyticOnNhd_betaQuotient_on_open g Φ κ ν p hU_open hUW ⟨q₀, hq₀U⟩
      have hfiber := (analyticOnNhd_detuningLayerEval g Φ κ ν p false (χ.fiber j₀)
        hU_open hUW ⟨q₀, hq₀U⟩ hρ₀_pos hρ₀₁ hτ_pos hBc_nonneg
        hc_bound hD_bound hdom_ball (χ.fiber_analytic j₀ hj₀_ge_1 hj₀_le_M₀) hKm_pos
        (fun x hx hmar =>
          (hmero_all N₀ hN₀ x τ hx hτ_pos hτ_le_1 hmar).2.2 j₀ hj₀_ge_1 hj₀_le_M₀)).1
      have hinput := analyticOnNhd_inputDetuningLayerEval g Φ κ ν p
        hU_open hUW ⟨q₀, hq₀U⟩ hρ₀_pos hρ₀₁ hτ_pos hBc_nonneg
        hc_bound hD_bound hdom_ball hKm_pos
        (fun x hx hmar =>
          ⟨(hmero_all N₀ hN₀ x τ hx hτ_pos hτ_le_1 hmar).1,
            (hmero_all N₀ hN₀ x τ hx hτ_pos hτ_le_1 hmar).2.1⟩)
      have hLD_ana : AnalyticOnNhd ℂ (fun q => fastLDValue g q.1.1) U := by
        unfold fastLDValue
        refine Finset.analyticOnNhd_fun_sum Finset.univ fun s _ => ?_
        let π_s :
            (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
              MixedCoefficientPoint S) →L[ℂ] ℂ :=
          (ContinuousLinearMap.proj (fastSlotEquiv g s)).comp
            ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.fst ℂ _ _))
        exact analyticOnNhd_const.mul (π_s.analyticOnNhd U)
      have hprod_ana : AnalyticOnNhd ℂ (fun q =>
          fastSlotAt g q.1.1 .charge trivial *
            Complex.exp ((j₀ : ℂ) *
              fastBetaQuotient S
                (fun μ => χ.beta μ ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2))
                (fastAmplitudes q.2) (fastSlotAt g q.1.1 .shift trivial) *
              fastLDValue g q.1.1) *
            fastLayerEval S false
              (fun μ => mixedDetuningSubstitution S (χ.fiber j₀) χ.beta
                ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2) μ)
              (fastAmplitudes q.2) (fastSlotAt g q.1.1 .shift trivial) *
            fastLayerEval S true
              (fun μ => mixedInputDetuningSubstitution S χ.inputLog χ.inputConstant χ.beta
                ((fastPoleRatio g (fastExtension D)).value q.1, 0, q.2.2.2.2) q.2.2.2.1 μ)
              (fastAmplitudes q.2) (fastSlotAt g q.1.1 .shift trivial) ^ j₀) U :=
        (π_q.analyticOnNhd U).mul
          ((analyticOnNhd_const.mul hβ_q |>.mul hLD_ana).cexp) |>.mul
          hfiber |>.mul (hinput.pow j₀)
      have hval_U : AnalyticOnNhd ℂ
          (fun q => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p q.1 q.2) U := by
        refine AnalyticOnNhd.congr hU_open hprod_ana fun q _ => ?_
        simp [fastBaseValueAt, hν, fastChargeTerm, j₀, hj₀_zero, N₀, M₀, χ]
      exact hval_U q₀ hq₀U
  · have heq : (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          MixedCoefficientPoint S =>
        fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p q.1 q.2) =
        fun _ => 0 := by
      funext q
      simp [fastBaseValueAt, hν]
    rw [heq]
    exact analyticOnNhd_const

end Hilbert16.MixedLayers
