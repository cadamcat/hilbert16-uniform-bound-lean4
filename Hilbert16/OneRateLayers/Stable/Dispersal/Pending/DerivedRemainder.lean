import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.DerivedRemainder
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The charge description of an ambient derivative of the passage

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

section StableDerivedRemainderAux

open Metric

private def stableBoxScale (r : ℕ) : ℝ := ((r : ℝ) + 2) / ((r : ℝ) + 1)

private theorem stableBoxScale_zero : stableBoxScale 0 = 2 := by
  unfold stableBoxScale
  norm_num

private theorem one_le_stableBoxScale (r : ℕ) : 1 ≤ stableBoxScale r := by
  unfold stableBoxScale
  have h : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  rw [le_div_iff₀ h]
  linarith

private theorem stableBoxScale_succ_lt (m : ℕ) :
    stableBoxScale (m + 1) < stableBoxScale m := by
  unfold stableBoxScale
  push_cast
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hden : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
  have hnum : (m : ℝ) + 1 + 2 = (m : ℝ) + 3 := by ring
  rw [hden, hnum, div_lt_div_iff₀ h2 h1]
  nlinarith

private theorem stableBoundedBox_scale_mono (S : StableSpec)
    {σ σ' inputRadius parameterRadius : ℝ}
    (hσ : σ' ≤ σ) (hI : 0 ≤ inputRadius) (hP : 0 ≤ parameterRadius) :
    stableBoundedBox S (σ' * inputRadius) (σ' * parameterRadius) ⊆
      stableBoundedBox S (σ * inputRadius) (σ * parameterRadius) := by
  intro w hw
  exact ⟨lt_of_lt_of_le hw.1 (mul_le_mul_of_nonneg_right hσ hI),
    lt_of_lt_of_le hw.2 (mul_le_mul_of_nonneg_right hσ hP)⟩

private theorem stableBoundedBox_shrink_subset (S : StableSpec) {r₁ r₂ p₁ p₂ : ℝ}
    (hr : r₁ ≤ r₂) (hp : p₁ ≤ p₂) :
    stableBoundedBox S r₁ p₁ ⊆ stableBoundedBox S r₂ p₂ := by
  intro w hw
  exact ⟨lt_of_lt_of_le hw.1 hr, lt_of_lt_of_le hw.2 hp⟩

private theorem norm_stableFst_sub_le {S : StableSpec} (y w : StableBoundedPoint S) :
    ‖y.1 - w.1‖ ≤ ‖y - w‖ := by
  simpa using norm_fst_le (y - w)

private theorem norm_stableSnd_sub_le {S : StableSpec} (y w : StableBoundedPoint S) :
    ‖y.2 - w.2‖ ≤ ‖y - w‖ := by
  simpa using norm_snd_le (y - w)

/-- A closed ball of radius the scale gap stays inside the larger open box. -/
private theorem closedBall_subset_stableBoundedBox {S : StableSpec}
    {σ σ' inputRadius parameterRadius : ℝ}
    (hσ : σ' < σ) (hI : 0 < inputRadius) (hP : 0 < parameterRadius)
    {w : StableBoundedPoint S}
    (hw : w ∈ stableBoundedBox S (σ' * inputRadius) (σ' * parameterRadius)) :
    closedBall w ((σ - σ') * min inputRadius parameterRadius) ⊆
      stableBoundedBox S (σ * inputRadius) (σ * parameterRadius) := by
  intro y hy
  have hgap : 0 ≤ σ - σ' := sub_nonneg.mpr hσ.le
  set ρ := min inputRadius parameterRadius
  set δ := (σ - σ') * ρ
  have hyδ : ‖y - w‖ ≤ δ := by simpa [δ, ρ, mem_closedBall, dist_eq_norm] using hy
  have hδI : δ ≤ (σ - σ') * inputRadius :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) hgap
  have hδP : δ ≤ (σ - σ') * parameterRadius :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hgap
  have hsumI : σ' * inputRadius + δ ≤ σ * inputRadius := by
    calc σ' * inputRadius + δ ≤ σ' * inputRadius + (σ - σ') * inputRadius :=
          add_le_add_right hδI _
      _ = σ * inputRadius := by ring
  have hsumP : σ' * parameterRadius + δ ≤ σ * parameterRadius := by
    calc σ' * parameterRadius + δ
        ≤ σ' * parameterRadius + (σ - σ') * parameterRadius := add_le_add_right hδP _
      _ = σ * parameterRadius := by ring
  refine ⟨?_, ?_⟩
  · have hy1 : y.1 = w.1 + (y.1 - w.1) := by rw [add_comm, sub_add_cancel]
    calc ‖y.1‖ = ‖w.1 + (y.1 - w.1)‖ := congrArg norm hy1
      _ ≤ ‖w.1‖ + ‖y.1 - w.1‖ := norm_add_le _ _
      _ < σ' * inputRadius + δ :=
        add_lt_add_of_lt_of_le hw.1 ((norm_stableFst_sub_le y w).trans hyδ)
      _ ≤ σ * inputRadius := hsumI
  · have hsplit : y.2 - complexify S.parameterCenter =
        (w.2 - complexify S.parameterCenter) + (y.2 - w.2) := by ring
    calc ‖y.2 - complexify S.parameterCenter‖
        ≤ ‖w.2 - complexify S.parameterCenter‖ + ‖y.2 - w.2‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ < σ' * parameterRadius + δ :=
        add_lt_add_of_lt_of_le hw.2 ((norm_stableSnd_sub_le y w).trans hyδ)
      _ ≤ σ * parameterRadius := hsumP

/-- Shifting a point of a box by at most half the margin keeps it in the half-shrunk box. -/
private theorem stableBoundedBox_shift {S : StableSpec} {I P μ : ℝ}
    {w w' : StableBoundedPoint S}
    (hw : w ∈ stableBoundedBox S (I - μ) (P - μ)) (hd : ‖w' - w‖ ≤ μ / 2) :
    w' ∈ stableBoundedBox S (I - μ / 2) (P - μ / 2) := by
  obtain ⟨h1, h2⟩ := hw
  have hL := norm_stableFst_sub_le w' w
  have hP := norm_stableSnd_sub_le w' w
  refine ⟨?_, ?_⟩
  · have e : ‖w'.1‖ ≤ ‖w.1‖ + ‖w'.1 - w.1‖ := by
      calc ‖w'.1‖ = ‖w.1 + (w'.1 - w.1)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    linarith
  · have e : ‖w'.2 - complexify S.parameterCenter‖ ≤
        ‖w.2 - complexify S.parameterCenter‖ + ‖w'.2 - w.2‖ := by
      calc ‖w'.2 - complexify S.parameterCenter‖
          = ‖(w.2 - complexify S.parameterCenter) + (w'.2 - w.2)‖ := by
            congr 1; ring
        _ ≤ _ := norm_add_le _ _
    linarith

private theorem stableRem_deriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {y v : E} (hf : DifferentiableAt ℂ f y) :
    deriv (fun ζ : ℂ => f (y + ζ • v)) 0 = fderiv ℂ f y v := by
  let L : ℂ → E := fun ζ => y + ζ • v
  have hL : HasDerivAt L v 0 := by
    dsimp [L]
    simpa [add_comm] using ((hasDerivAt_id (0 : ℂ)).smul_const v).add_const y
  have hF : HasFDerivAt f (fderiv ℂ f y) (L 0) := by
    simpa [L] using hf.hasFDerivAt
  have hcomp := HasFDerivAt.comp (x := (0 : ℂ)) hF hL.hasFDerivAt
  calc
    deriv (fun ζ : ℂ => f (y + ζ • v)) 0 = deriv (f ∘ L) 0 := rfl
    _ = fderiv ℂ f y v := by
      rw [hcomp.hasDerivAt.deriv]
      simp

/-- Cauchy estimate for the Fréchet derivative of a holomorphic function on a complex normed space,
along a fixed vector, from a bound on a closed ball. -/
private theorem stableRem_norm_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {w : E} {δ M : ℝ} (hδ : 0 < δ)
    (hf : ∀ y ∈ closedBall w δ, AnalyticAt ℂ f y)
    (hM : ∀ y ∈ closedBall w δ, ‖f y‖ ≤ M) (v : E) :
    ‖fderiv ℂ f w v‖ ≤ M * ‖v‖ / δ := by
  by_cases hv : v = 0
  · rw [hv, ContinuousLinearMap.map_zero, norm_zero, norm_zero, mul_zero, zero_div]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let ρ : ℝ := δ / ‖v‖
    have hρ : 0 < ρ := div_pos hδ hvn
    let L : ℂ → E := fun ζ => w + ζ • v
    let g : ℂ → ℂ := fun ζ => f (L ζ)
    have hmaps : MapsTo L (closedBall (0 : ℂ) ρ) (closedBall w δ) := by
      intro ζ hζ
      have hζn : ‖ζ‖ ≤ ρ := by simp [mem_closedBall, dist_eq_norm] at hζ; exact hζ
      rw [mem_closedBall, dist_eq_norm, show L ζ - w = ζ • v by simp [L], norm_smul]
      exact (mul_le_mul_of_nonneg_right hζn (norm_nonneg _)).trans_eq
        (by simp [ρ]; exact div_mul_cancel₀ δ hvn.ne')
    have hLdiff : Differentiable ℂ L := by
      simpa [L, add_comm] using (differentiable_id.smul_const v).add_const w
    have hmapsU : MapsTo L (closure (ball (0 : ℂ) ρ)) (closedBall w δ) := by
      intro ζ hζ
      rw [closure_ball _ hρ.ne'] at hζ
      exact hmaps hζ
    have hcomp : DifferentiableOn ℂ (f ∘ L) (closure (ball (0 : ℂ) ρ)) := by
      intro ζ hζ
      exact ((hf (L ζ) (hmapsU hζ)).differentiableAt.comp ζ (hLdiff ζ)).differentiableWithinAt
    have hd : DiffContOnCl ℂ g (ball (0 : ℂ) ρ) := by
      change DiffContOnCl ℂ (f ∘ L) (ball (0 : ℂ) ρ)
      exact hcomp.diffContOnCl
    have hsphere : ∀ ζ ∈ sphere (0 : ℂ) ρ, ‖g ζ‖ ≤ M := by
      intro ζ hζ
      exact hM (L ζ) (hmaps (sphere_subset_closedBall hζ))
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hd hsphere
    have hwU : w ∈ closedBall w δ := mem_closedBall_self hδ.le
    have hderiv : deriv g 0 = fderiv ℂ f w v :=
      stableRem_deriv_line ((hf w hwU).differentiableAt)
    calc
      ‖fderiv ℂ f w v‖ = ‖deriv g 0‖ := by rw [hderiv]
      _ ≤ M / ρ := hcauchy
      _ = M * ‖v‖ / δ := by
        simp only [ρ]
        field_simp

private theorem stableRem_gevrey_update {G C : ℝ} {j : ℕ} (hG : 1 ≤ G) (hC : 0 ≤ C) :
    C * (G ^ (j + 1) * (j.factorial : ℝ)) ≤
      (G * (1 + C)) ^ (j + 1) * (j.factorial : ℝ) := by
  have hbase : (1 : ℝ) ≤ 1 + C := by linarith
  have hpow : 1 + C ≤ (1 + C) ^ (j + 1) := by
    simpa using pow_le_pow_right₀ hbase (Nat.le_add_left 1 j)
  have hG0 : 0 ≤ G ^ (j + 1) := pow_nonneg (by linarith) _
  have hf0 : 0 ≤ (j.factorial : ℝ) := by positivity
  calc C * (G ^ (j + 1) * (j.factorial : ℝ))
      = (C * G ^ (j + 1)) * (j.factorial : ℝ) := by ring
    _ ≤ ((1 + C) * G ^ (j + 1)) * (j.factorial : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hf0
        exact mul_le_mul_of_nonneg_right (by linarith : C ≤ 1 + C) hG0
    _ ≤ ((1 + C) ^ (j + 1) * G ^ (j + 1)) * (j.factorial : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hf0
        exact mul_le_mul_of_nonneg_right hpow hG0
    _ = (G ^ (j + 1) * (1 + C) ^ (j + 1)) * (j.factorial : ℝ) := by
        rw [mul_comm ((1 + C) ^ (j + 1)) (G ^ (j + 1))]
    _ = (G * (1 + C)) ^ (j + 1) * (j.factorial : ℝ) := by
        rw [← mul_pow]

private def stableChargeGevrey {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) : ℕ → ℝ
  | 0 => max 1 (X.gevrey 0).choose
  | n + 1 => max (stableChargeGevrey X n) (X.gevrey (n + 1)).choose

private theorem one_le_stableChargeGevrey {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) (n : ℕ) : 1 ≤ stableChargeGevrey X n := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih => exact ih.trans (le_max_left _ _)

private theorem gevrey_choose_le_stableChargeGevrey {S : StableSpec}
    {N : StableFormalNormalization S} {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) (k n : ℕ) (hk : k ≤ n) :
    (X.gevrey k).choose ≤ stableChargeGevrey X n := by
  induction n generalizing k with
  | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero hk
      exact le_max_right _ _
  | succ n ih =>
      rcases lt_or_eq_of_le hk with hk' | rfl
      · exact (ih k (Nat.lt_succ_iff.mp hk')).trans (le_max_left _ _)
      · exact le_max_right _ _

private theorem analyticOnNhd_stableChargeDerivative {S : StableSpec}
    {c : ℕ → ℕ → StableBoundedPoint S → ℂ} {U : Set (StableBoundedPoint S)}
    (hU : IsOpen U) (hc : ∀ k j, AnalyticOnNhd ℂ (c k j) U)
    (v : StableArguments S.ordinaryDimension) (k j : ℕ) :
    AnalyticOnNhd ℂ (stableChargeDerivative v c k j) U := by
  let dir : StableBoundedPoint S := stableBoundedDirection v
  have hderiv : AnalyticOnNhd ℂ (fun w => fderiv ℂ (c k j) w dir) U :=
    (ContinuousLinearMap.apply ℂ ℂ dir).comp_analyticOnNhd ((hc k j).fderiv_of_isOpen hU)
  change AnalyticOnNhd ℂ (fun w => (v.1 : ℂ) * (-(k : ℂ) * c k j w +
      (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) w)) +
      fderiv ℂ (c k j) w dir) U
  refine ((analyticOnNhd_const.mul ?_).add hderiv)
  by_cases hj : j = 0
  · subst hj
    refine AnalyticOnNhd.congr hU ((analyticOnNhd_const (v := -(k : ℂ))).mul (hc k 0)) ?_
    intro w _
    simp
  · simp only [ite_eq_right hj]
    exact (analyticOnNhd_const.mul (hc k j)).add
      (analyticOnNhd_const.mul (hc k (j - 1)))

/-- The complex jet of a stable ambient word is holomorphic on the outer sector. -/
private theorem analyticAt_stableJet {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    {a : ℕ} {K : ScalarKernel a} (C : StableCertificate K S) (word : List (Fin a))
    (p : ℂ × StableBoundedPoint S)
    (hp : p ∈ clockSector Φ.outerThreshold Φ.outerSlope ×ˢ
      stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) :
    AnalyticAt ℂ (fun z => stableComplexJet Φ C word z) p := by
  induction word with
  | nil =>
      change AnalyticAt ℂ (Function.uncurry Φ.output) p
      exact Φ.outer_analytic p hp
  | cons j rest ih =>
      have hderiv : AnalyticAt ℂ (fderiv ℂ (fun z => stableComplexJet Φ C rest z)) p :=
        ih.fderiv
      have hOn : AnalyticOnNhd ℂ (fderiv ℂ (fun z => stableComplexJet Φ C rest z))
          ({p} : Set (ℂ × StableBoundedPoint S)) := by
        intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        exact hderiv
      let evalCLM : ((ℂ × StableBoundedPoint S) →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ (stableDirection (C.layout (Pi.single j 1)))
      have hEval := evalCLM.comp_analyticOnNhd hOn
      change AnalyticAt ℂ (fun z => stableComplexJet Φ C (j :: rest) z) p
      have hEvalAt := hEval p (Set.mem_singleton p)
      have hEvalEq : (evalCLM ∘ fderiv ℂ (fun z => stableComplexJet Φ C rest z)) =
          (fun z => (fderiv ℂ (fun z => stableComplexJet Φ C rest z) z)
            (stableDirection (C.layout (Pi.single j 1)))) := by
        funext z
        simp [evalCLM]
      rw [hEvalEq] at hEvalAt
      exact hEvalAt

/-- The truncated stable charge sum is holomorphic in the clock and the bounded argument away
from the clock zero, when its coefficients are holomorphic in the bounded argument. -/
private theorem analyticAt_stableChargeSum {S : StableSpec} {U : Set (StableBoundedPoint S)}
    (c : ℕ → ℕ → StableBoundedPoint S → ℂ) (hc : ∀ k j, AnalyticOnNhd ℂ (c k j) U)
    (K' J : ℕ) (q : ℂ) (w : StableBoundedPoint S) (hq : q ≠ 0) (hw : w ∈ U) :
    AnalyticAt ℂ (fun x : ℂ × StableBoundedPoint S => stableChargeSum c K' J x.1 x.2) (q, w) := by
  unfold stableChargeSum
  refine Finset.analyticAt_fun_sum _ fun k _ => ?_
  apply AnalyticAt.mul
  · exact ((analyticAt_const (v := -(k : ℂ))).mul analyticAt_fst).cexp
  · refine Finset.analyticAt_fun_sum _ fun j _ => ?_
    exact ((hc k j w hw).comp analyticAt_snd).mul ((analyticAt_fst.inv hq).pow j)

/-- Telescoping of the boundary terms of the inverse-clock index. -/
private theorem stableRem_telescope (a : ℕ → ℂ) (V I : ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (-(j : ℂ) * V * a j * I ^ (j + 1) -
        V * (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * a (j - 1)) * I ^ j) =
      -(n : ℂ) * V * a n * I ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      push_cast
      ring

/-- Derivative of one term `exp (-k q) c(k, j) q^(-j)` along a line. -/
private theorem stableRem_hasDerivAt_term {S : StableSpec} (c : StableBoundedPoint S → ℂ)
    {w : StableBoundedPoint S} (hc : DifferentiableAt ℂ c w) (dir : StableBoundedPoint S)
    (q v : ℂ) (hq : q ≠ 0) (k j : ℕ) :
    HasDerivAt (fun t : ℂ => Complex.exp (-(k : ℂ) * (q + t * v)) *
        (c (w + t • dir) * (q + t * v)⁻¹ ^ j))
      ((-(k : ℂ) * v) * Complex.exp (-(k : ℂ) * q) * (c w * q⁻¹ ^ j) +
        Complex.exp (-(k : ℂ) * q) * (fderiv ℂ c w dir * q⁻¹ ^ j +
          c w * (-(j : ℂ) * v * q⁻¹ ^ (j + 1)))) 0 := by
  have hL : HasDerivAt (fun t : ℂ => q + t * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const v).const_add q
  have hE : HasDerivAt (fun t : ℂ => Complex.exp (-(k : ℂ) * (q + t * v)))
      (Complex.exp (-(k : ℂ) * q) * (-(k : ℂ) * v)) 0 := by
    have h1 := (hL.const_mul (-(k : ℂ))).cexp
    simpa using h1
  have hI : HasDerivAt (fun t : ℂ => (q + t * v)⁻¹) (-(v * q⁻¹ ^ 2)) 0 := by
    have h1 := hL.inv (by simpa using hq)
    convert h1 using 1
    simp only [zero_mul, add_zero]
    field_simp
  have hIj : HasDerivAt (fun t : ℂ => (q + t * v)⁻¹ ^ j)
      ((j : ℂ) * q⁻¹ ^ (j - 1) * (-(v * q⁻¹ ^ 2))) 0 := by
    have h1 := hI.pow j
    convert h1 using 1
    simp
  have hW : HasDerivAt (fun t : ℂ => w + t • dir) dir 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const dir).const_add w
  have hc' : HasFDerivAt c (fderiv ℂ c w) (w + (0 : ℂ) • dir) := by
    simpa using hc.hasFDerivAt
  have hCc : HasDerivAt (fun t : ℂ => c (w + t • dir)) (fderiv ℂ c w dir) 0 :=
    hc'.comp_hasDerivAt (0 : ℂ) hW
  have hprod := hE.mul (hCc.mul hIj)
  refine hprod.congr_deriv ?_
  simp only [Pi.mul_apply, zero_mul, add_zero, zero_smul, zero_add]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [Nat.cast_zero, zero_mul, zero_add, mul_zero, add_zero]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

/-- Derivative of the truncated stable charge sum along a line through `(q, w)`: the derived
coefficients plus a boundary term at the top inverse-clock index. -/
private theorem stableRem_chargeSum_line {S : StableSpec}
    (c : ℕ → ℕ → StableBoundedPoint S → ℂ) {w : StableBoundedPoint S}
    (hc : ∀ k j, DifferentiableAt ℂ (c k j) w) (K' J' : ℕ) (q v : ℂ) (hq : q ≠ 0)
    (dir : StableBoundedPoint S) :
    deriv (fun t : ℂ => stableChargeSum c K' (J' + 1) (q + t * v) (w + t • dir)) 0 =
      stableChargeSum (fun k j x => v * (-(k : ℂ) * c k j x +
          (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) x)) +
          fderiv ℂ (c k j) x dir) K' (J' + 1) q w +
        v * ∑ k ∈ Finset.range (K' + 1), Complex.exp (-(k : ℂ) * q) *
          (-(J' : ℂ) * c k J' w * q⁻¹ ^ (J' + 1)) := by
  have hfun : (fun t : ℂ => stableChargeSum c K' (J' + 1) (q + t * v) (w + t • dir)) =
      fun t : ℂ => ∑ k ∈ Finset.range (K' + 1), ∑ j ∈ Finset.range (J' + 1),
        Complex.exp (-(k : ℂ) * (q + t * v)) *
          (c k j (w + t • dir) * (q + t * v)⁻¹ ^ j) := by
    funext t
    unfold stableChargeSum
    simp only [Finset.mul_sum]
  have hD : HasDerivAt (fun t : ℂ => ∑ k ∈ Finset.range (K' + 1), ∑ j ∈ Finset.range (J' + 1),
        Complex.exp (-(k : ℂ) * (q + t * v)) * (c k j (w + t • dir) * (q + t * v)⁻¹ ^ j))
      (∑ k ∈ Finset.range (K' + 1), ∑ j ∈ Finset.range (J' + 1),
        ((-(k : ℂ) * v) * Complex.exp (-(k : ℂ) * q) * (c k j w * q⁻¹ ^ j) +
          Complex.exp (-(k : ℂ) * q) * (fderiv ℂ (c k j) w dir * q⁻¹ ^ j +
            c k j w * (-(j : ℂ) * v * q⁻¹ ^ (j + 1))))) 0 := by
    apply HasDerivAt.fun_sum
    intro k _
    apply HasDerivAt.fun_sum
    intro j _
    exact stableRem_hasDerivAt_term (c k j) (hc k j) dir q v hq k j
  rw [hfun, hD.deriv]
  have hkl : ∀ k : ℕ, ∑ j ∈ Finset.range (J' + 1),
      ((-(k : ℂ) * v) * Complex.exp (-(k : ℂ) * q) * (c k j w * q⁻¹ ^ j) +
        Complex.exp (-(k : ℂ) * q) * (fderiv ℂ (c k j) w dir * q⁻¹ ^ j +
          c k j w * (-(j : ℂ) * v * q⁻¹ ^ (j + 1)))) =
      Complex.exp (-(k : ℂ) * q) * ∑ j ∈ Finset.range (J' + 1),
          (v * (-(k : ℂ) * c k j w + (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) w)) +
            fderiv ℂ (c k j) w dir) * q⁻¹ ^ j +
        v * (Complex.exp (-(k : ℂ) * q) * (-(J' : ℂ) * c k J' w * q⁻¹ ^ (J' + 1))) := by
    intro k
    have ht : ∑ j ∈ Finset.range (J' + 1), (-(j : ℂ) * v * c k j w * q⁻¹ ^ (j + 1) -
        v * (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) w) * q⁻¹ ^ j) =
        -(J' : ℂ) * v * c k J' w * q⁻¹ ^ (J' + 1) :=
      stableRem_telescope (fun j => c k j w) v q⁻¹ J'
    have hsum : ∑ j ∈ Finset.range (J' + 1),
        ((-(k : ℂ) * v) * Complex.exp (-(k : ℂ) * q) * (c k j w * q⁻¹ ^ j) +
          Complex.exp (-(k : ℂ) * q) * (fderiv ℂ (c k j) w dir * q⁻¹ ^ j +
            c k j w * (-(j : ℂ) * v * q⁻¹ ^ (j + 1)))) =
        ∑ j ∈ Finset.range (J' + 1), (Complex.exp (-(k : ℂ) * q) *
          ((v * (-(k : ℂ) * c k j w + (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) w)) +
            fderiv ℂ (c k j) w dir) * q⁻¹ ^ j) +
          Complex.exp (-(k : ℂ) * q) * (-(j : ℂ) * v * c k j w * q⁻¹ ^ (j + 1) -
            v * (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) w) * q⁻¹ ^ j)) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [hsum, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]
    rw [ht]
    ring
  rw [Finset.sum_congr rfl (fun k _ => hkl k), Finset.sum_add_distrib, Finset.mul_sum]
  simp only [stableChargeSum]

/-- The boundary sum at the top inverse-clock index is at most `(K' + 1) (1/2)^(J' + 1)`, once the
Gevrey bound of the coefficients is compared with the clock. -/
private theorem stableRem_boundary_le {S : StableSpec}
    (c : ℕ → ℕ → StableBoundedPoint S → ℂ) (w : StableBoundedPoint S) (K' J' : ℕ)
    (G p : ℝ) (hG : 0 ≤ G) (hp : 0 ≤ p) (hGp : G * p ≤ 1 / 4)
    (hbd : ∀ k ≤ K', ‖c k J' w‖ ≤ G ^ (J' + 1) * (J'.factorial : ℝ))
    (q : ℂ) (hq : 1 ≤ ‖q‖) (hre : 0 ≤ q.re) (hJ2 : ((J' : ℝ) + 1) ≤ p * ‖q‖) :
    ‖∑ k ∈ Finset.range (K' + 1), Complex.exp (-(k : ℂ) * q) *
        (-(J' : ℂ) * c k J' w * q⁻¹ ^ (J' + 1))‖ ≤
      ((K' : ℝ) + 1) * (1 / 2) ^ (J' + 1) := by
  have hx0 : 0 < ‖q‖ := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hfac : ((J' : ℝ) + 1) * (J'.factorial : ℝ) ≤ ((J' : ℝ) + 1) ^ (J' + 1) := by
    have h1 : J'.factorial ≤ J' ^ J' := Nat.factorial_le_pow J'
    have h2 : (J' : ℝ) ^ J' ≤ ((J' : ℝ) + 1) ^ J' :=
      pow_le_pow_left₀ (Nat.cast_nonneg J') (by linarith) J'
    have h3 : (J'.factorial : ℝ) ≤ ((J' : ℝ)) ^ J' := by exact_mod_cast h1
    calc ((J' : ℝ) + 1) * (J'.factorial : ℝ) ≤ ((J' : ℝ) + 1) * ((J' : ℝ) + 1) ^ J' :=
          mul_le_mul_of_nonneg_left (h3.trans h2) (by positivity)
      _ = ((J' : ℝ) + 1) ^ (J' + 1) := by ring
  have hkey : G ^ (J' + 1) * (((J' : ℝ) + 1) ^ (J' + 1)) * (‖q‖⁻¹) ^ (J' + 1) ≤
      (1 / 4 : ℝ) ^ (J' + 1) := by
    have hEq : G ^ (J' + 1) * (((J' : ℝ) + 1) ^ (J' + 1)) * (‖q‖⁻¹) ^ (J' + 1) =
        (G * (((J' : ℝ) + 1) / ‖q‖)) ^ (J' + 1) := by
      rw [div_eq_mul_inv, mul_pow, mul_pow]
      ring
    rw [hEq]
    have hJx : ((J' : ℝ) + 1) / ‖q‖ ≤ p := by
      rw [div_le_iff₀ hx0]; linarith
    have hmul : G * (((J' : ℝ) + 1) / ‖q‖) ≤ G * p :=
      mul_le_mul_of_nonneg_left hJx hG0
    exact pow_le_pow_left₀ (mul_nonneg hG0 (by positivity)) (by linarith) _
  have hterm : ∀ k ∈ Finset.range (K' + 1),
      ‖Complex.exp (-(k : ℂ) * q) * (-(J' : ℂ) * c k J' w * q⁻¹ ^ (J' + 1))‖ ≤
        (J' : ℝ) * (G ^ (J' + 1) * (J'.factorial : ℝ)) * (‖q‖⁻¹) ^ (J' + 1) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hE : ‖Complex.exp (-(k : ℂ) * q)‖ ≤ 1 := by
      rw [Complex.norm_exp]
      apply Real.exp_le_one_iff.mpr
      have hre' : (-(k : ℂ) * q).re = -((k : ℝ) * q.re) := by simp
      rw [hre']
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hre
      linarith
    have hbk := hbd k (by omega)
    have hD : ‖q⁻¹ ^ (J' + 1)‖ = (‖q‖⁻¹) ^ (J' + 1) := by rw [norm_pow, norm_inv]
    have hJn : ‖(-(J' : ℂ))‖ = (J' : ℝ) := by simp
    calc ‖Complex.exp (-(k : ℂ) * q) * (-(J' : ℂ) * c k J' w * q⁻¹ ^ (J' + 1))‖
        = ‖Complex.exp (-(k : ℂ) * q)‖ * (‖(-(J' : ℂ))‖ * ‖c k J' w‖ * ‖q⁻¹ ^ (J' + 1)‖) := by
          simp only [norm_mul]
      _ ≤ 1 * ((J' : ℝ) * (G ^ (J' + 1) * (J'.factorial : ℝ)) * (‖q‖⁻¹) ^ (J' + 1)) := by
          rw [hJn, hD]
          refine mul_le_mul hE ?_ (by positivity) zero_le_one
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hbk (Nat.cast_nonneg _)) (by positivity)
      _ = (J' : ℝ) * (G ^ (J' + 1) * (J'.factorial : ℝ)) * (‖q‖⁻¹) ^ (J' + 1) := by ring
  have hpow0 : 0 ≤ G ^ (J' + 1) := pow_nonneg hG0 _
  have hfac0 : 0 ≤ (J'.factorial : ℝ) := by positivity
  have hA : (J' : ℝ) * (G ^ (J' + 1) * (J'.factorial : ℝ)) * (‖q‖⁻¹) ^ (J' + 1) ≤
      ((J' : ℝ) + 1) * (G ^ (J' + 1) * (J'.factorial : ℝ)) * (‖q‖⁻¹) ^ (J' + 1) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hpow0 hfac0)
  have hB : ((J' : ℝ) + 1) * (G ^ (J' + 1) * (J'.factorial : ℝ)) * (‖q‖⁻¹) ^ (J' + 1) =
      G ^ (J' + 1) * (((J' : ℝ) + 1) * (J'.factorial : ℝ)) * (‖q‖⁻¹) ^ (J' + 1) := by ring
  have hC : G ^ (J' + 1) * (((J' : ℝ) + 1) * (J'.factorial : ℝ)) * (‖q‖⁻¹) ^ (J' + 1) ≤
      G ^ (J' + 1) * (((J' : ℝ) + 1) ^ (J' + 1)) * (‖q‖⁻¹) ^ (J' + 1) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hfac hpow0
  have hE4 : (1 / 4 : ℝ) ^ (J' + 1) ≤ (1 / 2 : ℝ) ^ (J' + 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hfinal : (J' : ℝ) * (G ^ (J' + 1) * (J'.factorial : ℝ)) * (‖q‖⁻¹) ^ (J' + 1) ≤
      (1 / 2 : ℝ) ^ (J' + 1) := by
    linarith [hA, hB, hC, hkey, hE4]
  calc ‖∑ k ∈ Finset.range (K' + 1), Complex.exp (-(k : ℂ) * q) *
        (-(J' : ℂ) * c k J' w * q⁻¹ ^ (J' + 1))‖
      ≤ ∑ k ∈ Finset.range (K' + 1), ‖Complex.exp (-(k : ℂ) * q) *
        (-(J' : ℂ) * c k J' w * q⁻¹ ^ (J' + 1))‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (K' + 1), (1 / 2 : ℝ) ^ (J' + 1) := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        exact (hterm k hk).trans hfinal
    _ = ((K' : ℝ) + 1) * (1 / 2) ^ (J' + 1) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

private theorem isOpen_stableBoundedBox {S : StableSpec} (r p : ℝ) :
    IsOpen (stableBoundedBox S r p) := by
  have h1 : IsOpen {w : StableBoundedPoint S | ‖w.1‖ < r} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h2 : IsOpen {w : StableBoundedPoint S | ‖w.2 - complexify S.parameterCenter‖ < p} :=
    isOpen_lt (continuous_norm.comp (continuous_snd.sub continuous_const)) continuous_const
  exact h1.inter h2

/-- The derived stable charge coefficients satisfy one Gevrey-1 bound for all charges up to `κ`
on the library box. -/
private theorem stableDerivedGevrey {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : StableCertificate K S)
    (word : List (Fin a)) (κ : ℕ) :
    ∃ G : ℝ, 0 < G ∧ ∀ k ≤ κ, ∀ j (w : StableBoundedPoint S),
      w ∈ stableBoundedBox S B.inputRadius B.parameterRadius →
        ‖stableJetCoefficient C word X.coefficient k j w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ) := by
  let scaled : ℕ → Set (StableBoundedPoint S) := fun r =>
    stableBoundedBox S (stableBoxScale r * B.inputRadius) (stableBoxScale r * B.parameterRadius)
  suffices ∃ G : ℝ, 1 ≤ G ∧
      (∀ k j, AnalyticOnNhd ℂ (stableJetCoefficient C word X.coefficient k j)
        (scaled word.length)) ∧
      (∀ k ≤ κ, ∀ j (w : StableBoundedPoint S), w ∈ scaled word.length →
        ‖stableJetCoefficient C word X.coefficient k j w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ)) by
    obtain ⟨G, hG, -, hbound⟩ := this
    refine ⟨G, lt_of_lt_of_le zero_lt_one hG, fun k hk j w hw => ?_⟩
    have hw1 : w ∈ stableBoundedBox S (1 * B.inputRadius) (1 * B.parameterRadius) := by
      simpa [one_mul] using hw
    exact hbound k hk j w (stableBoundedBox_scale_mono S (one_le_stableBoxScale word.length)
      B.input_positive.le B.parameter_positive.le hw1)
  induction word with
  | nil =>
      refine ⟨stableChargeGevrey X κ, one_le_stableChargeGevrey X κ, ?_, ?_⟩
      · intro k j
        simpa [scaled, stableJetCoefficient, stableBoxScale_zero] using X.analytic k j
      · intro k hk j w hw
        have hspec := (X.gevrey k).choose_spec
        have hle := gevrey_choose_le_stableChargeGevrey X k κ hk
        simp only [scaled, stableJetCoefficient, List.length_nil, stableBoxScale_zero] at hw ⊢
        refine (hspec.2 j w hw).trans ?_
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hspec.1.le hle (j + 1)) (Nat.cast_nonneg _)
  | cons i rest ih =>
      obtain ⟨G, hG, hAn, hBd⟩ := ih
      have hG0 : 0 ≤ G := by linarith
      set σ : ℝ := stableBoxScale rest.length with hσdef
      set σ' : ℝ := stableBoxScale (rest.length + 1) with hσ'def
      have hσ : σ' < σ := stableBoxScale_succ_lt rest.length
      have hI := B.input_positive
      have hP := B.parameter_positive
      let v := C.layout (Pi.single i (1 : ℝ))
      let dir : StableBoundedPoint S := stableBoundedDirection v
      set ρmin : ℝ := min B.inputRadius B.parameterRadius
      set δ : ℝ := (σ - σ') * ρmin with hδdef
      have hδ : 0 < δ := mul_pos (sub_pos.mpr hσ) (lt_min hI hP)
      let Cstep : ℝ := ‖(v.1 : ℂ)‖ * ((κ : ℝ) + 1) + ‖dir‖ / δ
      let G' : ℝ := G * (1 + Cstep)
      have hCstep : 0 ≤ Cstep :=
        add_nonneg (mul_nonneg (norm_nonneg _) (by positivity))
          (div_nonneg (norm_nonneg _) hδ.le)
      have hG' : 1 ≤ G' := by nlinarith [hG, hCstep]
      have hLargeOpen : IsOpen (scaled rest.length) := isOpen_stableBoundedBox _ _
      have hsub : scaled (rest.length + 1) ⊆ scaled rest.length :=
        stableBoundedBox_scale_mono S hσ.le hI.le hP.le
      refine ⟨G', hG', ?_, ?_⟩
      · intro k j
        have hder := (analyticOnNhd_stableChargeDerivative hLargeOpen hAn v k j).mono hsub
        simpa [scaled, stableJetCoefficient, v] using hder
      · intro k hk j w hw
        have hwLarge : w ∈ scaled rest.length := hsub hw
        let c := stableJetCoefficient C rest X.coefficient
        let M : ℝ := G ^ (j + 1) * (j.factorial : ℝ)
        have hM0 : 0 ≤ M := mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _)
        have hcj : ‖c k j w‖ ≤ M := hBd k hk j w hwLarge
        have hAterm : ‖-(k : ℂ) * c k j w‖ ≤ (κ : ℝ) * M := by
          calc ‖-(k : ℂ) * c k j w‖ = ‖(k : ℂ)‖ * ‖c k j w‖ := by rw [norm_mul, norm_neg]
            _ = (k : ℝ) * ‖c k j w‖ := by rw [norm_natCast]
            _ ≤ (κ : ℝ) * M :=
                mul_le_mul (by exact_mod_cast hk) hcj (norm_nonneg _) (by positivity)
        have hIte : ‖(if j = 0 then (0 : ℂ) else -((j - 1 : ℕ) : ℂ) * c k (j - 1) w)‖ ≤ M := by
          by_cases hj : j = 0
          · rw [if_pos hj, norm_zero]; exact hM0
          · rw [if_neg hj, norm_mul, norm_neg, norm_natCast]
            have hpred : (j - 1) + 1 = j := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj)
            have hprev : ‖c k (j - 1) w‖ ≤ G ^ j * ((j - 1).factorial : ℝ) := by
              simpa [hpred] using hBd k hk (j - 1) w hwLarge
            have hfj : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
              have hsucc : (j - 1).succ = j := by omega
              rw [← hsucc, Nat.factorial_succ]
              push_cast
              ring
            have hj' : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
            calc ((j - 1 : ℕ) : ℝ) * ‖c k (j - 1) w‖
                ≤ ((j - 1 : ℕ) : ℝ) * (G ^ j * ((j - 1).factorial : ℝ)) :=
                  mul_le_mul_of_nonneg_left hprev (Nat.cast_nonneg _)
              _ ≤ (j : ℝ) * (G ^ j * ((j - 1).factorial : ℝ)) :=
                  mul_le_mul_of_nonneg_right hj' (by positivity)
              _ = G ^ j * (j.factorial : ℝ) := by rw [hfj]; ring
              _ ≤ G ^ (j + 1) * (j.factorial : ℝ) :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG (Nat.le_succ j))
                    (by positivity)
        have hX : ‖-(k : ℂ) * c k j w + (if j = 0 then (0 : ℂ) else
            -((j - 1 : ℕ) : ℂ) * c k (j - 1) w)‖ ≤ ((κ : ℝ) + 1) * M := by
          calc _ ≤ ‖-(k : ℂ) * c k j w‖ + ‖(if j = 0 then (0 : ℂ) else
                -((j - 1 : ℕ) : ℂ) * c k (j - 1) w)‖ := norm_add_le _ _
            _ ≤ (κ : ℝ) * M + M := add_le_add hAterm hIte
            _ = ((κ : ℝ) + 1) * M := by ring
        have hclock : ‖(v.1 : ℂ) * (-(k : ℂ) * c k j w + (if j = 0 then (0 : ℂ) else
            -((j - 1 : ℕ) : ℂ) * c k (j - 1) w))‖ ≤ ‖(v.1 : ℂ)‖ * (((κ : ℝ) + 1) * M) := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hX (norm_nonneg _)
        have hball : closedBall w δ ⊆ scaled rest.length :=
          closedBall_subset_stableBoundedBox hσ hI hP hw
        have hder : ‖fderiv ℂ (c k j) w dir‖ ≤ M * ‖dir‖ / δ :=
          stableRem_norm_fderiv (w := w) hδ (fun y hy => hAn k j y (hball hy))
            (fun y hy => hBd k hk j y (hball hy)) dir
        have hsum : ‖(v.1 : ℂ) * (-(k : ℂ) * c k j w + (if j = 0 then (0 : ℂ) else
            -((j - 1 : ℕ) : ℂ) * c k (j - 1) w)) + fderiv ℂ (c k j) w dir‖ ≤ Cstep * M := by
          calc _ ≤ ‖(v.1 : ℂ) * (-(k : ℂ) * c k j w + (if j = 0 then (0 : ℂ) else
                -((j - 1 : ℕ) : ℂ) * c k (j - 1) w))‖ + ‖fderiv ℂ (c k j) w dir‖ :=
                  norm_add_le _ _
            _ ≤ ‖(v.1 : ℂ)‖ * (((κ : ℝ) + 1) * M) + M * ‖dir‖ / δ := add_le_add hclock hder
            _ = Cstep * M := by simp only [Cstep]; ring
        have hval : stableJetCoefficient C (i :: rest) X.coefficient k j w =
            (v.1 : ℂ) * (-(k : ℂ) * c k j w + (if j = 0 then (0 : ℂ) else
              -((j - 1 : ℕ) : ℂ) * c k (j - 1) w)) + fderiv ℂ (c k j) w dir := rfl
        rw [hval]
        exact le_trans hsum (stableRem_gevrey_update hG hCstep)

/-- A clock shift by at most `1/2` keeps a point of a sector inside a sector with a smaller
threshold and a smaller nonnegative slope. -/
private theorem stableRem_clockSector_shift {T T' s s' : ℝ} {q Δ : ℂ} (hq : q ∈ clockSector T s)
    (hT : T' + 1 ≤ T) (hs : s' + 1 ≤ s) (hs0 : 0 ≤ s') (hsT : s' ≤ T) (hT4 : 4 ≤ T)
    (hΔ : ‖Δ‖ ≤ 1 / 2) : q + Δ ∈ clockSector T' s' := by
  obtain ⟨hqT, hqs⟩ := hq
  have hre : |Δ.re| ≤ 1 / 2 := (Complex.abs_re_le_norm Δ).trans hΔ
  have hreΔ : q.re - 1 / 2 ≤ (q + Δ).re := by
    simp only [Complex.add_re]; linarith [(abs_le.mp hre).1]
  have hxT : T < ‖q‖ := lt_of_lt_of_le hqT (Complex.re_le_norm q)
  set x := ‖q‖ with hxdef
  have hx4 : 4 ≤ x := by linarith
  have hexp1 : Real.exp 1 ≤ 4 := by
    have h1 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
      rw [← Real.exp_add]; norm_num
    have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h3 : Real.exp (1 / 2) ≤ 2 := by
      nlinarith [Real.exp_pos (1 / 2), Real.exp_pos (-(1 / 2 : ℝ))]
    have h4 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; norm_num
    rw [h4]
    nlinarith [Real.exp_pos (1 / 2)]
  have hL1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) (hexp1.trans hx4)
    rw [Real.log_exp] at h
    exact h
  have hy_pos : 0 < ‖q + Δ‖ := by
    have : (1 : ℝ) ≤ ‖q + Δ‖ := by
      have h1 : ‖q + Δ‖ ≥ ‖q‖ - ‖Δ‖ := by
        have := norm_sub_norm_le q (-Δ); simpa [sub_eq_add_neg] using this
      linarith
    linarith
  have hy_le : ‖q + Δ‖ ≤ x + 1 / 2 := by
    have := norm_add_le q Δ
    linarith
  have hlog_le : Real.log ‖q + Δ‖ ≤ Real.log x + 1 / (2 * x) := by
    have h1 : Real.log ‖q + Δ‖ ≤ Real.log (x + 1 / 2) :=
      Real.log_le_log hy_pos hy_le
    have h2 : Real.log (x + 1 / 2) = Real.log x + Real.log ((x + 1 / 2) / x) := by
      rw [Real.log_div (by linarith) (by linarith)]; ring
    have h3 : Real.log ((x + 1 / 2) / x) ≤ (x + 1 / 2) / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
    have h4 : (x + 1 / 2) / x - 1 = 1 / (2 * x) := by
      field_simp; ring
    linarith
  have hs'part : s' * (1 / (2 * x)) ≤ 1 / 2 := by
    have h : s' / (2 * x) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc s' * (1 / (2 * x)) = s' / (2 * x) := by ring
      _ ≤ 1 / 2 := h
  have hsl : s' * Real.log ‖q + Δ‖ ≤ s' * Real.log x + 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hlog_le hs0
    nlinarith
  have hsL : (s' + 1) * Real.log x ≤ s * Real.log x :=
    mul_le_mul_of_nonneg_right hs (by linarith)
  refine ⟨?_, ?_⟩
  · simp only [Complex.add_re] at *; linarith
  · nlinarith

/-- Moving the clock threshold and slope to smaller values keeps a point of a sector in the
sector, once the modulus is at least one. -/
private theorem stableRem_clockSector_mono {T T' s s' : ℝ} {q : ℂ} (hq : q ∈ clockSector T s)
    (hT : T' ≤ T) (hs : s' ≤ s) (hL : 0 ≤ Real.log ‖q‖) : q ∈ clockSector T' s' := by
  obtain ⟨h1, h2⟩ := hq
  exact ⟨lt_of_le_of_lt hT h1, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs hL) h2⟩

/-- Two proportions cover every admissible clock/charge pair of a shifted disk: the charge `J`
lies in the window of `2 p / 3` or of `11 p / 10` at the shifted clock `y`. -/
private theorem stableRem_window_cover {p x y J : ℝ} (hp : 0 < p) (hx : 10 ≤ x)
    (hxy : x - 1 / 2 ≤ y) (hyx : y ≤ x + 1 / 2) (hJ1 : p * x / 2 ≤ J) (hJ2 : J ≤ p * x) :
    (p * (2 / 3)) * y / 2 ≤ J ∧ J ≤ (p * (2 / 3)) * y ∨
      (p * (11 / 10)) * y / 2 ≤ J ∧ J ≤ (p * (11 / 10)) * y := by
  have hy1 : 19 / 20 * x ≤ y := by linarith
  have hy2 : y ≤ 21 / 20 * x := by linarith
  have hpy : 0 ≤ p * y := by nlinarith
  have hlow : p * y / 3 ≤ J := by nlinarith
  have hup : J ≤ 11 / 10 * (p * y) := by nlinarith
  by_cases h : J ≤ (p * (2 / 3)) * y
  · left; constructor <;> nlinarith
  · right; have h' : (p * (2 / 3)) * y < J := lt_of_not_ge h
    constructor <;> nlinarith

/-- `(1/2)^n ≤ exp (-n/2)`. -/
private theorem stableRem_half_pow_le_exp (n : ℕ) :
    (1 / 2 : ℝ) ^ n ≤ Real.exp (-((n : ℝ) / 2)) := by
  have h : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  calc (1 / 2 : ℝ) ^ n ≤ (Real.exp (-(1 / 2))) ^ n := pow_le_pow_left₀ (by norm_num) h n
    _ = Real.exp (n * (-(1 / 2))) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp (-((n : ℝ) / 2)) := by ring_nf

/-- Real part of the clock: `‖exp (-q')‖ ≤ exp (1/2) ‖exp (-q)‖` when `|q' - q| ≤ 1/2`. -/
private theorem stableRem_norm_exp_shift_le {q q' : ℂ} (h : ‖q' - q‖ ≤ 1 / 2) :
    ‖Complex.exp (-q')‖ ≤ Real.exp (1 / 2) * ‖Complex.exp (-q)‖ := by
  rw [Complex.norm_exp, Complex.norm_exp]
  have hre : |q'.re - q.re| ≤ 1 / 2 := by
    have h0 := Complex.abs_re_le_norm (q' - q)
    rw [Complex.sub_re] at h0
    exact h0.trans h
  have : -q'.re ≤ -q.re + 1 / 2 := by linarith [(abs_le.mp hre).1]
  calc Real.exp (-q'.re) ≤ Real.exp (-q.re + 1 / 2) := Real.exp_le_exp.mpr this
    _ = Real.exp (1 / 2) * Real.exp (-q.re) := by rw [Real.exp_add]; ring

/-- Combination of two majorants with a common constant. -/
private theorem stableRem_majorant {c c₀ F₁ F₂ X Y : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c₀)
    (hF₁ : 0 ≤ F₁) (hF₂ : 0 ≤ F₂) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    c * (F₁ * X + F₂ * Y) ≤ c₀ * ((F₁ + F₂) * (X + Y)) := by
  have h1 : c * (F₁ * X + F₂ * Y) ≤ c₀ * (F₁ * X + F₂ * Y) :=
    mul_le_mul_of_nonneg_right hcc (by positivity)
  have h2 : F₁ * X + F₂ * Y ≤ (F₁ + F₂) * (X + Y) := by nlinarith
  have h3 : c₀ * (F₁ * X + F₂ * Y) ≤ c₀ * ((F₁ + F₂) * (X + Y)) := by
    apply mul_le_mul_of_nonneg_left h2
    linarith
  linarith

/-- Pointwise majorant of a shifted point: a combination of the layer exponentials at the
unshifted and shifted clocks. -/
private theorem stableRem_ball_piece {c' e δ' dd Dm x y E' E0 : ℝ} {m : ℕ} (hx : 10 ≤ x)
    (hy1 : x - 1 / 2 ≤ y) (hy2 : y ≤ x + 1 / 2) (hc : 0 ≤ c') (hce : c' ≤ e)
    (hδ : 0 ≤ δ') (hdd : dd ≤ δ') (hdm : δ' ≤ Dm) (hE0 : 0 ≤ E0)
    (hE : E' ≤ Real.exp (1 / 2) * E0) (hE' : 0 ≤ E') :
    (1 + y) ^ c' * E' ^ m + Real.exp (-(δ' * y)) ≤
      ((3 / 2 : ℝ) ^ e * (Real.exp (1 / 2)) ^ m) * ((1 + x) ^ e * E0 ^ m) +
        Real.exp (Dm / 2) * Real.exp (-(dd * x)) := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ 1 + y := by linarith
  have hle : 1 + y ≤ (3 / 2) * (1 + x) := by linarith
  have h1 : (1 + y) ^ c' ≤ (3 / 2 : ℝ) ^ e * (1 + x) ^ e := by
    calc (1 + y) ^ c' ≤ ((3 / 2 : ℝ) * (1 + x)) ^ c' := Real.rpow_le_rpow hy0 hle hc
      _ = (3 / 2 : ℝ) ^ c' * (1 + x) ^ c' := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ (3 / 2 : ℝ) ^ e * (1 + x) ^ e :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hce)
            (Real.rpow_le_rpow_of_exponent_le (by linarith) hce) (by positivity) (by positivity)
  have h2 : E' ^ m ≤ (Real.exp (1 / 2)) ^ m * E0 ^ m := by
    calc E' ^ m ≤ (Real.exp (1 / 2) * E0) ^ m := pow_le_pow_left₀ hE' hE m
      _ = (Real.exp (1 / 2)) ^ m * E0 ^ m := mul_pow _ _ _
  have hA : (1 + y) ^ c' * E' ^ m ≤ ((3 / 2 : ℝ) ^ e * (Real.exp (1 / 2)) ^ m) *
      ((1 + x) ^ e * E0 ^ m) := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    calc (1 + y) ^ c' * E' ^ m ≤ ((3 / 2 : ℝ) ^ e * (1 + x) ^ e) *
          ((Real.exp (1 / 2)) ^ m * E0 ^ m) := this
      _ = _ := by ring
  have hB : Real.exp (-(δ' * y)) ≤ Real.exp (Dm / 2) * Real.exp (-(dd * x)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hy1 hδ, mul_le_mul_of_nonneg_right hdd hx0]
  linarith

/-- The complex jet of the derived coefficients is holomorphic on the doubled library box. -/
private theorem stableJetCoefficient_analytic {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    {a : ℕ} {K : ScalarKernel a} (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) :
    ∀ k j, AnalyticOnNhd ℂ (stableJetCoefficient C word X.coefficient k j)
      (stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) := by
  induction word with
  | nil => intro k j; exact X.analytic k j
  | cons i rest ih =>
      intro k j
      exact analyticOnNhd_stableChargeDerivative (isOpen_stableBoundedBox _ _) ih
        (C.layout (Pi.single i 1)) k j

set_option maxHeartbeats 4000000 in
/-- Inductive step: a word with first letter `j` is controlled by the induction hypothesis for
the rest of the word, on the box shrunk by `μ / 2`, through Cauchy's estimate on a closed ball
and the boundary term of the inverse-clock truncation. -/
private theorem stableDerivedStep {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    {a : ℕ} {K : ScalarKernel a} (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (κ : ℕ) (j : Fin a) (rest : List (Fin a)) (μ : ℝ) (hμ : 0 < μ)
    (p₁ G : ℝ) (hp₁ : 0 < p₁) (hG : 0 < G)
    (hGev : ∀ k ≤ κ, ∀ j' (w : StableBoundedPoint S),
      w ∈ stableBoundedBox S B.inputRadius B.parameterRadius →
        ‖stableJetCoefficient C rest X.coefficient k j' w‖ ≤ G ^ (j' + 1) * (j'.factorial : ℝ))
    (hIH : ∀ p : ℝ, 0 < p → p ≤ p₁ → ∃ T s δ c : ℝ, 0 < δ ∧ 0 < c ∧
      ∀ q ∈ clockSector T s, ∀ w ∈ stableBoundedBox S (B.inputRadius - μ / 2)
        (B.parameterRadius - μ / 2), ∀ J : ℕ, p * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖q‖ →
        ‖stableComplexJet Φ C rest (q, w) -
            stableChargeSum (stableJetCoefficient C rest X.coefficient) κ J q w‖ ≤
          c * ((1 + ‖q‖) ^ c * ‖Complex.exp (-q)‖ ^ (κ + 1) + Real.exp (-(δ * ‖q‖))))
    (p : ℝ) (hp : 0 < p) (hpA : p ≤ 10 * p₁ / 11) (hGp : G * p ≤ 1 / 4) :
    ∃ T s δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ q ∈ clockSector T s,
      ∀ w ∈ stableBoundedBox S (B.inputRadius - μ) (B.parameterRadius - μ),
      ∀ J : ℕ, p * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖q‖ →
        ‖stableComplexJet Φ C (j :: rest) (q, w) -
            stableChargeSum (stableJetCoefficient C (j :: rest) X.coefficient) κ J q w‖ ≤
          c * ((1 + ‖q‖) ^ c * ‖Complex.exp (-q)‖ ^ (κ + 1) + Real.exp (-(δ * ‖q‖))) := by
  -- constants of the two windows of the induction hypothesis
  obtain ⟨Th, sh, δh, ch, hδh, hch, hH⟩ := hIH (11 * p / 10) (by positivity) (by linarith)
  obtain ⟨Tl, sl, δl, cl, hδl, hcl, hL⟩ := hIH (2 * p / 3) (by positivity) (by linarith)
  -- sector and slope of the outer domain
  obtain ⟨Tout, hTout⟩ : ∃ T : ℝ, T = 10 + |Th| + |Tl| + |Φ.sectorThreshold| + |sh| + |sl| :=
    ⟨_, rfl⟩
  obtain ⟨sout, hsout⟩ : ∃ s : ℝ, s = 1 + |sh| + |sl| + |Φ.sectorSlope| := ⟨_, rfl⟩
  have hT10 : 10 ≤ Tout := by
    rw [hTout]; linarith [abs_nonneg Th, abs_nonneg Tl, abs_nonneg Φ.sectorThreshold,
      abs_nonneg sh, abs_nonneg sl]
  have hThT : Th + 1 ≤ Tout := by
    rw [hTout]; linarith [le_abs_self Th, abs_nonneg Tl, abs_nonneg Φ.sectorThreshold,
      abs_nonneg sh, abs_nonneg sl]
  have hTlT : Tl + 1 ≤ Tout := by
    rw [hTout]; linarith [le_abs_self Tl, abs_nonneg Th, abs_nonneg Φ.sectorThreshold,
      abs_nonneg sh, abs_nonneg sl]
  have hΦT : Φ.sectorThreshold ≤ Tout := by
    rw [hTout]; linarith [le_abs_self Φ.sectorThreshold, abs_nonneg Th, abs_nonneg Tl,
      abs_nonneg sh, abs_nonneg sl]
  have hshT : max sh 0 ≤ Tout := by
    have := max_le (le_abs_self sh) (abs_nonneg sh)
    rw [hTout]; linarith [abs_nonneg Th, abs_nonneg Tl, abs_nonneg Φ.sectorThreshold, abs_nonneg sl]
  have hslT : max sl 0 ≤ Tout := by
    have := max_le (le_abs_self sl) (abs_nonneg sl)
    rw [hTout]; linarith [abs_nonneg Th, abs_nonneg Tl, abs_nonneg Φ.sectorThreshold, abs_nonneg sh]
  have hsh1 : max sh 0 + 1 ≤ sout := by
    have := max_le (le_abs_self sh) (abs_nonneg sh)
    rw [hsout]; linarith [abs_nonneg sl, abs_nonneg Φ.sectorSlope]
  have hsl1 : max sl 0 + 1 ≤ sout := by
    have := max_le (le_abs_self sl) (abs_nonneg sl)
    rw [hsout]; linarith [abs_nonneg sh, abs_nonneg Φ.sectorSlope]
  have hΦs : Φ.sectorSlope ≤ sout := by
    rw [hsout]; linarith [le_abs_self Φ.sectorSlope, abs_nonneg sh, abs_nonneg sl]
  -- radius of the Cauchy ball and the decay
  obtain ⟨δE, hδE⟩ : ∃ δE : ℝ, δE = min (1 / 2) (μ / 2) := ⟨_, rfl⟩
  have hδE0 : 0 < δE := by rw [hδE]; exact lt_min (by norm_num) (by linarith)
  have hδEle : δE ≤ 1 / 2 := by rw [hδE]; exact min_le_left _ _
  have hδEμ : δE ≤ μ / 2 := by rw [hδE]; exact min_le_right _ _
  obtain ⟨dd, hdd⟩ : ∃ d : ℝ, d = min (min δh δl) (p / 8) := ⟨_, rfl⟩
  have hdd0 : 0 < dd := by rw [hdd]; exact lt_min (lt_min hδh hδl) (by positivity)
  have hddh : dd ≤ δh := by rw [hdd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hddl : dd ≤ δl := by rw [hdd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hddp : dd ≤ p / 8 := by rw [hdd]; exact min_le_right _ _
  obtain ⟨Dm, hDm⟩ : ∃ d : ℝ, d = max δh δl := ⟨_, rfl⟩
  have hδhDm : δh ≤ Dm := by rw [hDm]; exact le_max_left _ _
  have hδlDm : δl ≤ Dm := by rw [hDm]; exact le_max_right _ _
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = max ch cl := ⟨_, rfl⟩
  have hce : ch ≤ e := by rw [he]; exact le_max_left _ _
  have hcle : cl ≤ e := by rw [he]; exact le_max_right _ _
  obtain ⟨F1, hF1⟩ : ∃ F : ℝ, F = (3 / 2 : ℝ) ^ e * (Real.exp (1 / 2)) ^ (κ + 1) := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F : ℝ, F = Real.exp (Dm / 2) := ⟨_, rfl⟩
  have hF1_0 : 0 ≤ F1 := by rw [hF1]; positivity
  have hF2_0 : 0 ≤ F2 := by rw [hF2]; positivity
  -- the layer direction, the Cauchy constant and the boundary constant
  set v := C.layout (Pi.single j (1 : ℝ)) with hv
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (ch + cl) * (F1 + F2) * ‖stableDirection v‖ / δE := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = ‖(v.1 : ℂ)‖ * ((κ : ℝ) + 1) := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  obtain ⟨cout, hcout⟩ : ∃ c : ℝ, c = max (α + β) (max ch cl) := ⟨_, rfl⟩
  have hcout0 : 0 < cout := by
    rw [hcout]; exact lt_of_lt_of_le hch (le_max_of_le_right (le_max_left _ _))
  have hcoutA : α + β ≤ cout := by rw [hcout]; exact le_max_left _ _
  have hcoutE : e ≤ cout := by rw [hcout, he]; exact le_max_right _ _
  refine ⟨Tout, sout, dd, cout, hdd0, hcout0, fun q hq w hw J hJ1 hJ2 => ?_⟩
  have hI := B.input_positive
  have hP := B.parameter_positive
  have hqT : Tout < q.re := hq.1
  have hx10 : 10 ≤ ‖q‖ := by linarith [Complex.re_le_norm q]
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hx10; linarith
  have hqΦ : q ∈ clockSector Φ.sectorThreshold Φ.sectorSlope :=
    stableRem_clockSector_mono hq hΦT hΦs (Real.log_nonneg (by linarith))
  have hqout : q ∈ clockSector Φ.outerThreshold Φ.outerSlope :=
    Φ.sector_margin q hqΦ (Metric.mem_ball_self one_pos)
  have hpx : 0 < p * ‖q‖ := mul_pos hp (by linarith)
  have hJpos : 0 < J := by
    have : (0 : ℝ) < (J : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  push_cast at hJ1 hJ2
  have hwlib : w ∈ stableBoundedBox S B.inputRadius B.parameterRadius :=
    stableBoundedBox_shrink_subset S (by linarith) (by linarith) hw
  have hwBig : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) :=
    stableBoundedBox_shrink_subset S (by linarith) (by linarith) hw
  -- the closed ball around `(q, w)` in the product norm
  have hball : ∀ y ∈ Metric.closedBall ((q, w) : ℂ × StableBoundedPoint S) δE,
      ‖y.1 - q‖ ≤ 1 / 2 ∧ ‖y.2 - w‖ ≤ μ / 2 := by
    intro y hy
    have h1 : ‖y - (q, w)‖ ≤ δE := by
      rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hy
    have h2 : ‖(y - (q, w)).1‖ ≤ ‖y - (q, w)‖ := norm_fst_le _
    have h3 : ‖(y - (q, w)).2‖ ≤ ‖y - (q, w)‖ := norm_snd_le _
    simp only [Prod.fst_sub, Prod.snd_sub] at h2 h3
    constructor <;> linarith
  have hwB2 : ∀ y ∈ Metric.closedBall ((q, w) : ℂ × StableBoundedPoint S) δE,
      y.2 ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) := by
    intro y hy
    have := stableBoundedBox_shift hw (hball y hy).2
    exact stableBoundedBox_shrink_subset S (by linarith) (by linarith) this
  have hwH : ∀ y ∈ Metric.closedBall ((q, w) : ℂ × StableBoundedPoint S) δE,
      y.2 ∈ stableBoundedBox S (B.inputRadius - μ / 2) (B.parameterRadius - μ / 2) :=
    fun y hy => stableBoundedBox_shift hw (hball y hy).2
  have hnorm : ∀ y ∈ Metric.closedBall ((q, w) : ℂ × StableBoundedPoint S) δE,
      ‖q‖ - 1 / 2 ≤ ‖y.1‖ ∧ ‖y.1‖ ≤ ‖q‖ + 1 / 2 := by
    intro y hy
    have h1 := (hball y hy).1
    have h2 := abs_norm_sub_norm_le y.1 q
    have h3 := abs_le.mp (h2.trans h1)
    constructor <;> linarith [h3.1, h3.2]
  -- the two shifted sector memberships
  have hsecH : ∀ y ∈ Metric.closedBall ((q, w) : ℂ × StableBoundedPoint S) δE,
      y.1 ∈ clockSector Th sh := by
    intro y hy
    have h1 := (hball y hy).1
    have hs := stableRem_clockSector_shift hq hThT hsh1 (le_max_right sh 0) hshT
      (by linarith) h1
    have e' : q + (y.1 - q) = y.1 := by ring
    rw [e'] at hs
    exact stableRem_clockSector_mono hs (le_refl Th) (le_max_left sh 0)
      (Real.log_nonneg (by linarith [(hnorm y hy).1]))
  have hsecL : ∀ y ∈ Metric.closedBall ((q, w) : ℂ × StableBoundedPoint S) δE,
      y.1 ∈ clockSector Tl sl := by
    intro y hy
    have h1 := (hball y hy).1
    have hs := stableRem_clockSector_shift hq hTlT hsl1 (le_max_right sl 0) hslT
      (by linarith) h1
    have e' : q + (y.1 - q) = y.1 := by ring
    rw [e'] at hs
    exact stableRem_clockSector_mono hs (le_refl Tl) (le_max_left sl 0)
      (Real.log_nonneg (by linarith [(hnorm y hy).1]))
  -- the pointwise majorant of the remainder on the ball
  have hbound : ∀ y ∈ Metric.closedBall ((q, w) : ℂ × StableBoundedPoint S) δE,
      ‖stableComplexJet Φ C rest y - stableChargeSum (stableJetCoefficient C rest X.coefficient) κ
          (J' + 1) y.1 y.2‖ ≤
        (ch + cl) * ((F1 + F2) * ((1 + ‖q‖) ^ e * ‖Complex.exp (-q)‖ ^ (κ + 1) +
          Real.exp (-(dd * ‖q‖)))) := by
    intro y hy
    have hyn := hnorm y hy
    have hE := stableRem_norm_exp_shift_le (q := q) (q' := y.1) (hball y hy).1
    have hX0 : 0 ≤ (1 + ‖q‖) ^ e * ‖Complex.exp (-q)‖ ^ (κ + 1) := by positivity
    have hY0 : 0 ≤ Real.exp (-(dd * ‖q‖)) := (Real.exp_pos _).le
    have hwin := stableRem_window_cover (J := (J' : ℝ) + 1) (y := ‖y.1‖) hp hx10
      (by linarith [hyn.1]) (by linarith [hyn.2]) (by linarith) (by linarith)
    rcases hwin with ⟨hlo1, hlo2⟩ | ⟨hhi1, hhi2⟩
    · have hb := hL y.1 (hsecL y hy) y.2 (hwH y hy) (J' + 1)
        (by push_cast; linarith) (by push_cast; linarith)
      have hp2 := stableRem_ball_piece (c' := cl) (e := e) (δ' := δl) (dd := dd) (Dm := Dm)
        (x := ‖q‖) (y := ‖y.1‖) (E' := ‖Complex.exp (-y.1)‖) (E0 := ‖Complex.exp (-q)‖)
        (m := κ + 1) (by linarith) (by linarith [hyn.1]) (by linarith [hyn.2]) hcl.le hcle
        hδl.le hddl hδlDm (norm_nonneg _) hE (norm_nonneg _)
      rw [← hF1, ← hF2] at hp2
      have hc := mul_le_mul_of_nonneg_left hp2 hcl.le
      have hmaj := stableRem_majorant (c := cl) (c₀ := ch + cl) (F₁ := F1) (F₂ := F2)
        (X := (1 + ‖q‖) ^ e * ‖Complex.exp (-q)‖ ^ (κ + 1))
        (Y := Real.exp (-(dd * ‖q‖))) hcl.le (by linarith) hF1_0 hF2_0 hX0 hY0
      have hfin : ‖stableComplexJet Φ C rest y - stableChargeSum
          (stableJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2‖ ≤
          cl * ((1 + ‖y.1‖) ^ cl * ‖Complex.exp (-y.1)‖ ^ (κ + 1) +
            Real.exp (-(δl * ‖y.1‖))) := hb
      exact hfin.trans (hc.trans hmaj)
    · have hb := hH y.1 (hsecH y hy) y.2 (hwH y hy) (J' + 1)
        (by push_cast; linarith) (by push_cast; linarith)
      have hp2 := stableRem_ball_piece (c' := ch) (e := e) (δ' := δh) (dd := dd) (Dm := Dm)
        (x := ‖q‖) (y := ‖y.1‖) (E' := ‖Complex.exp (-y.1)‖) (E0 := ‖Complex.exp (-q)‖)
        (m := κ + 1) (by linarith) (by linarith [hyn.1]) (by linarith [hyn.2]) hch.le hce
        hδh.le hddh hδhDm (norm_nonneg _) hE (norm_nonneg _)
      rw [← hF1, ← hF2] at hp2
      have hc := mul_le_mul_of_nonneg_left hp2 hch.le
      have hmaj := stableRem_majorant (c := ch) (c₀ := ch + cl) (F₁ := F1) (F₂ := F2)
        (X := (1 + ‖q‖) ^ e * ‖Complex.exp (-q)‖ ^ (κ + 1))
        (Y := Real.exp (-(dd * ‖q‖))) hch.le (by linarith) hF1_0 hF2_0 hX0 hY0
      have hfin : ‖stableComplexJet Φ C rest y - stableChargeSum
          (stableJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2‖ ≤
          ch * ((1 + ‖y.1‖) ^ ch * ‖Complex.exp (-y.1)‖ ^ (κ + 1) +
            Real.exp (-(δh * ‖y.1‖))) := hb
      exact hfin.trans (hc.trans hmaj)
  -- analyticity of the remainder on the ball and the Cauchy estimate along the layer direction
  have hdiffJ : DifferentiableAt ℂ (fun y => stableComplexJet Φ C rest y) (q, w) :=
    (analyticAt_stableJet C rest (q, w) ⟨hqout, hwBig⟩).differentiableAt
  have hdiffS : DifferentiableAt ℂ (fun y : ℂ × StableBoundedPoint S =>
      stableChargeSum (stableJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2) (q, w) :=
    (analyticAt_stableChargeSum (stableJetCoefficient C rest X.coefficient)
      (fun k j' => stableJetCoefficient_analytic X C rest k j') κ (J' + 1) q w hq0 hwBig).differentiableAt
  have hfA : ∀ y ∈ Metric.closedBall ((q, w) : ℂ × StableBoundedPoint S) δE,
      AnalyticAt ℂ (fun y : ℂ × StableBoundedPoint S => stableComplexJet Φ C rest y -
        stableChargeSum (stableJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2) y := by
    intro y hy
    have hyn := hnorm y hy
    have hyq : y.1 ∈ clockSector Φ.outerThreshold Φ.outerSlope :=
      Φ.sector_margin q hqΦ (Metric.mem_ball.mpr (by
        rw [dist_eq_norm]; linarith [(hball y hy).1]))
    have hyne : y.1 ≠ 0 := by
      intro h0; have h1 := hyn.1; rw [h0, norm_zero] at h1; linarith
    exact (analyticAt_stableJet C rest y ⟨hyq, hwB2 y hy⟩).sub
      (analyticAt_stableChargeSum (stableJetCoefficient C rest X.coefficient)
        (fun k j' => stableJetCoefficient_analytic X C rest k j') κ (J' + 1) y.1 y.2 hyne
        (hwB2 y hy))
  have hcau := stableRem_norm_fderiv (w := ((q, w) : ℂ × StableBoundedPoint S))
    (f := fun y : ℂ × StableBoundedPoint S => stableComplexJet Φ C rest y -
      stableChargeSum (stableJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2)
    hδE0 hfA hbound (stableDirection v)
  have hfD : fderiv ℂ (fun y : ℂ × StableBoundedPoint S => stableComplexJet Φ C rest y -
      stableChargeSum (stableJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2) (q, w)
      (stableDirection v) = fderiv ℂ (fun y => stableComplexJet Φ C rest y) (q, w)
        (stableDirection v) - fderiv ℂ (fun y : ℂ × StableBoundedPoint S =>
        stableChargeSum (stableJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2) (q, w)
        (stableDirection v) := by
    rw [(hdiffJ.hasFDerivAt.fun_sub hdiffS.hasFDerivAt).fderiv, sub_apply]
  have hcd : ∀ k j', DifferentiableAt ℂ (stableJetCoefficient C rest X.coefficient k j') w :=
    fun k j' => ((stableJetCoefficient_analytic X C rest k j') w hwBig).differentiableAt
  have hline : fderiv ℂ (fun y : ℂ × StableBoundedPoint S =>
      stableChargeSum (stableJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2) (q, w)
      (stableDirection v) = stableChargeSum (stableJetCoefficient C (j :: rest) X.coefficient) κ
        (J' + 1) q w + (v.1 : ℂ) * ∑ k ∈ Finset.range (κ + 1), Complex.exp (-(k : ℂ) * q) *
          (-(J' : ℂ) * stableJetCoefficient C rest X.coefficient k J' w * q⁻¹ ^ (J' + 1)) := by
    have hfun : (fun ζ : ℂ => (fun y : ℂ × StableBoundedPoint S => stableChargeSum
        (stableJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2)
          ((q, w) + ζ • stableDirection v)) =
        fun t : ℂ => stableChargeSum (stableJetCoefficient C rest X.coefficient) κ (J' + 1)
          (q + t * (v.1 : ℂ)) (w + t • stableBoundedDirection v) := by
      funext t; rfl
    rw [← stableRem_deriv_line hdiffS, hfun]
    exact stableRem_chargeSum_line (stableJetCoefficient C rest X.coefficient) hcd κ J' q
      (v.1 : ℂ) hq0 (stableBoundedDirection v)
  have hjet : stableComplexJet Φ C (j :: rest) (q, w) =
      fderiv ℂ (fun y => stableComplexJet Φ C rest y) (q, w) (stableDirection v) := rfl
  have hWd : stableComplexJet Φ C (j :: rest) (q, w) -
      stableChargeSum (stableJetCoefficient C (j :: rest) X.coefficient) κ (J' + 1) q w =
      fderiv ℂ (fun y : ℂ × StableBoundedPoint S => stableComplexJet Φ C rest y -
        stableChargeSum (stableJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2) (q, w)
        (stableDirection v) + (v.1 : ℂ) * ∑ k ∈ Finset.range (κ + 1),
          Complex.exp (-(k : ℂ) * q) *
            (-(J' : ℂ) * stableJetCoefficient C rest X.coefficient k J' w * q⁻¹ ^ (J' + 1)) := by
    rw [hjet, hfD, hline]; ring
  -- size of the boundary sum
  have hBs := stableRem_boundary_le (stableJetCoefficient C rest X.coefficient) w κ J' G p
    hG.le hp.le hGp (fun k hk => hGev k hk J' w hwlib) q (by linarith)
    (by linarith [hqT, hT10]) hJ2
  have hhalf : (1 / 2 : ℝ) ^ (J' + 1) ≤ Real.exp (-(p / 4 * ‖q‖)) := by
    refine (stableRem_half_pow_le_exp (J' + 1)).trans (Real.exp_le_exp.mpr ?_)
    push_cast at hJ1 ⊢
    linarith
  have hddq : Real.exp (-(p / 4 * ‖q‖)) ≤ Real.exp (-(dd * ‖q‖)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right (show dd ≤ p / 4 by linarith) (norm_nonneg q)
    linarith
  have hBsY : ‖∑ k ∈ Finset.range (κ + 1), Complex.exp (-(k : ℂ) * q) *
          (-(J' : ℂ) * stableJetCoefficient C rest X.coefficient k J' w * q⁻¹ ^ (J' + 1))‖ ≤
        ((κ : ℝ) + 1) * Real.exp (-(dd * ‖q‖)) :=
    hBs.trans (mul_le_mul_of_nonneg_left (hhalf.trans hddq) (by positivity))
  have hBfin : ‖(v.1 : ℂ)‖ * ‖∑ k ∈ Finset.range (κ + 1), Complex.exp (-(k : ℂ) * q) *
          (-(J' : ℂ) * stableJetCoefficient C rest X.coefficient k J' w * q⁻¹ ^ (J' + 1))‖ ≤
        β * Real.exp (-(dd * ‖q‖)) := by
    rw [hβ]
    have := mul_le_mul_of_nonneg_left hBsY (norm_nonneg (v.1 : ℂ))
    linarith [this]
  have hcauα : ‖fderiv ℂ (fun y : ℂ × StableBoundedPoint S => stableComplexJet Φ C rest y -
      stableChargeSum (stableJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2) (q, w)
      (stableDirection v)‖ ≤ α * ((1 + ‖q‖) ^ e * ‖Complex.exp (-q)‖ ^ (κ + 1) +
        Real.exp (-(dd * ‖q‖))) := by
    refine hcau.trans (le_of_eq ?_)
    rw [hα]; ring
  have hXX : (1 + ‖q‖) ^ e * ‖Complex.exp (-q)‖ ^ (κ + 1) ≤
      (1 + ‖q‖) ^ cout * ‖Complex.exp (-q)‖ ^ (κ + 1) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) hcoutE)
      (by positivity)
  have hXpos : 0 ≤ (1 + ‖q‖) ^ e * ‖Complex.exp (-q)‖ ^ (κ + 1) := by positivity
  rw [hWd]
  calc ‖fderiv ℂ (fun y : ℂ × StableBoundedPoint S => stableComplexJet Φ C rest y -
          stableChargeSum (stableJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2) (q, w)
          (stableDirection v) + (v.1 : ℂ) * ∑ k ∈ Finset.range (κ + 1),
            Complex.exp (-(k : ℂ) * q) *
              (-(J' : ℂ) * stableJetCoefficient C rest X.coefficient k J' w * q⁻¹ ^ (J' + 1))‖
      ≤ ‖fderiv ℂ (fun y : ℂ × StableBoundedPoint S => stableComplexJet Φ C rest y -
          stableChargeSum (stableJetCoefficient C rest X.coefficient) κ (J' + 1) y.1 y.2) (q, w)
          (stableDirection v)‖ + ‖(v.1 : ℂ) * ∑ k ∈ Finset.range (κ + 1),
            Complex.exp (-(k : ℂ) * q) *
              (-(J' : ℂ) * stableJetCoefficient C rest X.coefficient k J' w * q⁻¹ ^ (J' + 1))‖ :=
        norm_add_le _ _
    _ ≤ α * ((1 + ‖q‖) ^ e * ‖Complex.exp (-q)‖ ^ (κ + 1) + Real.exp (-(dd * ‖q‖))) +
          β * Real.exp (-(dd * ‖q‖)) := by
        refine add_le_add hcauα ?_
        rw [norm_mul]; exact hBfin
    _ ≤ (α + β) * ((1 + ‖q‖) ^ e * ‖Complex.exp (-q)‖ ^ (κ + 1) +
          Real.exp (-(dd * ‖q‖))) := by
        nlinarith [mul_nonneg hβ0 hXpos]
    _ ≤ cout * ((1 + ‖q‖) ^ cout * ‖Complex.exp (-q)‖ ^ (κ + 1) +
          Real.exp (-(dd * ‖q‖))) := by
        apply mul_le_mul hcoutA (by linarith) (by positivity) hcout0.le

/-- The remainder bound for every ambient word, for the stable library box shrunk by `μ`. -/
private theorem stableDerivedWord {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    {a : ℕ} {K : ScalarKernel a} (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (κ : ℕ) (word : List (Fin a)) :
    ∀ μ : ℝ, 0 < μ → ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ →
      ∃ T s δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ q ∈ clockSector T s,
        ∀ w ∈ stableBoundedBox S (B.inputRadius - μ) (B.parameterRadius - μ),
        ∀ J : ℕ, p * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖q‖ →
          ‖stableComplexJet Φ C word (q, w) -
              stableChargeSum (stableJetCoefficient C word X.coefficient) κ J q w‖ ≤
            c * ((1 + ‖q‖) ^ c * ‖Complex.exp (-q)‖ ^ (κ + 1) + Real.exp (-(δ * ‖q‖))) := by
  induction word with
  | nil =>
      intro μ hμ
      obtain ⟨p₀, hp₀, hX⟩ := X.remainder κ
      refine ⟨p₀, hp₀, fun p hp hpp => ?_⟩
      obtain ⟨T, s, δ, c, hδ, hc, hcl⟩ := hX p hp hpp
      refine ⟨T, s, δ, c, hδ, hc, fun q hq w hw J h1 h2 => ?_⟩
      have hwB : w ∈ stableBoundedBox S B.inputRadius B.parameterRadius :=
        stableBoundedBox_shrink_subset S (by linarith [B.input_positive])
          (by linarith [B.parameter_positive]) hw
      exact hcl q hq w hwB J h1 h2
  | cons j rest ih =>
      intro μ hμ
      obtain ⟨p₁, hp₁, hP₁⟩ := ih (μ / 2) (by linarith)
      obtain ⟨G, hG, hGev⟩ := stableDerivedGevrey X C rest κ
      refine ⟨min (10 * p₁ / 11) (1 / (4 * G)), lt_min (by positivity) (by positivity),
        fun p hp hpp => ?_⟩
      have hpA : p ≤ 10 * p₁ / 11 := le_trans hpp (min_le_left _ _)
      have hpG : p ≤ 1 / (4 * G) := le_trans hpp (min_le_right _ _)
      have hGp : G * p ≤ 1 / 4 := by
        have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * G)).mp hpG
        nlinarith
      exact stableDerivedStep X C κ j rest μ hμ p₁ G hp₁ hG hGev hP₁ p hp hpA hGp

end StableDerivedRemainderAux

/- Proof sketch. Induction on `word`. Nil: `X.remainder K` (`stableComplexJet [] = uncurry Φ.output`,
`stableJetCoefficient C [] c = c`; the shrunk box lies in the library box). Step `j :: rest` with direction
`v := stableDirection (C.layout (Pi.single j 1))`: the induction hypothesis on the box shrunk by `μ / 2` with
proportions up to `p₁`; for a centre `(q, w)` with `q` deep in the sector and `w` in the box shrunk by `μ`, the
closed disk of radius `ρ := min 1 (μ / 2) / (1 + ‖v‖)` in the direction `v` stays in the sector (thresholds raised
by `2`, `log ‖·‖` moves by `≤ 1`) and in the `μ/2`-box. For `q'` in that disk and the fixed `J ∈ [p|q|/2, p|q|]`,
`J` lies in the window of one of the two proportions `1.1 p`, `p / 1.5` at `q'` once `|q| ≥ 100`
(`(J : ℝ) / ‖q'‖ ∈ [p/2.2, 1.1 p]`). One-variable Cauchy (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`
on `t ↦ D (center + t v)`, `D := stableComplexJet rest - stableChargeSum (rest-coefficients) K J`) bounds the
directional derivative by the remainder bound on the disk over `ρ`. The directional derivative of
`stableChargeSum c K J` is `stableChargeSum (stableChargeDerivative v c) K J` plus the boundary term
`v.1 ∑_k e^{-kq} (1 - J) c(k,J-1) q^{-J}` (differentiate `e^{-kq} q^{-j}`; reindex `j ↦ j + 1`);
by the Gevrey bound of the rest-coefficients on the doubled box (`exists_stableJetCoefficient_gevrey`, proved
for every word) it is `≤ C (1+|q|)^K G^J J! |q|^{-J} ≤ C (1+|q|)^K (G p)^J ≤ C' exp (-c |q|)` for `p ≤ p₀ ≤ 1 / (2 G)`
and `J ≥ p|q|/2`. Take `p₀ := min p₁ (1 / (2 G)) / 1.1`, decay the minimum of the two, constants the sum. -/
/-- Every ambient derivative of the passage output has the charge description of the derived coefficients,
on the library box shrunk by any fixed margin, for every proportion up to a fixed one.
Source: `07-regular.tex:425–431`. -/
theorem StableChargeDescription.derived_remainder (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {μ : ℝ} (hμ : 0 < μ) (K : ℕ) :
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ threshold slope decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q ∈ clockSector threshold slope,
        ∀ w ∈ stableBoundedBox S (B.inputRadius - μ) (B.parameterRadius - μ),
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖stableComplexJet Φ C word (q, w) -
              stableChargeSum (stableJetCoefficient C word X.coefficient) K J q w‖ ≤
            constant * ((1 + ‖q‖) ^ constant * ‖Complex.exp (-q)‖ ^ (K + 1) +
              Real.exp (-(decay * ‖q‖))) := by
  exact stableDerivedWord X C K word μ hμ

end Hilbert16.OneRateLayers
