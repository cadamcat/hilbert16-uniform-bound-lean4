import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.AdditiveB.FormalParts
import Hilbert16.AdditiveB.LateralDefs
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.AdditiveB.Pending.DerivDoubledBall
import Hilbert16.AdditiveB.Pending.FormalTaylorPure
import Hilbert16.AdditiveB.Pending.MajorantComposition
import Hilbert16.AdditiveB.Pending.MajorantEvalClosed
import Hilbert16.AdditiveB.Pending.ResidualFieldCauchy
import Hilbert16.AdditivePrimitives.JetCauchy
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowState
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.PrimitiveModels
/-! # Uniform bounds of the formal defects on small disks of `h` -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Let `c := residualFormalCoeffs S = F.coefficient`, `f₀ := F.fastRadius`, and
`m₀` the fixed side of `r` (`r = .left m₀` or `.right n₀`); the block is the union over the finitely
many `m' ≤ m₀` (resp. `n' ≤ n₀`) of the indices of the requests `.left m'` (resp. `.right n'`).
Put `K₁ := max` over these requests of `F.tailConstant true r' 0`, `F.tailConstant false r' 0` and `1`,
and `K₂ := 4 K₁`.
(1) Single coefficients: for `μ` in the block, `β_j μ := F.formalMajorant kind r' 0 j ν`
(`μ = r'.index ν`) bounds `‖c kind μ j x‖` on the `4`-fold box (`F.formal_majorizes`, entry with
`stateOrder = 0`), with `Σ_ν β_j f₀^|ν| ≤ K₁^(j+1) j!`. On the `2`-fold box the Euler and state
derivatives are bounded by Cauchy from the `4`-fold box: `formalEuler` by `C_E β_j μ`
(scaling `exp (r_i s)` with `|s| ≤ log 2 / (1 + max |r_i|)` keeps the profiles in the `4`-fold box),
`formalStateDeriv` by `(1 / F.ordinaryRadius) β_j μ` (`norm_deriv_le_of_doubled_ball`,
AdditiveB/Pending/DerivDoubledBall.lean; jets by `norm_complexProfileJet_le`, AdditivePrimitives/JetCauchy.lean).
(2) For `‖h‖ ≤ 1 / (K₂ J)` and `j < J`: `‖h‖^j K₁^(j+1) j! ≤ K₁ (j / (4 J))^j ≤ K₁ 4^(-j)`, so the
truncations satisfy `Σ_ν f₀^|ν| ‖(trunc …).eval h‖ ≤ 2 K₁`, uniformly in `J` (same with the
derivative factors and an extra `j ≤ J` absorbed by `‖h‖ j ≤ 1/K₂`). The truncated transformation
vanishes at `μ = 0` (`c true 0 j = 0`: the zero index is balanced), so on the fast radius
`f := min f₀ (…)` small enough its majorant sum is below the state room of the field majorant.
(3) Evaluation at `h` is a ring hom: the defect's value is the complex composition / convolution
of the evaluated truncations, bounded coefficientwise by `residualCompositionMajorant` with the
formal field majorant (`‖residualFormalTaylor S x α‖ ≤ residualFieldMajorant S α` on the `4`-fold box,
which lies in half the field's boxes by `hFρ`, `hFo`: the Cauchy
argument of `norm_additiveBFieldTaylor_le` at the formal arguments, pure increments `0` by
`residualFormalTaylor_pure`) and by `residualDriftMajorant`; `eval_residualComposition_le` /
`sum_coeff_mul_le_eval` bound the coefficient at `μ` by the value of the majorant series at `f`
divided by `f ^ |μ|`. All terms together give `C Λ ^ |μ|` with `Λ := 1 / f`. -/
private lemma ringFastPolynomial_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    {n : ℕ} (f : R →+* S) (N : ℕ) (c : (Fin n → ℕ) → R) :
    MvPolynomial.map f (ringFastPolynomial N c) =
      ringFastPolynomial N (fun μ => f (c μ)) := by
  classical
  simp [ringFastPolynomial]

private lemma eval_ringCompositionCoefficient {n : ℕ}
    (F : (Fin (n + 1) → ℕ) → Polynomial ℂ)
    (t : (Fin n → ℕ) → Polynomial ℂ) (μ : Fin n → ℕ) (h : ℂ) :
    (ringCompositionCoefficient F t μ).eval h =
      ringCompositionCoefficient (fun α => (F α).eval h) (fun ν => (t ν).eval h) μ := by
  classical
  let N := additiveFastDegree μ
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let f : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom h
  let φ : MvPolynomial (Fin n) (Polynomial ℂ) →+* MvPolynomial (Fin n) ℂ :=
    MvPolynomial.map f
  let P := ringFastPolynomial N F
  let T := ringFastPolynomial N t
  let g : Fin (n + 1) → MvPolynomial (Fin n) (Polynomial ℂ) := fun i =>
    if hi : i.val < n then MvPolynomial.X ⟨i.val, hi⟩ else T
  let g' : Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun i =>
    if hi : i.val < n then MvPolynomial.X ⟨i.val, hi⟩
    else ringFastPolynomial N (fun ν => (t ν).eval h)
  have hfP : MvPolynomial.map f P = ringFastPolynomial N (fun α => (F α).eval h) := by
    simpa [f, P] using ringFastPolynomial_map f N F
  have hfT : φ T = ringFastPolynomial N (fun ν => (t ν).eval h) := by
    simpa [f, φ, T] using ringFastPolynomial_map f N t
  have hg : ∀ i, φ (g i) = g' i := by
    intro i
    by_cases hi : i.val < n
    · simp [g, g', φ, hi]
    · simpa [g, g', φ, hi, T] using hfT
  have hmap : φ (MvPolynomial.eval₂Hom MvPolynomial.C g P) =
      MvPolynomial.eval₂Hom MvPolynomial.C g'
        (MvPolynomial.map f P) := by
    calc
      φ (MvPolynomial.eval₂Hom MvPolynomial.C g P) =
          MvPolynomial.eval₂Hom (φ.comp MvPolynomial.C) (fun i => φ (g i)) P :=
            MvPolynomial.map_eval₂Hom MvPolynomial.C g φ P
      _ = MvPolynomial.eval₂Hom (φ.comp MvPolynomial.C) g' P := by
        apply MvPolynomial.eval₂Hom_congr
        · rfl
        · exact funext hg
        · rfl
      _ = MvPolynomial.eval₂Hom MvPolynomial.C g' (MvPolynomial.map f P) := by
        change MvPolynomial.eval₂ ((MvPolynomial.map f).comp MvPolynomial.C) g' P = _
        exact MvPolynomial.eval₂_map_comp_C f g' P
  change f ((MvPolynomial.eval₂Hom MvPolynomial.C g P).coeff m) =
    (MvPolynomial.eval₂Hom MvPolynomial.C g'
      (ringFastPolynomial N (fun α => (F α).eval h))).coeff m
  calc
    f ((MvPolynomial.eval₂Hom MvPolynomial.C g P).coeff m) =
        (φ (MvPolynomial.eval₂Hom MvPolynomial.C g P)).coeff m := by
          symm
          exact MvPolynomial.coeff_map f _ m
    _ = (MvPolynomial.eval₂Hom MvPolynomial.C g'
        (MvPolynomial.map f P)).coeff m := by rw [hmap]
    _ = (MvPolynomial.eval₂Hom MvPolynomial.C g'
        (ringFastPolynomial N (fun α => (F α).eval h))).coeff m := by rw [hfP]

private lemma eval_ringConvolutionCoefficient {n : ℕ}
    (a b : (Fin n → ℕ) → Polynomial ℂ) (μ : Fin n → ℕ) (h : ℂ) :
    (ringConvolutionCoefficient a b μ).eval h =
      ringConvolutionCoefficient (fun ν => (a ν).eval h) (fun ν => (b ν).eval h) μ := by
  classical
  let N := additiveFastDegree μ
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let f : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom h
  let A := ringFastPolynomial N a
  let B := ringFastPolynomial N b
  change f ((A * B).coeff m) =
    (ringFastPolynomial N (fun ν => f (a ν)) *
      ringFastPolynomial N (fun ν => f (b ν))).coeff m
  calc
    f ((A * B).coeff m) = (MvPolynomial.map f (A * B)).coeff m := by
      symm
      exact MvPolynomial.coeff_map f _ m
    _ = (ringFastPolynomial N (fun ν => (a ν).eval h) *
        ringFastPolynomial N (fun ν => (b ν).eval h)).coeff m := by
      rw [map_mul, ringFastPolynomial_map, ringFastPolynomial_map]
      simp [f]

private theorem sum_coeff_mul_le_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (hP : ∀ a, 0 ≤ P.coeff a)
    (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (s : Finset (Fin n →₀ ℕ)) :
    ∑ a ∈ s, P.coeff a * ∏ j, y j ^ a j ≤ MvPolynomial.eval y P := by
  have hterm : ∀ a : Fin n →₀ ℕ, 0 ≤ P.coeff a * ∏ j, y j ^ a j := by
    intro a
    refine mul_nonneg (hP a) ?_
    exact Finset.prod_nonneg fun j _ => pow_nonneg (hy j) (a j)
  have hdrop :
      ∑ a ∈ s ∩ P.support, P.coeff a * ∏ j, y j ^ a j =
        ∑ a ∈ s, P.coeff a * ∏ j, y j ^ a j := by
    refine Finset.sum_subset Finset.inter_subset_left ?_
    intro a ha hnot
    have ha0 : P.coeff a = 0 :=
      MvPolynomial.notMem_support_iff.mp fun hmem => hnot (Finset.mem_inter.mpr ⟨ha, hmem⟩)
    rw [ha0, zero_mul]
  rw [← hdrop, MvPolynomial.eval_eq']
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right ?_
  intro a _ _
  exact hterm a

private lemma factorial_le_pow_of_lt {j J : ℕ} (hj : j < J) :
    (j.factorial : ℝ) ≤ (J : ℝ) ^ j := by
  have h1 : j.factorial ≤ j ^ j := Nat.factorial_le_pow j
  have h2 : j ^ j ≤ J ^ j := Nat.pow_le_pow_left (by omega) j
  have h3 : j.factorial ≤ J ^ j := h1.trans h2
  exact_mod_cast h3

private lemma geomSum_quarter_le_two (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j ≤ 2 := by
  have hmul : (∑ i ∈ Finset.range J, (1 / 4 : ℝ) ^ i) * (1 - 1 / 4) = 1 - (1 / 4 : ℝ) ^ J :=
    geom_sum_mul_neg (1 / 4 : ℝ) J
  have hpos : (0 : ℝ) < 1 - 1 / 4 := by norm_num
  have hpow : 0 ≤ (1 / 4 : ℝ) ^ J := by positivity
  have hnum : 1 - (1 / 4 : ℝ) ^ J ≤ 1 := by linarith
  have hle : ∑ i ∈ Finset.range J, (1 / 4 : ℝ) ^ i ≤ (1 - 1 / 4)⁻¹ := by
    calc ∑ i ∈ Finset.range J, (1 / 4 : ℝ) ^ i
        = (∑ i ∈ Finset.range J, (1 / 4 : ℝ) ^ i) * ((1 - 1 / 4) * (1 - 1 / 4)⁻¹) := by
          rw [mul_inv_cancel₀ hpos.ne', mul_one]
      _ = ((∑ i ∈ Finset.range J, (1 / 4 : ℝ) ^ i) * (1 - 1 / 4)) * (1 - 1 / 4)⁻¹ := by rw [mul_assoc]
      _ = (1 - (1 / 4 : ℝ) ^ J) * (1 - 1 / 4)⁻¹ := by rw [hmul]
      _ ≤ 1 * (1 - 1 / 4)⁻¹ := mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hpos.le)
      _ = (1 - 1 / 4)⁻¹ := by rw [one_mul]
  have hinv : ((1 : ℝ) - 1 / 4)⁻¹ ≤ 2 := by norm_num
  exact hle.trans hinv

private lemma norm_residualTruncation_eval_le (c : ℕ → ℂ) (J : ℕ) (h : ℂ) (B K : ℝ)
    (hB : 0 ≤ B) (hK : 0 < K)
    (hc : ∀ j < J, ‖c j‖ ≤ B * K ^ (j + 1) * (j.factorial : ℝ))
    (h_h : ‖h‖ ≤ 1 / (4 * K * (J : ℝ))) (hJ : 1 ≤ J) :
    ‖(residualTruncation c J).eval h‖ ≤ 2 * B * K := by
  have htr : (residualTruncation c J).eval h = ∑ j ∈ Finset.range J, c j * h ^ j := by
    simp [residualTruncation, Polynomial.eval_finsetSum]
  rw [htr]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range J,
      ‖c j * h ^ j‖ ≤ B * K * (1 / 4 : ℝ) ^ j := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [norm_mul, norm_pow]
    have hcj := hc j hj
    have hhj : ‖h‖ ^ j ≤ (1 / (4 * K * (J : ℝ))) ^ j :=
      pow_le_pow_left₀ (norm_nonneg h) h_h j
    have hjfac := factorial_le_pow_of_lt hj
    have hJpos : (0 : ℝ) < (J : ℝ) := by positivity
    have h4KJ : (0 : ℝ) < 4 * K * (J : ℝ) := by positivity
    have hpow_nonneg : (0 : ℝ) ≤ ‖h‖ ^ j := by positivity
    have hBK_nonneg : (0 : ℝ) ≤ B * K ^ (j + 1) * (j.factorial : ℝ) := by positivity
    have hstep1 := mul_le_mul_of_nonneg_right hcj hpow_nonneg
    have hstep2 := mul_le_mul_of_nonneg_left hhj hBK_nonneg
    calc ‖c j‖ * ‖h‖ ^ j
        ≤ (B * K ^ (j + 1) * (j.factorial : ℝ)) * (1 / (4 * K * (J : ℝ))) ^ j :=
          hstep1.trans hstep2
      _ = (B * K) * (K ^ j * (j.factorial : ℝ)) * (1 / (4 * K * (J : ℝ))) ^ j := by
          have : K ^ (j + 1) = K * K ^ j := by ring
          rw [this]
          ring
      _ = (B * K) * (K ^ j * (1 / (4 * K * (J : ℝ))) ^ j) * (j.factorial : ℝ) := by ring
      _ = (B * K) * ((K * (1 / (4 * K * (J : ℝ)))) ^ j) * (j.factorial : ℝ) := by
          rw [← mul_pow]
      _ = (B * K) * ((1 / (4 * (J : ℝ))) ^ j) * (j.factorial : ℝ) := by
          have : K * (1 / (4 * K * (J : ℝ))) = 1 / (4 * (J : ℝ)) := by
            field_simp
          rw [this]
      _ = (B * K) * (1 / 4 : ℝ) ^ j * ((1 / (J : ℝ)) ^ j * (j.factorial : ℝ)) := by
          have : (1 / (4 * (J : ℝ))) ^ j = (1 / 4 : ℝ) ^ j * (1 / (J : ℝ)) ^ j := by
            rw [← mul_pow]
            congr 1
            ring
          rw [this]
          ring
      _ ≤ (B * K) * (1 / 4 : ℝ) ^ j * ((1 / (J : ℝ)) ^ j * (J : ℝ) ^ j) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul_of_nonneg_left hjfac (by positivity)
      _ = (B * K * (1 / 4 : ℝ) ^ j) * 1 := by
          have : (1 / (J : ℝ)) ^ j * (J : ℝ) ^ j = 1 := by
            rw [← mul_pow, one_div, inv_mul_cancel₀ hJpos.ne', one_pow]
          rw [this]
      _ = B * K * (1 / 4 : ℝ) ^ j := by ring
  calc ∑ j ∈ Finset.range J, ‖c j * h ^ j‖
      ≤ ∑ j ∈ Finset.range J, (B * K * (1 / 4 : ℝ) ^ j) :=
        Finset.sum_le_sum hterm
    _ = B * K * ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j := by
        rw [← Finset.mul_sum]
    _ ≤ B * K * 2 :=
        mul_le_mul_of_nonneg_left (geomSum_quarter_le_two J) (by positivity)
    _ = 2 * B * K := by ring

private def finsetIic {k : ℕ} (m : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun i => Finset.range (m i + 1)

private lemma mem_finsetIic_iff {k : ℕ} (m m' : Fin k → ℕ) :
    m' ∈ finsetIic m ↔ m' ≤ m := by
  dsimp [finsetIic]
  rw [Fintype.mem_piFinset]
  constructor
  · intro h i
    have hi := h i
    rw [Finset.mem_range] at hi
    exact Nat.le_of_lt_succ hi
  · intro hm i
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (hm i)

private lemma append_residualParts {S : AdditiveBSpec} (μ : AdditiveFastIndex S) :
    Fin.append (residualLeftPart μ) (residualRightPart μ) = μ := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [residualLeftPart]
  · simp [residualRightPart]

private lemma eval_residualFormalDefect (S : AdditiveBSpec) (c : AdditiveBFormalArray S) (J : ℕ)
    (μ : AdditiveFastIndex S) (x : AdditiveBSlowArguments S) (h : ℂ) :
    (residualFormalDefect S c J μ x).eval h =
      h * (residualTruncation
          (fun j => formalEuler S (c true μ j) x - (j : ℂ) * c true μ j x) J).eval h +
        ((additiveImbalance S μ : ℂ) *
            (1 + formalProfiles S x (Fin.last S.slow.count)) +
          (additiveFastPower S μ : ℂ) * h) *
          (residualTruncation (fun j => c true μ j x) J).eval h -
        ringCompositionCoefficient (fun α => residualFormalTaylor S x α)
          (fun ν => (residualTruncation (fun j => c true ν j x) J).eval h) μ +
        ringConvolutionCoefficient
          (fun ν => (residualTruncation (fun j => formalStateDeriv S (c true ν j) x) J).eval h)
          (fun ν => (residualTruncation (fun j => c false ν j x) J).eval h) μ := by
  unfold residualFormalDefect
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [eval_ringCompositionCoefficient, eval_ringConvolutionCoefficient]
  simp only [Polynomial.eval_C]

private lemma eval_residualFormalDriftDefect (S : AdditiveBSpec) (c : AdditiveBFormalArray S) (J : ℕ)
    (μ : AdditiveFastIndex S) (x : AdditiveBSlowArguments S) (h : ℂ) :
    (residualFormalDriftDefect S c J μ x).eval h =
      (residualTruncation (fun j => c false μ j x) J).eval h -
        ringCompositionCoefficient (fun α => residualFormalTaylor S x α)
          (fun ν => (residualTruncation (fun j => c true ν j x) J).eval h) μ := by
  unfold residualFormalDriftDefect
  simp only [Polynomial.eval_sub]
  rw [eval_ringCompositionCoefficient]
  simp only [Polynomial.eval_C]

private lemma ringFastPolynomial_coeff {R : Type*} [CommSemiring R] {n : ℕ}
    (N : ℕ) (c : (Fin n → ℕ) → R) (m : Fin n →₀ ℕ) :
    (ringFastPolynomial N c).coeff m =
      if ∑ i, m i ≤ N then c (fun i => m i) else 0 := by
  classical
  let S_fin : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let e (μ : Fin n → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  change (∑ μ ∈ S_fin, MvPolynomial.monomial (e μ) (c (fun i => (μ i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hN : (∑ i, m i) ≤ N
  · simp only [hN, ↓reduceIte]
    have hmcoord (i : Fin n) : m i ≤ N := by
      calc m i ≤ ∑ j : Fin n, m j :=
            Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        _ ≤ N := hN
    let μm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmcoord i)⟩
    have hmem : μm ∈ S_fin := by
      simp only [S_fin, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [μm] using hN
    have hexp : e μm = m := by
      ext i
      simp [e, μm, Finsupp.equivFunOnFinite]
    have huniq {μ : Fin n → Fin (N + 1)} (he : e μ = m) : μ = μm := by
      funext i
      apply Fin.ext
      have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
      simpa [e, Finsupp.equivFunOnFinite, μm] using hi
    rw [Finset.sum_eq_single μm]
    · simp [hexp, μm]
    · intro μ _ hne
      have hnot : e μ ≠ m := fun he => hne (huniq he)
      simp [hnot]
    · intro hnot
      exact (hnot hmem).elim
  · simp only [hN, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro μ hμ
    have hμN : (∑ i, (μ i).val) ≤ N := by simpa [S_fin] using hμ
    have hnot : e μ ≠ m := by
      intro he
      have hcoord (i : Fin n) : (μ i).val = m i := by
        have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
        simpa [e, Finsupp.equivFunOnFinite] using hi
      have hsum : (∑ i : Fin n, (μ i).val) = ∑ i, m i :=
        Finset.sum_congr rfl (fun i _ => hcoord i)
      rw [hsum] at hμN
      exact hN hμN
    simp [hnot]

private lemma ringFastPolynomial_coeff_of_degree_le {R : Type*} [CommSemiring R] {n : ℕ}
    (N : ℕ) (c : (Fin n → ℕ) → R) (e : Fin n → ℕ)
    (he : additiveFastDegree e ≤ N) :
    (ringFastPolynomial N c).coeff (Finsupp.equivFunOnFinite.symm e) = c e := by
  rw [ringFastPolynomial_coeff]
  have h : (∑ i, (Finsupp.equivFunOnFinite.symm e) i) ≤ N := by
    simpa [additiveFastDegree] using he
  simp only [h, ↓reduceIte]
  rfl

private lemma eval₂Hom_fastLast_monomial_ring {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) (ν : Fin (n + 1) →₀ ℕ) (c : R) :
    MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (n + 1) => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
        (MvPolynomial.monomial ν c) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))) c *
        P ^ ν (Fin.last n) := by
  classical
  let f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
  let g : Fin (n + 1) → MvPolynomial (Fin n) R :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
  have hcast (i : Fin n) : g (Fin.castSucc i) = MvPolynomial.X i := by
    dsimp [g]
    split_ifs with h
    · rfl
    · exact (h i.isLt).elim
  have hlast : g (Fin.last n) = P := by
    dsimp [g]
    split_ifs with h
    · exact (lt_irrefl n h).elim
    · rfl
  have hmon : MvPolynomial.monomial f c =
      MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i) := by
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype f (fun i e => MvPolynomial.X i ^ e) (by intro i; simp)]
    simp [f, Finsupp.equivFunOnFinite]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
        MvPolynomial.C c * (∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i)) *
          P ^ ν (Fin.last n) := by
      rw [MvPolynomial.eval₂Hom_monomial]
      rw [Finsupp.prod_fintype ν (fun i k => g i ^ k) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp only [hcast, hlast]
      ac_rfl
    _ = MvPolynomial.monomial f c * P ^ ν (Fin.last n) := by rw [← hmon]

private lemma coeff_mul_congr_of_le {R : Type*} [CommSemiring R] {n : ℕ}
    {P₁ P₂ Q₁ Q₂ : MvPolynomial (Fin n) R} {m : Fin n →₀ ℕ}
    (hP : ∀ p ≤ m, P₁.coeff p = P₂.coeff p)
    (hQ : ∀ p ≤ m, Q₁.coeff p = Q₂.coeff p) :
    (P₁ * Q₁).coeff m = (P₂ * Q₂).coeff m := by
  classical
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx_eq : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
  have hx1 : x.1 ≤ m := hx_eq ▸ le_self_add
  have hx2 : x.2 ≤ m := hx_eq ▸ le_add_self
  rw [hP x.1 hx1, hQ x.2 hx2]

private lemma coeff_pow_congr_of_le {R : Type*} [CommSemiring R] {n : ℕ}
    {T₁ T₂ : MvPolynomial (Fin n) R} {m : Fin n →₀ ℕ}
    (hT : ∀ p ≤ m, T₁.coeff p = T₂.coeff p) :
    ∀ (k : ℕ) {p : Fin n →₀ ℕ}, p ≤ m → (T₁ ^ k).coeff p = (T₂ ^ k).coeff p := by
  intro k
  induction k with
  | zero => intro p _; simp
  | succ k ih =>
    intro p hp
    rw [pow_succ, pow_succ]
    exact coeff_mul_congr_of_le (fun q hq => ih (hq.trans hp)) (fun q hq => hT q (hq.trans hp))

private lemma coeff_pow_succ_zero_of_coeff_zero {R : Type*} [CommSemiring R] {n : ℕ}
    {T : MvPolynomial (Fin n) R} (hT0 : T.coeff 0 = 0) (k' : ℕ) :
    (T ^ (k' + 1)).coeff 0 = 0 := by
  induction k' with
  | zero => simpa using hT0
  | succ k' ih =>
    rw [pow_succ T (k' + 1), MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx_eq : x.1 + x.2 = 0 := Finset.mem_antidiagonal.mp hx
    have hx1 : x.1 = 0 := by
      ext i
      have h1 := congrFun (congrArg DFunLike.coe hx_eq) i
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
      omega
    rw [hx1, ih, zero_mul]

private lemma coeff_pow_congr_of_lt_of_coeff_zero {R : Type*} [CommSemiring R] {n : ℕ}
    {T₁ T₂ : MvPolynomial (Fin n) R} {m : Fin n →₀ ℕ}
    (hT0 : T₁.coeff 0 = 0) (hT0' : T₂.coeff 0 = 0)
    (hT : ∀ p < m, T₁.coeff p = T₂.coeff p) :
    ∀ {k : ℕ}, 2 ≤ k → ∀ {p : Fin n →₀ ℕ}, p ≤ m → (T₁ ^ k).coeff p = (T₂ ^ k).coeff p := by
  intro k hk p hp
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have hpow1 : ∀ {q : Fin n →₀ ℕ}, q < m → (T₁ ^ (k' + 1)).coeff q = (T₂ ^ (k' + 1)).coeff q := by
    intro q hq
    exact coeff_pow_congr_of_le (fun r hr => hT r (lt_of_le_of_lt hr hq)) (k' + 1) le_rfl
  have h01 : (T₁ ^ (k' + 1)).coeff 0 = 0 := coeff_pow_succ_zero_of_coeff_zero hT0 k'
  have h02 : (T₂ ^ (k' + 1)).coeff 0 = 0 := coeff_pow_succ_zero_of_coeff_zero hT0' k'
  rw [show k' + 2 = (k' + 1) + 1 by omega, pow_succ T₁ (k' + 1), pow_succ T₂ (k' + 1)]
  classical
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx_eq : x.1 + x.2 = p := Finset.mem_antidiagonal.mp hx
  by_cases hx1 : x.1 = 0
  · rw [hx1, h01, h02, zero_mul, zero_mul]
  · by_cases hx2 : x.2 = 0
    · rw [hx2, hT0, hT0', mul_zero, mul_zero]
    · have hlt1 : x.1 < m := by
        refine lt_of_lt_of_le (lt_of_le_of_ne (hx_eq ▸ le_self_add) ?_) hp
        intro heq
        apply hx2
        ext i
        have h1 := congrFun (congrArg DFunLike.coe hx_eq) i
        have h2 := congrFun (congrArg DFunLike.coe heq) i
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 h2 ⊢
        omega
      have hlt2 : x.2 < m := by
        refine lt_of_lt_of_le (lt_of_le_of_ne (hx_eq ▸ le_add_self) ?_) hp
        intro heq
        apply hx1
        ext i
        have h1 := congrFun (congrArg DFunLike.coe hx_eq) i
        have h2 := congrFun (congrArg DFunLike.coe heq) i
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 h2 ⊢
        omega
      rw [hpow1 hlt1, hT x.2 hlt2]

private lemma ringCompositionCoefficient_congr_lt {R : Type*} [CommRing R] {n : ℕ}
    (F : (Fin (n + 1) → ℕ) → R) (t t' : (Fin n → ℕ) → R) (μ : Fin n → ℕ)
    (hpure : ∀ α, (∀ i : Fin n, α (Fin.castAdd 1 i) = 0) → F α = 0)
    (h0 : t 0 = 0) (h0' : t' 0 = 0)
    (hlow : ∀ ν, ν < μ → t ν = t' ν) :
    ringCompositionCoefficient F t μ = ringCompositionCoefficient F t' μ := by
  classical
  let N := additiveFastDegree μ
  let m := Finsupp.equivFunOnFinite.symm μ
  let T := ringFastPolynomial N t
  let T' := ringFastPolynomial N t'
  have hT0 : T.coeff 0 = 0 := by
    rw [ringFastPolynomial_coeff]
    have h0le : (∑ _i : Fin n, (0 : Fin n →₀ ℕ) _i) ≤ N := by simp
    simp only [h0le, ↓reduceIte]
    exact h0
  have hT0' : T'.coeff 0 = 0 := by
    rw [ringFastPolynomial_coeff]
    have h0le : (∑ _i : Fin n, (0 : Fin n →₀ ℕ) _i) ≤ N := by simp
    simp only [h0le, ↓reduceIte]
    exact h0'
  have hT_lt : ∀ p < m, T.coeff p = T'.coeff p := by
    intro p hp
    rw [ringFastPolynomial_coeff, ringFastPolynomial_coeff]
    split_ifs with hN
    · apply hlow
      refine lt_of_le_of_ne (fun i => (Finsupp.le_def.mp hp.le) i) ?_
      intro heq
      apply hp.ne
      ext i
      exact congrFun heq i
    · rfl
  let S_fin : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun v => (∑ i, (v i).val) ≤ N)
  let g₁ : Fin (n + 1) → MvPolynomial (Fin n) R :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T
  let g₂ : Fin (n + 1) → MvPolynomial (Fin n) R :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T'
  change ((MvPolynomial.eval₂Hom MvPolynomial.C g₁)
      (∑ v ∈ S_fin, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
        (F (fun i => (v i).val)))).coeff m =
    ((MvPolynomial.eval₂Hom MvPolynomial.C g₂)
      (∑ v ∈ S_fin, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
        (F (fun i => (v i).val)))).coeff m
  rw [map_sum, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  let α : Fin (n + 1) → ℕ := fun i => (v i).val
  let f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => α (Fin.castSucc i))
  let k : ℕ := α (Fin.last n)
  rw [eval₂Hom_fastLast_monomial_ring T (Finsupp.equivFunOnFinite.symm α) (F α),
    eval₂Hom_fastLast_monomial_ring T' (Finsupp.equivFunOnFinite.symm α) (F α)]
  change (MvPolynomial.monomial f (F α) * T ^ k).coeff m =
    (MvPolynomial.monomial f (F α) * T' ^ k).coeff m
  rw [MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
  split_ifs with hfm
  · rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
    · have hk : k = 0 := by omega
      rw [hk, pow_zero, pow_zero]
    · rw [hk1, pow_one, pow_one]
      by_cases hf0 : f = 0
      · have hαpure : ∀ i : Fin n, α (Fin.castAdd 1 i) = 0 := by
          intro i
          have hi := congrFun (congrArg DFunLike.coe hf0) i
          change α (Fin.castSucc i) = 0
          simpa [f, Finsupp.equivFunOnFinite] using hi
        rw [hpure α hαpure, zero_mul, zero_mul]
      · have hlt : m - f < m := by
          refine lt_of_le_of_ne tsub_le_self ?_
          intro heq
          apply hf0
          ext i
          have h1 : f i ≤ m i := hfm i
          have h2 : (m - f) i = m i := congrFun (congrArg DFunLike.coe heq) i
          simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at h2 ⊢
          omega
        rw [hT_lt (m - f) hlt]
    · rw [coeff_pow_congr_of_lt_of_coeff_zero hT0 hT0' hT_lt hk2 tsub_le_self]
  · rfl

private lemma ringConvolutionCoefficient_congr_lt {R : Type*} [CommRing R] {n : ℕ}
    (a a' b b' : (Fin n → ℕ) → R) (μ : Fin n → ℕ)
    (ha0 : a 0 = 0) (ha0' : a' 0 = 0) (hb0 : b 0 = 0) (hb0' : b' 0 = 0)
    (hlowa : ∀ ν, ν < μ → a ν = a' ν)
    (hlowb : ∀ ν, ν < μ → b ν = b' ν) :
    ringConvolutionCoefficient a b μ = ringConvolutionCoefficient a' b' μ := by
  classical
  let N := additiveFastDegree μ
  let m := Finsupp.equivFunOnFinite.symm μ
  dsimp [ringConvolutionCoefficient]
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx_eq : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
  have hdeg1 : ∑ i, x.1 i ≤ additiveFastDegree μ := by
    have hle : ∑ i, x.1 i ≤ ∑ i, (x.1 i + x.2 i) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_right _ _
    have h1 : ∑ i, (x.1 i + x.2 i) = additiveFastDegree μ := by
      calc ∑ i, (x.1 i + x.2 i) = ∑ i, m i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hc := congrFun (congrArg DFunLike.coe hx_eq) i
            simpa only [Finsupp.coe_add, Pi.add_apply] using hc
        _ = additiveFastDegree μ := by simp [m, additiveFastDegree]
    omega
  have hdeg2 : ∑ i, x.2 i ≤ additiveFastDegree μ := by
    have hle : ∑ i, x.2 i ≤ ∑ i, (x.1 i + x.2 i) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left _ _
    have h1 : ∑ i, (x.1 i + x.2 i) = additiveFastDegree μ := by
      calc ∑ i, (x.1 i + x.2 i) = ∑ i, m i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hc := congrFun (congrArg DFunLike.coe hx_eq) i
            simpa only [Finsupp.coe_add, Pi.add_apply] using hc
        _ = additiveFastDegree μ := by simp [m, additiveFastDegree]
    omega
  rw [ringFastPolynomial_coeff, ringFastPolynomial_coeff,
    ringFastPolynomial_coeff, ringFastPolynomial_coeff]
  simp only [hdeg1, hdeg2, ↓reduceIte]
  have hx_coord : ∀ i, x.1 i + x.2 i = μ i := by
    intro i
    have h1 := congrFun (congrArg Finsupp.equivFunOnFinite hx_eq) i
    simpa [m] using h1
  by_cases hx1 : (fun i => x.1 i) = (0 : Fin n → ℕ)
  · rw [hx1, ha0, ha0', zero_mul, zero_mul]
  · by_cases hx2 : (fun i => x.2 i) = (0 : Fin n → ℕ)
    · rw [hx2, hb0, hb0', mul_zero, mul_zero]
    · have hlt1 : (fun i => x.1 i) < μ := by
        refine lt_of_le_of_ne (fun i => ?_) ?_
        · dsimp only
          have h1 := hx_coord i
          omega
        · intro heq
          apply hx2
          funext i
          have h1 := hx_coord i
          have h2 : x.1 i = μ i := congrFun heq i
          simp only [Pi.zero_apply]
          omega
      have hlt2 : (fun i => x.2 i) < μ := by
        refine lt_of_le_of_ne (fun i => ?_) ?_
        · dsimp only
          have h1 := hx_coord i
          omega
        · intro heq
          apply hx1
          funext i
          have h1 := hx_coord i
          have h2 : x.2 i = μ i := congrFun heq i
          simp only [Pi.zero_apply]
          omega
      rw [hlowa _ hlt1, hlowb _ hlt2]

private lemma one_add_mul_pow_le {n : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hxn : 4 * (n : ℝ) * x ≤ 1) :
    (1 + 2 * x) ^ n ≤ 1 + 4 * (n : ℝ) * x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hxk : 4 * (k : ℝ) * x ≤ 1 := by
      calc 4 * (k : ℝ) * x ≤ 4 * ((k + 1 : ℕ) : ℝ) * x := by
            refine mul_le_mul_of_nonneg_right ?_ hx0
            refine mul_le_mul_of_nonneg_left hk_le (by norm_num)
        _ ≤ 1 := hxn
    have hrec := ih hxk
    have h12x : 0 ≤ 1 + 2 * x := by linarith
    have hstep1 : (1 + 2 * x) ^ (k + 1) ≤ (1 + 4 * (k : ℝ) * x) * (1 + 2 * x) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right hrec h12x
    have hquad : 8 * (k : ℝ) * x ^ 2 ≤ 2 * x := by
      calc 8 * (k : ℝ) * x ^ 2 = 2 * x * (4 * (k : ℝ) * x) := by ring
        _ ≤ 2 * x * 1 := mul_le_mul_of_nonneg_left hxk (by linarith)
        _ = 2 * x := mul_one _
    calc (1 + 2 * x) ^ (k + 1)
        ≤ (1 + 4 * (k : ℝ) * x) * (1 + 2 * x) := hstep1
      _ = 1 + 4 * (k : ℝ) * x + 2 * x + 8 * (k : ℝ) * x ^ 2 := by ring
      _ ≤ 1 + 4 * (k : ℝ) * x + 2 * x + 2 * x := by linarith [hquad]
      _ = 1 + 4 * ((k + 1 : ℕ) : ℝ) * x := by push_cast; ring

private lemma fin_prod_geom_sum {n : ℕ} (N : ℕ) (x : ℝ) :
    ∑ μ : Fin n → Fin (N + 1), x ^ (∑ i, (μ i).val) =
      (∑ a : Fin (N + 1), x ^ a.val) ^ n := by
  have hprod (μ : Fin n → Fin (N + 1)) : x ^ (∑ i, (μ i).val) = ∏ i, x ^ (μ i).val := by
    rw [← Finset.prod_pow_eq_pow_sum]
  simp_rw [hprod]
  have h := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin (N + 1))))
    (fun _ (t : Fin (N + 1)) => x ^ t.val)).symm
  simpa using h

private lemma geomSum_le_inv {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i ≤ (1 - x)⁻¹ := by
  have hmul : (∑ i ∈ Finset.range n, x ^ i) * (1 - x) = 1 - x ^ n := geom_sum_mul_neg x n
  have hpos : 0 < 1 - x := by linarith
  have hnum : 1 - x ^ n ≤ 1 := by
    have : 0 ≤ x ^ n := pow_nonneg hx0 n
    linarith
  calc
    ∑ i ∈ Finset.range n, x ^ i
        = (∑ i ∈ Finset.range n, x ^ i) * ((1 - x) * (1 - x)⁻¹) := by
          rw [mul_inv_cancel₀ hpos.ne', mul_one]
      _ = ((∑ i ∈ Finset.range n, x ^ i) * (1 - x)) * (1 - x)⁻¹ := by rw [mul_assoc]
      _ = (1 - x ^ n) * (1 - x)⁻¹ := by rw [hmul]
      _ ≤ 1 * (1 - x)⁻¹ :=
        mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hpos.le)
      _ = (1 - x)⁻¹ := by rw [one_mul]

private lemma geomSum_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i ≤ 2 := by
  have hx1 : x < 1 := lt_of_le_of_lt hx (by norm_num)
  have hle := geomSum_le_inv hx0 hx1 n
  have hpos : 0 < 1 - x := by linarith
  have hhalf : (1 / 2 : ℝ) ≤ 1 - x := by linarith
  have hinv : (1 - x)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
    (inv_le_inv₀ hpos (by norm_num)).mpr hhalf
  have htwo : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
  exact hle.trans (hinv.trans_eq htwo)

private lemma geomSum_range_succ_le {x : ℝ} (hx0 : 0 ≤ x) (hx_half : x ≤ 1 / 2) (N : ℕ) :
    ∑ a : Fin (N + 1), x ^ a.val ≤ 1 + 2 * x := by
  have hrange : ∑ a : Fin (N + 1), x ^ a.val = ∑ i ∈ Finset.range (N + 1), x ^ i :=
    Fin.sum_univ_eq_sum_range (fun i => x ^ i) (N + 1)
  rw [hrange, Finset.sum_range_succ']
  simp only [pow_zero]
  have hshift : (∑ i ∈ Finset.range N, x ^ (i + 1)) = x * ∑ i ∈ Finset.range N, x ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hshift]
  have h2 := geomSum_le_two hx0 hx_half N
  nlinarith

private lemma univ_pow_sum_sub_one_le {n : ℕ} (N : ℕ) (x : ℝ)
    (hx0 : 0 ≤ x) (hx_half : x ≤ 1 / 2) (hxn : 4 * (n : ℝ) * x ≤ 1) :
    (∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter (fun μ => ¬ ∀ i, μ i = 0),
      x ^ (∑ i, (μ i).val)) ≤ 4 * (n : ℝ) * x := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin n → Fin (N + 1))) (fun μ => ∀ i, μ i = 0)
    (fun μ => x ^ (∑ i, (μ i).val))
  have hzero_single : (Finset.univ : Finset (Fin n → Fin (N + 1))).filter (fun μ => ∀ i, μ i = 0) =
      {(fun _ => (0 : Fin (N + 1)))} := by
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; funext i; exact h i
    · rintro rfl i; rfl
  have hzero_sum : (∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter (fun μ => ∀ i, μ i = 0),
      x ^ (∑ i, (μ i).val)) = 1 := by
    rw [hzero_single, Finset.sum_singleton]
    simp
  have htotal : ∑ μ : Fin n → Fin (N + 1), x ^ (∑ i, (μ i).val) =
      (∑ a : Fin (N + 1), x ^ a.val) ^ n := fin_prod_geom_sum N x
  have hle_12x : (∑ a : Fin (N + 1), x ^ a.val) ≤ 1 + 2 * x :=
    geomSum_range_succ_le hx0 hx_half N
  have hle_pow : (∑ a : Fin (N + 1), x ^ a.val) ^ n ≤ (1 + 2 * x) ^ n := by
    refine pow_le_pow_left₀ ?_ hle_12x n
    refine Finset.sum_nonneg fun a _ => pow_nonneg hx0 _
  have hpow_le := one_add_mul_pow_le hx0 hxn
  have htot_le : (∑ μ : Fin n → Fin (N + 1), x ^ (∑ i, (μ i).val)) ≤ 1 + 4 * (n : ℝ) * x :=
    htotal.symm ▸ hle_pow.trans hpow_le
  linarith [hsplit]

private lemma eval_const_realFastPolynomial_le {n : ℕ} (N : ℕ) (β : (Fin n → ℕ) → ℝ)
    (hβ : ∀ ν, 0 ≤ β ν) (hβ0 : β 0 = 0) (f : ℝ) (hf0 : 0 ≤ f)
    (B : ℝ) (hB : 0 ≤ B) (Λ₀ : ℝ) (hΛ₀ : 0 ≤ Λ₀)
    (hβ_le : ∀ ν, ν ≠ 0 → β ν ≤ B * Λ₀ ^ (∑ i, ν i))
    (hx_half : Λ₀ * f ≤ 1 / 2) (hxn : 4 * (n : ℝ) * (Λ₀ * f) ≤ 1) :
    MvPolynomial.eval (fun _ => f) (realFastPolynomial N β) ≤ B * (4 * (n : ℝ) * (Λ₀ * f)) := by
  dsimp [realFastPolynomial]
  rw [MvPolynomial.eval_sum]
  let deg := (Finset.univ : Finset (Fin n → Fin (N + 1))).filter (fun μ => (∑ i, (μ i).val) ≤ N)
  have hterm (μ : Fin n → Fin (N + 1)) :
      MvPolynomial.eval (fun _ => f)
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
          (β (fun i => (μ i).val))) =
      β (fun i => (μ i).val) * f ^ (∑ i, (μ i).val) := by
    rw [MvPolynomial.eval_monomial]
    congr 1
    rw [Finsupp.prod_fintype (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
      (fun (_ : Fin n) (e : ℕ) => f ^ e) (fun _ => pow_zero f)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    exact Finset.prod_pow_eq_pow_sum (Finset.univ : Finset (Fin n)) (fun i => (μ i).val) f
  have heval_deg :
      (∑ μ ∈ deg, MvPolynomial.eval (fun _ => f)
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
          (β (fun i => (μ i).val)))) =
      ∑ μ ∈ deg, β (fun i => (μ i).val) * f ^ (∑ i, (μ i).val) :=
    Finset.sum_congr rfl fun μ _ => hterm μ
  have hsub : deg ⊆ (Finset.univ : Finset (Fin n → Fin (N + 1))) :=
    Finset.filter_subset _ _
  have hnonneg (μ : Fin n → Fin (N + 1)) :
      0 ≤ β (fun i => (μ i).val) * f ^ (∑ i, (μ i).val) :=
    mul_nonneg (hβ _) (pow_nonneg hf0 _)
  have hle1 : ∑ μ ∈ deg, β (fun i => (μ i).val) * f ^ (∑ i, (μ i).val) ≤
      ∑ μ : Fin n → Fin (N + 1), β (fun i => (μ i).val) * f ^ (∑ i, (μ i).val) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun μ _ _ => hnonneg μ)
  have hfilter : ∑ μ : Fin n → Fin (N + 1), β (fun i => (μ i).val) * f ^ (∑ i, (μ i).val) =
      ∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter (fun μ => ¬ ∀ i, μ i = 0),
        β (fun i => (μ i).val) * f ^ (∑ i, (μ i).val) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin n → Fin (N + 1))) (fun μ => ∀ i, μ i = 0)
      (fun μ => β (fun i => (μ i).val) * f ^ (∑ i, (μ i).val))
    have hzero : (∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter (fun μ => ∀ i, μ i = 0),
        β (fun i => (μ i).val) * f ^ (∑ i, (μ i).val)) = 0 := by
      have hz_single : (Finset.univ : Finset (Fin n → Fin (N + 1))).filter (fun μ => ∀ i, μ i = 0) =
          {(fun _ => (0 : Fin (N + 1)))} := by
        ext μ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; funext i; exact h i
        · rintro rfl i; rfl
      rw [hz_single, Finset.sum_singleton]
      have : (fun i : Fin n => ((0 : Fin (N + 1)) : ℕ)) = (0 : Fin n → ℕ) := by ext i; rfl
      rw [this, hβ0, zero_mul]
    linarith [hsplit]
  rw [hfilter] at hle1
  have hbound : ∀ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter (fun μ => ¬ ∀ i, μ i = 0),
      β (fun i => (μ i).val) * f ^ (∑ i, (μ i).val) ≤
        B * (Λ₀ * f) ^ (∑ i, (μ i).val) := by
    intro μ hμ
    rw [Finset.mem_filter] at hμ
    have hne0 : (fun i => (μ i).val) ≠ (0 : Fin n → ℕ) := by
      intro heq
      apply hμ.2
      intro i
      have hi := congrFun heq i
      exact Fin.ext hi
    have hβ_μ := hβ_le (fun i => (μ i).val) hne0
    have hpow : (Λ₀ * f) ^ (∑ i, (μ i).val) = Λ₀ ^ (∑ i, (μ i).val) * f ^ (∑ i, (μ i).val) :=
      mul_pow _ _ _
    rw [hpow]
    calc β (fun i => (μ i).val) * f ^ (∑ i, (μ i).val)
        ≤ (B * Λ₀ ^ (∑ i, (μ i).val)) * f ^ (∑ i, (μ i).val) :=
          mul_le_mul_of_nonneg_right hβ_μ (pow_nonneg hf0 _)
      _ = B * (Λ₀ ^ (∑ i, (μ i).val) * f ^ (∑ i, (μ i).val)) := by ring
  have hsum_le :
      (∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter (fun μ => ¬ ∀ i, μ i = 0),
        β (fun i => (μ i).val) * f ^ (∑ i, (μ i).val)) ≤
      ∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter (fun μ => ¬ ∀ i, μ i = 0),
        B * (Λ₀ * f) ^ (∑ i, (μ i).val) :=
    Finset.sum_le_sum hbound
  have hpull :
      (∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter (fun μ => ¬ ∀ i, μ i = 0),
        B * (Λ₀ * f) ^ (∑ i, (μ i).val)) =
      B * ∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter (fun μ => ¬ ∀ i, μ i = 0),
        (Λ₀ * f) ^ (∑ i, (μ i).val) := by
    rw [← Finset.mul_sum]
  have hgeom := univ_pow_sum_sub_one_le N (Λ₀ * f) (mul_nonneg hΛ₀ hf0) hx_half hxn
  rw [heval_deg]
  calc ∑ μ ∈ deg, β (fun i => (μ i).val) * f ^ (∑ i, (μ i).val)
      ≤ ∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter (fun μ => ¬ ∀ i, μ i = 0),
          β (fun i => (μ i).val) * f ^ (∑ i, (μ i).val) := hle1
    _ ≤ B * ∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter (fun μ => ¬ ∀ i, μ i = 0),
          (Λ₀ * f) ^ (∑ i, (μ i).val) := by rw [← hpull]; exact hsum_le
    _ ≤ B * (4 * (n : ℝ) * (Λ₀ * f)) :=
        mul_le_mul_of_nonneg_left hgeom hB

private lemma differentiable_formalProfileScale (S : AdditiveBSpec) (x : AdditiveBSlowArguments S) :
    Differentiable ℂ (fun s : ℂ => formalProfileScale S s x) := by
  unfold formalProfileScale
  apply differentiable_pi.2
  intro i
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · simp only [Fin.append_left]
    fun_prop
  · simp only [Fin.append_right]
    fun_prop

private lemma additiveFastDegree_le_pow_two {n : ℕ} (μ : Fin n → ℕ) :
    (additiveFastDegree μ : ℝ) ≤ 2 ^ additiveFastDegree μ := by
  have : additiveFastDegree μ ≤ 2 ^ additiveFastDegree μ := Nat.le_of_lt (Nat.lt_pow_self (by decide))
  exact_mod_cast this

private def requestsOfBlock {S : AdditiveBSpec} (r : AdditiveBTailRequest S) :
    Finset (AdditiveBTailRequest S) := by
  classical
  exact match r with
  | .left m => (finsetIic m).image AdditiveBTailRequest.left
  | .right n => (finsetIic n).image AdditiveBTailRequest.right

private def requestTailBound {S : AdditiveBSpec} (F : ResidualFormalSeries S)
    (r : AdditiveBTailRequest S) : ℝ :=
  1 + ∑ r' ∈ requestsOfBlock r, (
    F.tailConstant true r' 0 + F.tailConstant true r' 1 +
    F.tailConstant false r' 0 + F.tailConstant false r' 1)

private lemma one_le_requestTailBound {S : AdditiveBSpec} (F : ResidualFormalSeries S)
    (r : AdditiveBTailRequest S) : 1 ≤ requestTailBound F r := by
  dsimp [requestTailBound]
  refine le_add_of_nonneg_right ?_
  refine Finset.sum_nonneg fun r' _ => ?_
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · exact (F.tailConstant_positive true r' 0).le
  · exact (F.tailConstant_positive true r' 1).le
  · exact (F.tailConstant_positive false r' 0).le
  · exact (F.tailConstant_positive false r' 1).le

private lemma tailConstant_le_requestTailBound {S : AdditiveBSpec} (F : ResidualFormalSeries S)
    {r : AdditiveBTailRequest S} {r' : AdditiveBTailRequest S} (hr' : r' ∈ requestsOfBlock r)
    (kind : Bool) (d : ℕ) (hd : d ≤ 1) :
    F.tailConstant kind r' d ≤ requestTailBound F r := by
  dsimp [requestTailBound]
  have hpos : ∀ (k : Bool) (s : AdditiveBTailRequest S) (i : ℕ), 0 ≤ F.tailConstant k s i :=
    fun k s i => (F.tailConstant_positive k s i).le
  have hterm : F.tailConstant kind r' d ≤
      F.tailConstant true r' 0 + F.tailConstant true r' 1 +
      F.tailConstant false r' 0 + F.tailConstant false r' 1 := by
    cases kind <;> interval_cases d
    · linarith [hpos true r' 0, hpos true r' 1, hpos false r' 1]
    · linarith [hpos true r' 0, hpos true r' 1, hpos false r' 0]
    · linarith [hpos true r' 1, hpos false r' 0, hpos false r' 1]
    · linarith [hpos true r' 0, hpos false r' 0, hpos false r' 1]
  have hsum : F.tailConstant true r' 0 + F.tailConstant true r' 1 +
      F.tailConstant false r' 0 + F.tailConstant false r' 1 ≤
      ∑ s ∈ requestsOfBlock r, (
        F.tailConstant true s 0 + F.tailConstant true s 1 +
        F.tailConstant false s 0 + F.tailConstant false s 1) := by
    refine Finset.single_le_sum (f := fun s =>
      F.tailConstant true s 0 + F.tailConstant true s 1 +
      F.tailConstant false s 0 + F.tailConstant false s 1) (fun s _ => ?_) hr'
    refine add_nonneg (add_nonneg (add_nonneg (hpos true s 0) (hpos true s 1)) (hpos false s 0)) (hpos false s 1)
  linarith

private lemma exists_request_of_mem_block {S : AdditiveBSpec} {r : AdditiveBTailRequest S}
    {μ : AdditiveFastIndex S} (hμ : μ ∈ residualRequestBlock r) :
    ∃ (r' : AdditiveBTailRequest S) (_ : r' ∈ requestsOfBlock r) (ν : Fin r'.dimension → ℕ),
      μ = r'.index ν ∧ additiveFastDegree ν ≤ additiveFastDegree μ := by
  classical
  rcases r with m | n
  · dsimp [residualRequestBlock] at hμ
    refine ⟨.left (residualLeftPart μ), ?_, residualRightPart μ, ?_, ?_⟩
    · simp only [requestsOfBlock, Finset.mem_image]
      exact ⟨residualLeftPart μ, (mem_finsetIic_iff _ _).mpr hμ, rfl⟩
    · exact (append_residualParts μ).symm
    · dsimp [AdditiveBTailRequest.dimension, additiveFastDegree]
      have hsum : ∑ i : Fin (S.left.count + S.right.count), μ i =
          (∑ i : Fin S.left.count, residualLeftPart μ i) +
            ∑ i : Fin S.right.count, residualRightPart μ i := Fin.sum_univ_add μ
      omega
  · dsimp [residualRequestBlock] at hμ
    refine ⟨.right (residualRightPart μ), ?_, residualLeftPart μ, ?_, ?_⟩
    · simp only [requestsOfBlock, Finset.mem_image]
      exact ⟨residualRightPart μ, (mem_finsetIic_iff _ _).mpr hμ, rfl⟩
    · exact (append_residualParts μ).symm
    · dsimp [AdditiveBTailRequest.dimension, additiveFastDegree]
      have hsum : ∑ i : Fin (S.left.count + S.right.count), μ i =
          (∑ i : Fin S.left.count, residualLeftPart μ i) +
            ∑ i : Fin S.right.count, residualRightPart μ i := Fin.sum_univ_add μ
      omega

private lemma additiveBSlowState_formalState (S : AdditiveBSpec) (x : AdditiveBSlowArguments S) :
    additiveBSlowState S x (formalState S x) = x := by
  dsimp [additiveBSlowState]
  funext i
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · simp [Fin.append_left]
  · simp only [Fin.append_right]
    refine Fin.addCases (fun l => ?_) (fun m => ?_) k
    · have hl : l = (0 : Fin 1) := Subsingleton.elim _ _
      subst hl
      rfl
    · simp

private lemma additiveBFormalEntry_stateOrder_zero {S : AdditiveBSpec} (c : AdditiveBFormalArray S)
    (kind : Bool) (μ : AdditiveFastIndex S) (j : ℕ) (x : AdditiveBSlowArguments S) :
    additiveBFormalEntry c ⟨kind, μ, 0⟩ j x = c kind μ j x := by
  change c kind μ j (additiveBSlowState S x (formalState S x)) = c kind μ j x
  rw [additiveBSlowState_formalState]

private lemma additiveBFormalEntry_stateOrder_one {S : AdditiveBSpec} (c : AdditiveBFormalArray S)
    (kind : Bool) (μ : AdditiveFastIndex S) (j : ℕ) (x : AdditiveBSlowArguments S) :
    additiveBFormalEntry c ⟨kind, μ, 1⟩ j x = formalStateDeriv S (c kind μ j) x := by
  dsimp [additiveBFormalEntry, formalStateDeriv, formalState]
  rw [iteratedDeriv_succ, iteratedDeriv_zero]

private def slowWeightSum (S : AdditiveBSpec) : ℝ :=
  1 + ∑ i : Fin (S.slow.count + 1), |(additiveSlowWeight S.slow i : ℝ)|

private lemma one_le_slowWeightSum (S : AdditiveBSpec) : 1 ≤ slowWeightSum S := by
  dsimp [slowWeightSum]
  refine le_add_of_nonneg_right ?_
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma slowWeightSum_pos (S : AdditiveBSpec) : 0 < slowWeightSum S :=
  lt_of_lt_of_le zero_lt_one (one_le_slowWeightSum S)

private def formalEulerRadius (S : AdditiveBSpec) : ℝ :=
  Real.log 2 / (4 * slowWeightSum S)

private lemma formalEulerRadius_pos (S : AdditiveBSpec) : 0 < formalEulerRadius S := by
  dsimp [formalEulerRadius]
  exact div_pos (Real.log_pos (by norm_num)) (mul_pos (by norm_num) (slowWeightSum_pos S))

private lemma two_mul_formalEulerRadius (S : AdditiveBSpec) :
    2 * formalEulerRadius S = Real.log 2 / (2 * slowWeightSum S) := by
  dsimp [formalEulerRadius]
  have hW : 2 * slowWeightSum S ≠ 0 := by linarith [slowWeightSum_pos S]
  have hW4 : 4 * slowWeightSum S ≠ 0 := by linarith [slowWeightSum_pos S]
  apply mul_right_cancel₀ hW
  calc (2 * (Real.log 2 / (4 * slowWeightSum S))) * (2 * slowWeightSum S)
      = 2 * ((Real.log 2 / (4 * slowWeightSum S)) * (4 * slowWeightSum S)) * (1 / 2 : ℝ) := by ring
    _ = 2 * Real.log 2 * (1 / 2 : ℝ) := by rw [div_mul_cancel₀ _ hW4]
    _ = Real.log 2 := by ring
    _ = (Real.log 2 / (2 * slowWeightSum S)) * (2 * slowWeightSum S) := by
        rw [div_mul_cancel₀ _ hW]

private lemma formalProfileScale_mem_four_box (S : AdditiveBSpec)
    {F : ResidualFormalSeries S}
    {x : AdditiveBSlowArguments S}
    (hx : x ∈ additiveBFormalBox S (2 * F.profileRadius) (2 * F.ordinaryRadius))
    {s : ℂ} (hs : s ∈ Metric.ball (0 : ℂ) (2 * formalEulerRadius S)) :
    formalProfileScale S s x ∈ additiveBFormalBox S (4 * F.profileRadius) (4 * F.ordinaryRadius) := by
  rw [Metric.mem_ball, dist_zero_right] at hs
  refine ⟨?_, ?_⟩
  · refine (pi_norm_lt_iff (by linarith [F.profileRadius_positive])).2 fun i => ?_
    dsimp [formalProfileScale]
    simp only [Fin.append_left]
    rw [norm_mul, Complex.norm_exp]
    have hx_i : ‖formalProfiles S x i‖ ≤ ‖formalProfiles S x‖ := norm_le_pi_norm _ _
    have hx_lt : ‖formalProfiles S x i‖ < 2 * F.profileRadius :=
      lt_of_le_of_lt hx_i hx.1
    have hre : (((additiveSlowWeight S.slow i : ℂ) * s).re) ≤
        |(additiveSlowWeight S.slow i : ℝ)| * ‖s‖ := by
      calc (((additiveSlowWeight S.slow i : ℂ) * s).re)
          ≤ ‖(additiveSlowWeight S.slow i : ℂ) * s‖ := Complex.re_le_norm _
        _ = ‖(additiveSlowWeight S.slow i : ℂ)‖ * ‖s‖ := norm_mul _ _
        _ = |(additiveSlowWeight S.slow i : ℝ)| * ‖s‖ := by
            congr 1
            exact Complex.norm_ratCast _
    have hwi_le : |(additiveSlowWeight S.slow i : ℝ)| ≤ slowWeightSum S := by
      dsimp [slowWeightSum]
      have : |(additiveSlowWeight S.slow i : ℝ)| ≤
          ∑ j : Fin (S.slow.count + 1), |(additiveSlowWeight S.slow j : ℝ)| :=
        Finset.single_le_sum (f := fun j => |(additiveSlowWeight S.slow j : ℝ)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      linarith
    have hs_bound : ‖s‖ < Real.log 2 / (2 * slowWeightSum S) := by
      calc ‖s‖ < 2 * formalEulerRadius S := hs
        _ = Real.log 2 / (2 * slowWeightSum S) := two_mul_formalEulerRadius S
    have hprod_lt : |(additiveSlowWeight S.slow i : ℝ)| * ‖s‖ < Real.log 2 := by
      have hW := slowWeightSum_pos S
      calc |(additiveSlowWeight S.slow i : ℝ)| * ‖s‖
          ≤ slowWeightSum S * ‖s‖ :=
            mul_le_mul_of_nonneg_right hwi_le (norm_nonneg s)
        _ < slowWeightSum S * (Real.log 2 / (2 * slowWeightSum S)) :=
            mul_lt_mul_of_pos_left hs_bound hW
        _ = Real.log 2 / 2 := by
            have hW_ne : slowWeightSum S ≠ 0 := hW.ne'
            have h2 : 2 * slowWeightSum S = slowWeightSum S * 2 := by ring
            rw [h2, div_mul_eq_div_div_swap, mul_div_cancel₀ _ hW_ne]
        _ < Real.log 2 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hexp_lt : Real.exp (((additiveSlowWeight S.slow i : ℂ) * s).re) < 2 := by
      calc Real.exp (((additiveSlowWeight S.slow i : ℂ) * s).re)
          ≤ Real.exp (|(additiveSlowWeight S.slow i : ℝ)| * ‖s‖) := Real.exp_le_exp.mpr hre
        _ < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hprod_lt
        _ = 2 := Real.exp_log (by norm_num)
    calc Real.exp (((additiveSlowWeight S.slow i : ℂ) * s).re) * ‖formalProfiles S x i‖
        ≤ 2 * ‖formalProfiles S x i‖ :=
          mul_le_mul_of_nonneg_right hexp_lt.le (norm_nonneg _)
      _ < 2 * (2 * F.profileRadius) :=
          mul_lt_mul_of_pos_left hx_lt (by norm_num)
      _ = 4 * F.profileRadius := by ring
  · dsimp [formalProfileScale]
    have heq : (fun i : Fin (1 + S.ordinaryDimension) =>
        (Fin.append (fun i => Complex.exp ((additiveSlowWeight S.slow i : ℂ) * s) * formalProfiles S x i)
          (fun k => x (Fin.natAdd (S.slow.count + 1) k)))
          (Fin.natAdd (S.slow.count + 1) i)) =
        (fun i : Fin (1 + S.ordinaryDimension) => x (Fin.natAdd (S.slow.count + 1) i)) := by
      funext i
      simp [Fin.append_right]
    rw [heq]
    calc ‖(fun i => x (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖
        < 2 * F.ordinaryRadius := hx.2
      _ < 4 * F.ordinaryRadius := by linarith [F.ordinaryRadius_positive]

private lemma norm_formalEuler_le_of_box (S : AdditiveBSpec) (F : ResidualFormalSeries S)
    {r' : AdditiveBTailRequest S} (ν : Fin r'.dimension → ℕ) (j : ℕ)
    {x : AdditiveBSlowArguments S}
    (hx : x ∈ additiveBFormalBox S (2 * F.profileRadius) (2 * F.ordinaryRadius)) :
    ‖formalEuler S (F.coefficient true (r'.index ν) j) x‖ ≤
      (1 / formalEulerRadius S) * F.formalMajorant true r' 0 j ν := by
  let g : ℂ → ℂ := fun s => F.coefficient true (r'.index ν) j (formalProfileScale S s x)
  have hr : 0 < formalEulerRadius S := formalEulerRadius_pos S
  have hsub : Metric.ball (0 : ℂ) (2 * formalEulerRadius S) ⊆
      (fun s => formalProfileScale S s x) ⁻¹'
        (additiveBFormalBox S (4 * F.profileRadius) (4 * F.ordinaryRadius)) :=
    fun s hs => formalProfileScale_mem_four_box S hx hs
  have hdiff : DifferentiableOn ℂ g (Metric.ball 0 (2 * formalEulerRadius S)) := by
    intro s hs
    have hmem := hsub hs
    have he : additiveBFormalEntry F.coefficient ⟨true, r'.index ν, 0⟩ j =
        F.coefficient true (r'.index ν) j := by
      funext y
      exact additiveBFormalEntry_stateOrder_zero F.coefficient true (r'.index ν) j y
    have hanal : AnalyticAt ℂ (F.coefficient true (r'.index ν) j) (formalProfileScale S s x) := by
      rw [← he]
      exact F.analytic ⟨true, r'.index ν, 0⟩ j (formalProfileScale S s x) hmem
    have hcomp : DifferentiableAt ℂ g s :=
      hanal.differentiableAt.comp s ((differentiable_formalProfileScale S x).differentiableAt)
    exact hcomp.differentiableWithinAt
  have hbound : ∀ s ∈ Metric.ball (0 : ℂ) (2 * formalEulerRadius S),
      ‖g s‖ ≤ F.formalMajorant true r' 0 j ν := by
    intro s hs
    have hmem := hsub hs
    have he : g s =
        additiveBFormalEntry F.coefficient ⟨true, r'.index ν, 0⟩ j (formalProfileScale S s x) :=
      (additiveBFormalEntry_stateOrder_zero F.coefficient true (r'.index ν) j (formalProfileScale S s x)).symm
    rw [he]
    exact F.formal_majorizes true r' 0 j ν (formalProfileScale S s x) hmem
  have hu : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (formalEulerRadius S) := by
    rw [Metric.mem_ball, dist_self]
    exact hr
  have hderiv_bound := norm_deriv_le_of_doubled_ball hr hdiff hbound hu
  dsimp [formalEuler]
  calc ‖deriv (fun s => F.coefficient true (r'.index ν) j (formalProfileScale S s x)) 0‖
      ≤ F.formalMajorant true r' 0 j ν / formalEulerRadius S := hderiv_bound
    _ = (1 / formalEulerRadius S) * F.formalMajorant true r' 0 j ν := by ring

private theorem sum_le_card_mul_max_private {d : ℕ} (hd : 0 < d) (ν : Fin d → ℕ) :
    ∃ k : Fin d, ∑ i : Fin d, ν i ≤ d * ν k := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' hne ν
  refine ⟨k, ?_⟩
  calc ∑ i : Fin d, ν i ≤ ∑ _i : Fin d, ν k := Finset.sum_le_sum fun i _ => by
         rw [← hk]
         exact Finset.le_sup' ν (Finset.mem_univ i)
    _ = d * ν k := by simp

private theorem nat_factorial_sum_le_pow_mul_prod_factorial_aux_private {d : ℕ} :
    ∀ (N : ℕ) (ν : Fin d → ℕ), ∑ i : Fin d, ν i = N →
      N.factorial ≤ d ^ N * ∏ i : Fin d, (ν i).factorial := by
  intro N
  refine Nat.strong_induction_on N fun N ih ν hN => ?_
  cases N with
  | zero =>
    have hzero : ∀ i : Fin d, ν i = 0 := by
      intro i
      have : ν i ≤ ∑ j : Fin d, ν j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hprod : ∏ i : Fin d, (ν i).factorial = 1 := by
      rw [Finset.prod_congr rfl (fun i _ => by rw [hzero i, Nat.factorial_zero])]
      simp
    simp [hprod]
  | succ n =>
    have hd : 0 < d := by
      by_contra hc
      have : d = 0 := by omega
      subst this
      have : ∑ i : Fin 0, ν i = 0 := rfl
      omega
    obtain ⟨k, hk⟩ := sum_le_card_mul_max_private hd ν
    rw [hN] at hk
    have hpos : 0 < ν k := by
      by_contra hc
      have : ν k = 0 := by omega
      rw [this, mul_zero] at hk
      omega
    let ν' : Fin d → ℕ := Function.update ν k (ν k - 1)
    have heq : ∀ i ∈ Finset.univ.erase k, ν' i = ν i := by
      intro i hi
      exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ ν
    have hsum_ν' : ∑ i : Fin d, ν' i = n := by
      calc ∑ i : Fin d, ν' i = ν' k + ∑ i ∈ Finset.univ.erase k, ν' i :=
            (Finset.add_sum_erase Finset.univ ν' (Finset.mem_univ k)).symm
        _ = (ν k - 1) + ∑ i ∈ Finset.univ.erase k, ν i := by
            rw [show ν' k = ν k - 1 by simp [ν'], Finset.sum_congr rfl heq]
        _ = n := by
            have h1 := Finset.add_sum_erase Finset.univ ν (Finset.mem_univ k)
            rw [hN] at h1
            omega
    have hih := ih n (by omega) ν' hsum_ν'
    have hprod_ν' : ∏ i : Fin d, (ν' i).factorial =
        (ν k - 1).factorial * ∏ i ∈ Finset.univ.erase k, (ν i).factorial := by
      have h := (Finset.mul_prod_erase Finset.univ
        (fun i => (ν' i).factorial) (Finset.mem_univ k)).symm
      rw [h]
      congr 1
      · dsimp [ν']; rw [Function.update_self]
      · refine Finset.prod_congr rfl (fun i hi => ?_)
        dsimp [ν']
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hprod_ν : ∏ i : Fin d, (ν i).factorial =
        (ν k).factorial * ∏ i ∈ Finset.univ.erase k, (ν i).factorial :=
      (Finset.mul_prod_erase Finset.univ (fun i => (ν i).factorial) (Finset.mem_univ k)).symm
    rw [hprod_ν'] at hih
    have hrec : (n + 1).factorial = (n + 1) * n.factorial := rfl
    rw [hrec]
    have hstep1 : (n + 1) * n.factorial ≤
        (n + 1) * (d ^ n * ((ν k - 1).factorial * ∏ i ∈ Finset.univ.erase k, (ν i).factorial)) :=
      Nat.mul_le_mul_left (n + 1) hih
    have hstep3 : (n + 1) * (ν k - 1).factorial ≤ d * (ν k).factorial := by
      have hfac : (ν k).factorial = ν k * (ν k - 1).factorial := by
        conv_lhs => rw [show ν k = (ν k - 1) + 1 by omega]
        rw [Nat.factorial_succ, show (ν k - 1) + 1 = ν k by omega]
      calc (n + 1) * (ν k - 1).factorial ≤ (d * ν k) * (ν k - 1).factorial :=
            Nat.mul_le_mul_right _ hk
        _ = d * (ν k * (ν k - 1).factorial) := by ring
        _ = d * (ν k).factorial := by rw [← hfac]
    have hstep4 : d ^ n * ((n + 1) * (ν k - 1).factorial) *
        ∏ i ∈ Finset.univ.erase k, (ν i).factorial ≤
        d ^ n * (d * (ν k).factorial) * ∏ i ∈ Finset.univ.erase k, (ν i).factorial :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstep3)
    have hstep5 : d ^ n * (d * (ν k).factorial) * ∏ i ∈ Finset.univ.erase k, (ν i).factorial =
        d ^ (n + 1) * ∏ i : Fin d, (ν i).factorial := by
      rw [hprod_ν]
      ring
    have hstep2 : (n + 1) * (d ^ n * ((ν k - 1).factorial *
        ∏ i ∈ Finset.univ.erase k, (ν i).factorial)) =
        d ^ n * ((n + 1) * (ν k - 1).factorial) * ∏ i ∈ Finset.univ.erase k, (ν i).factorial := by
      ring
    omega

private theorem pow_self_le_exp_pow_mul_prod_factorial_private {d : ℕ} (ν : Fin d → ℕ) :
    ((∑ i : Fin d, ν i : ℕ) : ℝ) ^ (∑ i : Fin d, ν i) ≤
      (Real.exp 1 * (d : ℝ)) ^ (∑ i : Fin d, ν i) * ∏ i : Fin d, ((ν i).factorial : ℝ) := by
  let N := ∑ i : Fin d, ν i
  have h1 := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))] at h1
  have hexp : Real.exp (N : ℝ) = Real.exp 1 ^ N := by
    have : (N : ℝ) = (N : ℝ) * 1 := by ring
    rw [this, Real.exp_nat_mul]
  rw [hexp] at h1
  have h2 : ((∑ i : Fin d, ν i).factorial : ℝ) ≤
      (d : ℝ) ^ (∑ i : Fin d, ν i) * ∏ i : Fin d, ((ν i).factorial : ℝ) := by
    exact_mod_cast nat_factorial_sum_le_pow_mul_prod_factorial_aux_private _ ν rfl
  calc (N : ℝ) ^ N
      ≤ Real.exp 1 ^ N * (N.factorial : ℝ) := h1
    _ ≤ Real.exp 1 ^ N * ((d : ℝ) ^ N * ∏ i : Fin d, ((ν i).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.exp 1 * (d : ℝ)) ^ N * ∏ i : Fin d, ((ν i).factorial : ℝ) := by
        rw [mul_pow, mul_assoc]

private theorem jetWord_length_private {s : ℕ} (ν : Fin s → ℕ) :
    ((List.finRange s).flatMap (fun i => List.replicate (ν i) i)).length = ∑ i, ν i := by
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  have h1 : (∑ i, ν i) = Multiset.sum (Multiset.map ν Finset.univ.val) := rfl
  rw [h1, Finset.val_univ_fin, Multiset.map_coe, Multiset.sum_coe]

private theorem analyticOnNhd_complexProfileJet_private {m : ℕ} {U : Set (ComplexSpace m)}
    {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ word : List (Fin m), AnalyticOnNhd ℂ (complexProfileJet word f) U
  | [] => hf
  | i :: tail =>
      show AnalyticOnNhd ℂ (complexProfileJet (i :: tail) f) U from
        (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ) : ComplexSpace m)).comp_analyticOnNhd
          (analyticOnNhd_complexProfileJet_private hf tail).fderiv

private def diagCLM_private {m : ℕ} (c : ComplexSpace m) : ComplexSpace m →L[ℂ] ComplexSpace m where
  toFun y := fun i => c i * y i
  map_add' _ _ := by funext i; simp [mul_add]
  map_smul' _ _ := by funext i; dsimp; ring
  cont := continuous_pi fun i => continuous_const.mul (continuous_apply i)

@[simp] private theorem diagCLM_private_apply {m : ℕ} (c y : ComplexSpace m) :
    diagCLM_private c y = fun i => c i * y i := rfl

private theorem diagCLM_private_single {m : ℕ} (c : ComplexSpace m) (i : Fin m) :
    diagCLM_private c (Pi.single i 1) = c i • Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private def wordScale_private {m : ℕ} (c : ComplexSpace m) (word : List (Fin m)) : ℂ :=
  (word.map c).prod

private lemma residualCauchyConstant_pos (S : AdditiveBSpec) : 0 < residualCauchyConstant S := by
  dsimp [residualCauchyConstant]
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hnat : 0 < ((S.left.count + S.right.count + 1 : ℕ) : ℝ) := by positivity
  positivity

private lemma residualFieldMajorant_nonneg (S : AdditiveBSpec)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    0 ≤ residualFieldMajorant S α := by
  dsimp [residualFieldMajorant]
  split_ifs with h
  · rfl
  · have hB : 0 ≤ S.field.bound := S.field.bound_positive.le
    have h1 : 0 ≤ residualCauchyConstant S / S.profileRadius :=
      div_nonneg (residualCauchyConstant_pos S).le S.profileRadius_positive.le
    have h2 : 0 ≤ residualCauchyConstant S / S.stateRadius :=
      div_nonneg (residualCauchyConstant_pos S).le S.stateRadius_positive.le
    exact mul_nonneg (mul_nonneg hB (pow_nonneg h1 _)) (pow_nonneg h2 _)

private theorem analytic_fieldAppend {s m₀ m₁ m₂ m₄ : ℕ} (u : Fin m₀ → ℂ)
    (κ₁ : Fin m₁ → Fin s) (κ₂ : Fin m₂ → Fin s) (σ : ComplexSpace s → ℂ) (η : Fin m₄ → ℂ)
    (p : ComplexSpace s) (hσ : AnalyticAt ℂ σ p) :
    AnalyticAt ℂ (fun y => Fin.append (Fin.append (Fin.append (Fin.append
      u (fun i => y (κ₁ i))) (fun i => y (κ₂ i))) (fun _ : Fin 1 => σ y)) η) p := by
  refine AnalyticAt.pi fun j => ?_
  obtain ⟨jv, hjv⟩ := j
  rcases Nat.lt_or_ge jv (m₀ + m₁ + m₂ + 1) with h₁ | h₁
  · rw [show (⟨jv, hjv⟩ : Fin (m₀ + m₁ + m₂ + 1 + m₄)) = Fin.castAdd m₄ ⟨jv, h₁⟩ from rfl]
    simp only [Fin.append_left]
    rcases Nat.lt_or_ge jv (m₀ + m₁ + m₂) with h₂ | h₂
    · rw [show (⟨jv, h₁⟩ : Fin (m₀ + m₁ + m₂ + 1)) = Fin.castAdd 1 ⟨jv, h₂⟩ from rfl]
      simp only [Fin.append_left]
      rcases Nat.lt_or_ge jv (m₀ + m₁) with h₃ | h₃
      · rw [show (⟨jv, h₂⟩ : Fin (m₀ + m₁ + m₂)) = Fin.castAdd m₂ ⟨jv, h₃⟩ from rfl]
        simp only [Fin.append_left]
        rcases Nat.lt_or_ge jv m₀ with h₄ | h₄
        · rw [show (⟨jv, h₃⟩ : Fin (m₀ + m₁)) = Fin.castAdd m₁ ⟨jv, h₄⟩ from rfl]
          simp only [Fin.append_left]
          exact analyticAt_const
        · rw [show (⟨jv, h₃⟩ : Fin (m₀ + m₁)) = Fin.natAdd m₀ ⟨jv - m₀, by omega⟩ from by ext; simp; omega]
          simp only [Fin.append_right]
          exact ((ContinuousLinearMap.proj (κ₁ ⟨jv - m₀, by omega⟩) : ComplexSpace s →L[ℂ] ℂ)).analyticAt p
      · rw [show (⟨jv, h₂⟩ : Fin (m₀ + m₁ + m₂)) = Fin.natAdd (m₀ + m₁) ⟨jv - (m₀ + m₁), by omega⟩ from by ext; simp; omega]
        simp only [Fin.append_right]
        exact ((ContinuousLinearMap.proj (κ₂ ⟨jv - (m₀ + m₁), by omega⟩) : ComplexSpace s →L[ℂ] ℂ)).analyticAt p
    · rw [show (⟨jv, h₁⟩ : Fin (m₀ + m₁ + m₂ + 1)) = Fin.natAdd (m₀ + m₁ + m₂) 0 from by ext; simp; omega]
      simp only [Fin.append_right]
      exact hσ
  · rw [show (⟨jv, hjv⟩ : Fin (m₀ + m₁ + m₂ + 1 + m₄)) = Fin.natAdd (m₀ + m₁ + m₂ + 1) ⟨jv - (m₀ + m₁ + m₂ + 1), by omega⟩ from by ext; simp; omega]
    simp only [Fin.append_right]
    exact analyticAt_const

private theorem jet_comp_diag_private {m : ℕ} {U V : Set (ComplexSpace m)} (hU : IsOpen U)
    {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f V) (c : ComplexSpace m)
    (hmaps : ∀ y ∈ U, diagCLM_private c y ∈ V) :
    ∀ (word : List (Fin m)) {z : ComplexSpace m}, z ∈ U →
      complexProfileJet word (fun y => f (diagCLM_private c y)) z =
        wordScale_private c word * complexProfileJet word f (diagCLM_private c z)
  | [], _, _ => by simp [wordScale_private, complexProfileJet]
  | i :: word, z, hz => by
    change fderiv ℂ (complexProfileJet word (fun y => f (diagCLM_private c y))) z (Pi.single i 1) =
      wordScale_private c (i :: word) * complexProfileJet (i :: word) f (diagCLM_private c z)
    have heq : complexProfileJet word (fun y => f (diagCLM_private c y)) =ᶠ[nhds z]
        fun y => wordScale_private c word * complexProfileJet word f (diagCLM_private c y) := by
      filter_upwards [hU.mem_nhds hz] with y hy using jet_comp_diag_private hU hf c hmaps word hy
    rw [heq.fderiv_eq]
    have hd : DifferentiableAt ℂ (complexProfileJet word f) (diagCLM_private c z) :=
      (analyticOnNhd_complexProfileJet_private hf word _ (hmaps z hz)).differentiableAt
    have hcomp : HasFDerivAt (fun y => complexProfileJet word f (diagCLM_private c y))
        ((fderiv ℂ (complexProfileJet word f) (diagCLM_private c z)).comp (diagCLM_private c)) z :=
      hd.hasFDerivAt.comp z (diagCLM_private c).hasFDerivAt
    have hmul : HasFDerivAt
        (fun y => wordScale_private c word * complexProfileJet word f (diagCLM_private c y))
        ((ContinuousLinearMap.mul ℂ ℂ (wordScale_private c word)).comp
          ((fderiv ℂ (complexProfileJet word f) (diagCLM_private c z)).comp (diagCLM_private c))) z :=
      ((ContinuousLinearMap.mul ℂ ℂ (wordScale_private c word)).hasFDerivAt).comp z hcomp
    rw [hmul.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      diagCLM_private_single, map_smul, smul_eq_mul, wordScale_private, List.map_cons,
      List.prod_cons]
    change wordScale_private c word *
      (c i * complexProfileJet (i :: word) f (diagCLM_private c z)) =
      (c i * wordScale_private c word) * complexProfileJet (i :: word) f (diagCLM_private c z)
    ring

private def residualScale_private (S : AdditiveBSpec) :
    ComplexSpace (S.left.count + S.right.count + 1) :=
  Fin.append
    (fun _ : Fin (S.left.count + S.right.count) => ((S.profileRadius / 2 : ℝ) : ℂ))
    (fun _ : Fin 1 => ((S.stateRadius / 2 : ℝ) : ℂ))

private def formalArg_private (S : AdditiveBSpec) (x : AdditiveBSlowArguments S)
    (y : ComplexSpace (S.left.count + S.right.count + 1)) :
    ComplexSpace (S.slow.count + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append (Fin.append
    (fun i => formalProfiles S x (Fin.castAdd 1 i))
    (fun i => y (Fin.castAdd 1 (Fin.castAdd S.right.count i))))
    (fun i => y (Fin.castAdd 1 (Fin.natAdd S.left.count i))))
    (fun _ : Fin 1 => formalState S x + y (Fin.last (S.left.count + S.right.count))))
    (fun i => x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)))

private theorem analyticAt_formalArg_private (S : AdditiveBSpec) (x : AdditiveBSlowArguments S)
    (y : ComplexSpace (S.left.count + S.right.count + 1)) :
    AnalyticAt ℂ (formalArg_private S x) y := by
  have hσ : AnalyticAt ℂ (fun y' => formalState S x + y' (Fin.last (S.left.count + S.right.count))) y :=
    analyticAt_const.add
      ((ContinuousLinearMap.proj (Fin.last (S.left.count + S.right.count)) :
        ComplexSpace (S.left.count + S.right.count + 1) →L[ℂ] ℂ).analyticAt y)
  exact analytic_fieldAppend (fun i : Fin S.slow.count => formalProfiles S x (Fin.castAdd 1 i))
    (fun i => Fin.castAdd 1 (Fin.castAdd S.right.count i))
    (fun i => Fin.castAdd 1 (Fin.natAdd S.left.count i))
    (fun y' => formalState S x + y' (Fin.last (S.left.count + S.right.count)))
    (fun i => x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))) y hσ

private theorem continuous_formalArg_private (S : AdditiveBSpec) (x : AdditiveBSlowArguments S) :
    Continuous (formalArg_private S x) :=
  continuous_iff_continuousAt.2 fun y =>
    (analyticAt_formalArg_private S x y).differentiableAt.continuousAt

private def formalEmbed_private (S : AdditiveBSpec) (x : AdditiveBSlowArguments S)
    (y : ComplexSpace (S.left.count + S.right.count + 1)) :
    ComplexSpace (S.slow.count + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  formalArg_private S x (diagCLM_private (residualScale_private S) y)

private theorem analyticAt_formalEmbed_private (S : AdditiveBSpec) (x : AdditiveBSlowArguments S)
    (y : ComplexSpace (S.left.count + S.right.count + 1)) :
    AnalyticAt ℂ (formalEmbed_private S x) y :=
  (analyticAt_formalArg_private S x (diagCLM_private (residualScale_private S) y)).comp
    ((diagCLM_private (residualScale_private S)).analyticAt y)

private theorem formalEmbed_mem_domain_of_box (S : AdditiveBSpec)
    {F : ResidualFormalSeries S}
    (hFρ : 8 * F.profileRadius ≤ min S.profileRadius (1 / 2))
    (hFo : 8 * F.ordinaryRadius ≤ min S.parameterRadius S.stateRadius)
    {x : AdditiveBSlowArguments S}
    (hx : x ∈ additiveBFormalBox S (2 * F.profileRadius) (2 * F.ordinaryRadius))
    {y : ComplexSpace (S.left.count + S.right.count + 1)}
    (hy : y ∈ Metric.closedBall 0 1) :
    formalEmbed_private S x y ∈ S.field.domain := by
  have hprof_box := hx.1
  have hord_box := hx.2
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  have hs_pos := S.stateRadius_positive
  have hp_pos := S.profileRadius_positive
  have hFρ_le : 2 * F.profileRadius < S.profileRadius := by
    have : 8 * F.profileRadius ≤ S.profileRadius := hFρ.trans (min_le_left _ _)
    linarith [F.profileRadius_positive]
  have hFo_state : 2 * F.ordinaryRadius < S.stateRadius / 2 := by
    have : 8 * F.ordinaryRadius ≤ S.stateRadius := hFo.trans (min_le_right _ _)
    linarith [F.ordinaryRadius_positive]
  have hFo_param : 2 * F.ordinaryRadius < S.parameterRadius := by
    have : 8 * F.ordinaryRadius ≤ S.parameterRadius := hFo.trans (min_le_left _ _)
    linarith [F.ordinaryRadius_positive]
  have hstate_le : ‖formalState S x - (S.stateCenter : ℂ)‖ < S.stateRadius / 2 := by
    have hle := norm_le_pi_norm ((fun i : Fin (1 + S.ordinaryDimension) =>
      x (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S) 0
    have hidx0 : Fin.castAdd S.ordinaryDimension (0 : Fin 1) = (0 : Fin (1 + S.ordinaryDimension)) := by
      ext; simp
    have hblock0 : x (Fin.natAdd (S.slow.count + 1) (0 : Fin (1 + S.ordinaryDimension))) =
        formalState S x := by rw [formalState, hidx0]
    have hcenter0 : additiveBSlowCenter S 0 = (S.stateCenter : ℂ) := by
      rw [additiveBSlowCenter, ← hidx0, Fin.append_left]
    rw [Pi.sub_apply, hblock0, hcenter0] at hle
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hord_box hFo_state.le)
  have hparam_le : ‖(fun i : Fin S.ordinaryDimension =>
      x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))) -
      complexify S.parameterCenter‖ < S.parameterRadius := by
    have hle : ∀ i : Fin S.ordinaryDimension,
        ‖x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)) -
          complexify S.parameterCenter i‖ ≤
        ‖(fun i : Fin (1 + S.ordinaryDimension) => x (Fin.natAdd (S.slow.count + 1) i)) -
          additiveBSlowCenter S‖ := by
      intro i
      have h := norm_le_pi_norm ((fun i : Fin (1 + S.ordinaryDimension) =>
        x (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S) (Fin.natAdd 1 i)
      rw [Pi.sub_apply] at h
      simpa [additiveBSlowCenter, Fin.append_right] using h
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hle)
      (lt_of_lt_of_le hord_box hFo_param.le)
  dsimp [formalEmbed_private, formalArg_private]
  refine S.larger_room _ _ _ _ _ ?_ ?_ ?_ ?_ hparam_le
  · refine lt_of_le_of_lt ?_ (lt_trans hprof_box hFρ_le)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    exact norm_le_pi_norm _ (Fin.castAdd 1 i)
  · have hle : ‖fun i => diagCLM_private (residualScale_private S) y
        (Fin.castAdd 1 (Fin.castAdd S.right.count i))‖ ≤ S.profileRadius / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      simp only [diagCLM_private_apply]
      have hcast : residualScale_private S (Fin.castAdd 1 (Fin.castAdd S.right.count i)) =
          ((S.profileRadius / 2 : ℝ) : ℂ) := Fin.append_left _ _ _
      rw [hcast, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hy_i : ‖y (Fin.castAdd 1 (Fin.castAdd S.right.count i))‖ ≤ 1 :=
        (norm_le_pi_norm y _).trans hy
      nlinarith
    exact lt_of_le_of_lt hle (by linarith)
  · have hle : ‖fun i => diagCLM_private (residualScale_private S) y
        (Fin.castAdd 1 (Fin.natAdd S.left.count i))‖ ≤ S.profileRadius / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      simp only [diagCLM_private_apply]
      have hcast : residualScale_private S (Fin.castAdd 1 (Fin.natAdd S.left.count i)) =
          ((S.profileRadius / 2 : ℝ) : ℂ) := Fin.append_left _ _ _
      rw [hcast, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hy_i : ‖y (Fin.castAdd 1 (Fin.natAdd S.left.count i))‖ ≤ 1 :=
        (norm_le_pi_norm y _).trans hy
      nlinarith
    exact lt_of_le_of_lt hle (by linarith)
  · have hlast : ‖diagCLM_private (residualScale_private S) y
        (Fin.last (S.left.count + S.right.count))‖ ≤ S.stateRadius / 2 := by
      simp only [diagCLM_private_apply]
      have hlast_eq : residualScale_private S (Fin.last (S.left.count + S.right.count)) =
          ((S.stateRadius / 2 : ℝ) : ℂ) := by
        change residualScale_private S (Fin.natAdd (S.left.count + S.right.count) (0 : Fin 1)) = _
        exact Fin.append_right _ _ (0 : Fin 1)
      rw [hlast_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hy_last : ‖y (Fin.last _)‖ ≤ 1 := (norm_le_pi_norm y _).trans hy
      nlinarith
    have htri : ‖formalState S x + diagCLM_private (residualScale_private S) y (Fin.last _) -
        (S.stateCenter : ℂ)‖ ≤
        ‖formalState S x - (S.stateCenter : ℂ)‖ +
          ‖diagCLM_private (residualScale_private S) y (Fin.last _)‖ := by
      have : formalState S x + diagCLM_private (residualScale_private S) y (Fin.last _) -
          (S.stateCenter : ℂ) =
          (formalState S x - (S.stateCenter : ℂ)) +
            diagCLM_private (residualScale_private S) y (Fin.last _) := by ring
      rw [this]
      exact norm_add_le _ _
    exact lt_of_le_of_lt htri (by linarith)

private theorem prod_map_flatMap_replicate_private {α β : Type*} [CommMonoid β]
    (l : List α) (c : α → β) (ν : α → ℕ) :
    ((l.flatMap (fun i => List.replicate (ν i) i)).map c).prod =
      (l.map (fun i => (c i) ^ (ν i))).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, List.map_cons, List.prod_cons, ih]

private theorem norm_wordScale_residualScale_private (S : AdditiveBSpec)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    ‖wordScale_private (residualScale_private S)
        ((List.finRange (S.left.count + S.right.count + 1)).flatMap
          (fun i => List.replicate (α i) i))‖ =
      (S.profileRadius / 2) ^ (∑ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i)) *
      (S.stateRadius / 2) ^ (α (Fin.last (S.left.count + S.right.count))) := by
  have hword : wordScale_private (residualScale_private S)
        ((List.finRange (S.left.count + S.right.count + 1)).flatMap
          (fun i => List.replicate (α i) i)) =
      ((S.profileRadius / 2 : ℝ) : ℂ) ^
        (∑ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i)) *
      ((S.stateRadius / 2 : ℝ) : ℂ) ^ (α (Fin.last (S.left.count + S.right.count))) := by
    dsimp [wordScale_private]
    rw [prod_map_flatMap_replicate_private, ← Fin.prod_univ_def, Fin.prod_univ_castSucc]
    have hcast : ∀ i : Fin (S.left.count + S.right.count),
        residualScale_private S (Fin.castSucc i) = ((S.profileRadius / 2 : ℝ) : ℂ) :=
      fun i => Fin.append_left _ _ i
    have hlast : residualScale_private S (Fin.last (S.left.count + S.right.count)) =
        ((S.stateRadius / 2 : ℝ) : ℂ) := by
      change residualScale_private S (Fin.natAdd (S.left.count + S.right.count) (0 : Fin 1)) = _
      exact Fin.append_right _ _ (0 : Fin 1)
    have hprod_fast : ∏ i : Fin (S.left.count + S.right.count),
        (residualScale_private S (Fin.castSucc i)) ^ (α (Fin.castSucc i)) =
        ((S.profileRadius / 2 : ℝ) : ℂ) ^
          (∑ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i)) := by
      rw [Finset.prod_congr rfl (fun i _ => by rw [hcast i])]
      exact Finset.prod_pow_eq_pow_sum Finset.univ (fun i => α (Fin.castAdd 1 i)) _
    rw [hprod_fast, hlast]
  have hp : 0 ≤ S.profileRadius / 2 := by linarith [S.profileRadius_positive]
  have hs : 0 ≤ S.stateRadius / 2 := by linarith [S.stateRadius_positive]
  rw [hword, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hp, Complex.norm_real, Real.norm_of_nonneg hs]

private lemma norm_residualFormalTaylor_le_of_box (S : AdditiveBSpec)
    {F : ResidualFormalSeries S}
    (hFρ : 8 * F.profileRadius ≤ min S.profileRadius (1 / 2))
    (hFo : 8 * F.ordinaryRadius ≤ min S.parameterRadius S.stateRadius)
    {x : AdditiveBSlowArguments S}
    (hx : x ∈ additiveBFormalBox S (2 * F.profileRadius) (2 * F.ordinaryRadius))
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    ‖residualFormalTaylor S x α‖ ≤ residualFieldMajorant S α := by
  by_cases hpure : ∀ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i) = 0
  · have hxBox : x ∈ residualFormalFieldBox S := by
      dsimp [residualFormalFieldBox, additiveBFormalBox]
      refine ⟨?_, ?_⟩
      · have : 2 * F.profileRadius < min S.profileRadius (1 / 2) := by
          have h1 : 8 * F.profileRadius ≤ min S.profileRadius (1 / 2) := hFρ
          linarith [F.profileRadius_positive]
        exact lt_trans hx.1 this
      · have : 2 * F.ordinaryRadius < min S.parameterRadius S.stateRadius := by
          have h1 : 8 * F.ordinaryRadius ≤ min S.parameterRadius S.stateRadius := hFo
          linarith [F.ordinaryRadius_positive]
        exact lt_trans hx.2 this
    rw [residualFormalTaylor_pure S x hxBox α hpure, norm_zero]
    exact residualFieldMajorant_nonneg S α
  · let m := S.left.count + S.right.count + 1
    let word := (List.finRange m).flatMap (fun i => List.replicate (α i) i)
    let f : ComplexSpace m → ℂ := fun y =>
      residualFormalFieldValue S x (fun i => y (Fin.castAdd 1 i))
        (formalState S x + y (Fin.last (S.left.count + S.right.count)))
    let φ : ComplexSpace m → ℂ := fun y => f (diagCLM_private (residualScale_private S) y)
    have hf_app : (fun X : ComplexSpace m => f (@Fin.append m 0 ℂ X 0)) = f := by
      funext X
      have : @Fin.append m 0 ℂ X 0 = X := funext fun i => Fin.append_left X 0 i
      rw [this]
    have hφ_eq : φ = S.field.value ∘ formalEmbed_private S x := by funext y; rfl
    have hφ_anal : AnalyticOnNhd ℂ φ (Metric.closedBall 0 1) := by
      intro y hy
      rw [hφ_eq]
      exact (S.field.analytic _ (formalEmbed_mem_domain_of_box S hFρ hFo hx hy)).comp
        (analyticAt_formalEmbed_private S x y)
    have hφ_bound : ∀ y ∈ Metric.closedBall (0 : ComplexSpace m) 1, ‖φ y‖ ≤ S.field.bound := by
      intro y hy
      rw [hφ_eq]
      exact S.field.bounded _ (formalEmbed_mem_domain_of_box S hFρ hFo hx hy)
    have hjet := Hilbert16.AdditivePrimitives.norm_complexProfileJet_le hφ_anal zero_lt_one Subset.rfl hφ_bound word
    rw [jetWord_length_private α, div_one] at hjet
    let V := (formalArg_private S x) ⁻¹' S.field.domain
    have hV_open : IsOpen V := S.field.domain_open.preimage (continuous_formalArg_private S x)
    have hf_anal : AnalyticOnNhd ℂ f V := by
      intro y hy
      have h1 : f = S.field.value ∘ formalArg_private S x := by funext z; rfl
      rw [h1]
      exact (S.field.analytic _ hy).comp (analyticAt_formalArg_private S x y)
    have hmaps : ∀ y ∈ Metric.ball (0 : ComplexSpace m) 1,
        diagCLM_private (residualScale_private S) y ∈ V :=
      fun y hy => formalEmbed_mem_domain_of_box S hFρ hFo hx (Metric.ball_subset_closedBall hy)
    have h0_mem : (0 : ComplexSpace m) ∈ Metric.ball (0 : ComplexSpace m) 1 :=
      Metric.mem_ball_self zero_lt_one
    have hdiag := jet_comp_diag_private Metric.isOpen_ball hf_anal
      (residualScale_private S) hmaps word h0_mem
    rw [map_zero] at hdiag
    have hw_pos : 0 < ‖wordScale_private (residualScale_private S) word‖ := by
      rw [norm_wordScale_residualScale_private]
      have hp : 0 < S.profileRadius / 2 := by linarith [S.profileRadius_positive]
      have hs : 0 < S.stateRadius / 2 := by linarith [S.stateRadius_positive]
      exact mul_pos (pow_pos hp _) (pow_pos hs _)
    have hdiag_norm : ‖complexProfileJet word φ 0‖ =
        ‖wordScale_private (residualScale_private S) word‖ * ‖complexProfileJet word f 0‖ := by
      rw [hdiag, norm_mul]
    have hf_jet_norm : ‖complexProfileJet word f 0‖ =
        ‖complexProfileJet word φ 0‖ / ‖wordScale_private (residualScale_private S) word‖ := by
      rw [hdiag_norm, mul_div_cancel_left₀ _ hw_pos.ne']
    let N := ∑ i : Fin m, α i
    let fact := ∏ i : Fin m, ((α i).factorial : ℝ)
    have hfact_pos : 0 < fact :=
      Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos (α i))
    have hnorm_fact : ‖∏ i : Fin m, ((α i).factorial : ℂ)‖ = fact := by
      rw [norm_prod]
      exact Finset.prod_congr rfl fun i _ => Complex.norm_natCast _
    have hdiv_fact : (N : ℝ) ^ N / fact ≤ (Real.exp 1 * (m : ℝ)) ^ N := by
      rw [div_le_iff₀ hfact_pos]
      exact pow_self_le_exp_pow_mul_prod_factorial_private α
    have hbound_pos : 0 ≤ S.field.bound := S.field.bound_positive.le
    have hjet_step : ‖complexProfileJet word f 0‖ / fact ≤
        S.field.bound * (Real.exp 1 * (m : ℝ)) ^ N /
          ‖wordScale_private (residualScale_private S) word‖ := by
      rw [hf_jet_norm, div_div, mul_comm, ← div_div]
      refine div_le_div_of_nonneg_right ?_ hw_pos.le
      calc ‖complexProfileJet word φ 0‖ / fact
          ≤ (S.field.bound * (N : ℝ) ^ N) / fact :=
            div_le_div_of_nonneg_right hjet hfact_pos.le
        _ = S.field.bound * ((N : ℝ) ^ N / fact) := by rw [mul_div_assoc]
        _ ≤ S.field.bound * (Real.exp 1 * (m : ℝ)) ^ N :=
            mul_le_mul_of_nonneg_left hdiv_fact hbound_pos
    let s_fast := ∑ i : Fin (S.left.count + S.right.count), α (Fin.castAdd 1 i)
    let s_state := α (Fin.last (S.left.count + S.right.count))
    have hN_split : N = s_fast + s_state := Fin.sum_univ_castSucc α
    have hpow_add : (Real.exp 1 * (m : ℝ)) ^ N =
        (Real.exp 1 * (m : ℝ)) ^ s_fast * (Real.exp 1 * (m : ℝ)) ^ s_state := by
      rw [hN_split, pow_add]
    have h_fast_scale : (Real.exp 1 * (m : ℝ)) / (S.profileRadius / 2) =
        residualCauchyConstant S / S.profileRadius := by
      dsimp [residualCauchyConstant]
      rw [div_div_eq_mul_div]
      ring
    have h_state_scale : (Real.exp 1 * (m : ℝ)) / (S.stateRadius / 2) =
        residualCauchyConstant S / S.stateRadius := by
      dsimp [residualCauchyConstant]
      rw [div_div_eq_mul_div]
      ring
    have h_scale_comb : (Real.exp 1 * (m : ℝ)) ^ N /
        ‖wordScale_private (residualScale_private S) word‖ =
        (residualCauchyConstant S / S.profileRadius) ^ s_fast *
        (residualCauchyConstant S / S.stateRadius) ^ s_state := by
      rw [norm_wordScale_residualScale_private, hpow_add, mul_div_mul_comm, ← div_pow, ← div_pow,
        h_fast_scale, h_state_scale]
    have hfinal : S.field.bound * (Real.exp 1 * (m : ℝ)) ^ N /
        ‖wordScale_private (residualScale_private S) word‖ =
        residualFieldMajorant S α := by
      rw [mul_div_assoc, h_scale_comb]
      dsimp [residualFieldMajorant, s_fast, s_state]
      simp only [hpure, ↓reduceIte]
      ring
    unfold residualFormalTaylor profileTaylorCoefficient
    rw [hf_app, norm_div, hnorm_fact]
    exact hjet_step.trans_eq hfinal

private lemma formalMajorant_le_tailConstant_div_fastRadius {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (kind : Bool) (r : AdditiveBTailRequest S)
    (d j : ℕ) (ν : Fin r.dimension → ℕ) :
    F.formalMajorant kind r d j ν ≤
      (F.tailConstant kind r d ^ (j + 1) * (j.factorial : ℝ)) /
        F.fastRadius ^ additiveFastDegree ν := by
  have hterm := (F.formal_summable kind r d j).le_tsum ν (fun ν' _ =>
    mul_nonneg (F.formalMajorant_nonnegative kind r d j ν')
      (pow_nonneg F.fastRadius_positive.le _))
  apply (le_div_iff₀ (pow_pos F.fastRadius_positive _)).2
  exact hterm.trans (F.formal_tail_gevrey kind r d j)

private lemma norm_residualFormalCoeff_le_formalMajorant {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    {x : AdditiveBSlowArguments S}
    (hx : x ∈ additiveBFormalBox S (4 * F.profileRadius) (4 * F.ordinaryRadius))
    (kind : Bool) (r : AdditiveBTailRequest S) (ν : Fin r.dimension → ℕ) (j : ℕ) :
    ‖residualFormalCoeffs S kind (r.index ν) j x‖ ≤ F.formalMajorant kind r 0 j ν := by
  have h := F.formal_majorizes kind r 0 j ν x hx
  rw [additiveBFormalEntry_stateOrder_zero] at h
  rw [hF] at h
  exact h

private lemma norm_residualFormalStateDeriv_le_formalMajorant {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    {x : AdditiveBSlowArguments S}
    (hx : x ∈ additiveBFormalBox S (4 * F.profileRadius) (4 * F.ordinaryRadius))
    (r : AdditiveBTailRequest S) (ν : Fin r.dimension → ℕ) (j : ℕ) :
    ‖formalStateDeriv S (residualFormalCoeffs S true (r.index ν) j) x‖ ≤
      F.formalMajorant true r 1 j ν := by
  have h := F.formal_majorizes true r 1 j ν x hx
  rw [additiveBFormalEntry_stateOrder_one] at h
  rw [hF] at h
  exact h

private lemma norm_residualFormalCoeff_le_tailBound {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    {x : AdditiveBSlowArguments S}
    (hx : x ∈ additiveBFormalBox S (4 * F.profileRadius) (4 * F.ordinaryRadius))
    (kind : Bool) (r : AdditiveBTailRequest S) (ν : Fin r.dimension → ℕ) (j : ℕ) :
    ‖residualFormalCoeffs S kind (r.index ν) j x‖ ≤
      (F.tailConstant kind r 0 ^ (j + 1) * (j.factorial : ℝ)) /
        F.fastRadius ^ additiveFastDegree ν := by
  exact (norm_residualFormalCoeff_le_formalMajorant F hF hx kind r ν j).trans
    (formalMajorant_le_tailConstant_div_fastRadius F kind r 0 j ν)

private lemma norm_residualFormalStateDeriv_le_tailBound {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    {x : AdditiveBSlowArguments S}
    (hx : x ∈ additiveBFormalBox S (4 * F.profileRadius) (4 * F.ordinaryRadius))
    (r : AdditiveBTailRequest S) (ν : Fin r.dimension → ℕ) (j : ℕ) :
    ‖formalStateDeriv S (residualFormalCoeffs S true (r.index ν) j) x‖ ≤
      (F.tailConstant true r 1 ^ (j + 1) * (j.factorial : ℝ)) /
        F.fastRadius ^ additiveFastDegree ν := by
  exact (norm_residualFormalStateDeriv_le_formalMajorant F hF hx r ν j).trans
    (formalMajorant_le_tailConstant_div_fastRadius F true r 1 j ν)

private lemma norm_ringCompositionCoefficient_le_residualMajorant {S : AdditiveBSpec}
    (x : AdditiveBSlowArguments S) (t : AdditiveFastIndex S → ℂ)
    (β : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S)
    (hfield : ∀ α, ‖residualFormalTaylor S x α‖ ≤ residualFieldMajorant S α)
    (ht : ∀ ν, ‖t ν‖ ≤ β ν) :
    ‖ringCompositionCoefficient (fun α => residualFormalTaylor S x α) t μ‖ ≤
      residualCompositionMajorant S β μ := by
  classical
  let N := additiveFastDegree μ
  let m : Fin (S.left.count + S.right.count) →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  have hF : ∀ a, ‖(ringFastPolynomial N (fun α => residualFormalTaylor S x α)).coeff a‖ ≤
      (realFastPolynomial N (residualFieldMajorant S)).coeff a := by
    intro a
    change ‖(ringFastPolynomial N (fun α => residualFormalTaylor S x α)).coeff a‖ ≤
      (ringFastPolynomial N (residualFieldMajorant S)).coeff a
    rw [ringFastPolynomial_coeff, ringFastPolynomial_coeff]
    split_ifs with ha
    · exact hfield (fun i => a i)
    · simp
  have hT : ∀ a, ‖(ringFastPolynomial N t).coeff a‖ ≤
      (realFastPolynomial N β).coeff a := by
    intro a
    change ‖(ringFastPolynomial N t).coeff a‖ ≤ (ringFastPolynomial N β).coeff a
    rw [ringFastPolynomial_coeff, ringFastPolynomial_coeff]
    split_ifs with ha
    · exact ht (fun i => a i)
    · simp
  have h := norm_coeff_eval₂_le_of_majorant
    (ringFastPolynomial N (fun α => residualFormalTaylor S x α))
    (ringFastPolynomial N (residualFieldMajorant S))
    (ringFastPolynomial N t) (ringFastPolynomial N β) hF hT m
  change ‖(MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin (S.left.count + S.right.count + 1) =>
        if hi : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, hi⟩
        else ringFastPolynomial N t)
      (ringFastPolynomial N (fun α => residualFormalTaylor S x α))).coeff m‖ ≤
    residualCompositionMajorant S β μ
  exact h

private lemma norm_ringConvolutionCoefficient_le_eval {S : AdditiveBSpec}
    (a b : AdditiveFastIndex S → ℂ) (A' B' : AdditiveFastIndex S → ℝ)
    (μ : AdditiveFastIndex S) (f : ℝ) (hf : 0 < f)
    (ha : ∀ ν, ‖a ν‖ ≤ A' ν) (hb : ∀ ν, ‖b ν‖ ≤ B' ν) :
    ‖ringConvolutionCoefficient a b μ‖ ≤
      MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => f)
        (realFastPolynomial (additiveFastDegree μ) A' *
          realFastPolynomial (additiveFastDegree μ) B') /
        f ^ additiveFastDegree μ := by
  classical
  let N := additiveFastDegree μ
  let m : Fin (S.left.count + S.right.count) →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let PA := ringFastPolynomial N a
  let PB := ringFastPolynomial N b
  let PA' := realFastPolynomial N A'
  let PB' := realFastPolynomial N B'
  have hA : ∀ d, ‖PA.coeff d‖ ≤ PA'.coeff d := by
    intro d
    change ‖(ringFastPolynomial N a).coeff d‖ ≤ (ringFastPolynomial N A').coeff d
    rw [ringFastPolynomial_coeff, ringFastPolynomial_coeff]
    split_ifs with hd
    · exact ha (fun i => d i)
    · simp
  have hB : ∀ d, ‖PB.coeff d‖ ≤ PB'.coeff d := by
    intro d
    change ‖(ringFastPolynomial N b).coeff d‖ ≤ (ringFastPolynomial N B').coeff d
    rw [ringFastPolynomial_coeff, ringFastPolynomial_coeff]
    split_ifs with hd
    · exact hb (fun i => d i)
    · simp
  have hmul : ∀ d, ‖(PA * PB).coeff d‖ ≤ (PA' * PB').coeff d := by
    intro d
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun e _ => ?_
    calc ‖PA.coeff e.1 * PB.coeff e.2‖
        = ‖PA.coeff e.1‖ * ‖PB.coeff e.2‖ := norm_mul _ _
      _ ≤ PA'.coeff e.1 * ‖PB.coeff e.2‖ :=
        mul_le_mul_of_nonneg_right (hA e.1) (norm_nonneg _)
      _ ≤ PA'.coeff e.1 * PB'.coeff e.2 :=
        mul_le_mul_of_nonneg_left (hB e.2) ((norm_nonneg _).trans (hA e.1))
  have hmul_nonneg : ∀ d, 0 ≤ (PA' * PB').coeff d := fun d =>
    (norm_nonneg _).trans (hmul d)
  have hsum := sum_coeff_mul_le_eval (PA' * PB') hmul_nonneg
    (fun _ : Fin (S.left.count + S.right.count) => f)
    (fun _ => hf.le) {m}
  have hweights : ∏ i : Fin (S.left.count + S.right.count), f ^ m i =
      f ^ additiveFastDegree μ := by
    rw [additiveFastDegree]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by simp [m]
  simp only [Finset.sum_singleton] at hsum
  rw [hweights] at hsum
  apply (le_div_iff₀ (pow_pos hf _)).2
  calc ‖ringConvolutionCoefficient a b μ‖ * f ^ additiveFastDegree μ
      ≤ (PA' * PB').coeff m * f ^ additiveFastDegree μ := by
        unfold ringConvolutionCoefficient
        change ‖(PA * PB).coeff m‖ * _ ≤ _
        exact mul_le_mul_of_nonneg_right (hmul m) (pow_nonneg hf.le _)
    _ ≤ MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => f) (PA' * PB') := hsum

private def formalFastMajorantBase {S : AdditiveBSpec} (F : ResidualFormalSeries S) : ℝ :=
  max 1 F.fastRadius⁻¹

private lemma one_le_formalFastMajorantBase {S : AdditiveBSpec} (F : ResidualFormalSeries S) :
    1 ≤ formalFastMajorantBase F := le_max_left _ _

private lemma nonneg_formalFastMajorantBase {S : AdditiveBSpec} (F : ResidualFormalSeries S) :
    0 ≤ formalFastMajorantBase F := (one_le_formalFastMajorantBase F).trans' zero_le_one

private lemma residualRequestBlock_downward {S : AdditiveBSpec} {r : AdditiveBTailRequest S}
    {μ ν : AdditiveFastIndex S} (hμ : μ ∈ residualRequestBlock r) (hν : ν ≤ μ) :
    ν ∈ residualRequestBlock r := by
  cases r with
  | left m =>
      change residualLeftPart μ ≤ m at hμ
      change residualLeftPart ν ≤ m
      intro i
      exact (hν (Fin.castAdd S.right.count i)).trans (hμ i)
  | right n =>
      change residualRightPart μ ≤ n at hμ
      change residualRightPart ν ≤ n
      intro i
      exact (hν (Fin.natAdd S.left.count i)).trans (hμ i)

private lemma formalBox_two_subset_four {S : AdditiveBSpec} (F : ResidualFormalSeries S)
    {x : AdditiveBSlowArguments S}
    (hx : x ∈ additiveBFormalBox S (2 * F.profileRadius) (2 * F.ordinaryRadius)) :
    x ∈ additiveBFormalBox S (4 * F.profileRadius) (4 * F.ordinaryRadius) := by
  refine ⟨lt_trans hx.1 ?_, lt_trans hx.2 ?_⟩ <;>
    nlinarith [F.profileRadius_positive, F.ordinaryRadius_positive]

private lemma norm_residualFormalCoeff_le_uniformGevrey {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    (r : AdditiveBTailRequest S) {μ : AdditiveFastIndex S}
    (hμ : μ ∈ residualRequestBlock r) {x : AdditiveBSlowArguments S}
    (hx : x ∈ additiveBFormalBox S (2 * F.profileRadius) (2 * F.ordinaryRadius))
    (kind : Bool) (j : ℕ) :
    ‖residualFormalCoeffs S kind μ j x‖ ≤
      requestTailBound F r ^ (j + 1) * (j.factorial : ℝ) *
        formalFastMajorantBase F ^ additiveFastDegree μ := by
  classical
  obtain ⟨r', hr', ν, hindex, hdegree⟩ := exists_request_of_mem_block hμ
  subst μ
  let D := requestTailBound F r
  let L := formalFastMajorantBase F
  have hD1 : 1 ≤ D := one_le_requestTailBound F r
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hL1 : 1 ≤ L := one_le_formalFastMajorantBase F
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hInvL : F.fastRadius⁻¹ ≤ L := le_max_right _ _
  have hInv0 : 0 ≤ F.fastRadius⁻¹ := inv_nonneg.mpr F.fastRadius_positive.le
  have hx4 := formalBox_two_subset_four F hx
  have htail := norm_residualFormalCoeff_le_tailBound F hF hx4 kind r' ν j
  have hconstant : F.tailConstant kind r' 0 ≤ D :=
    tailConstant_le_requestTailBound F hr' kind 0 (by omega)
  have hconstant_nonneg : 0 ≤ F.tailConstant kind r' 0 :=
    (F.tailConstant_positive kind r' 0).le
  have hfactorial : 0 ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
  have hpow_constant : F.tailConstant kind r' 0 ^ (j + 1) ≤ D ^ (j + 1) :=
    pow_le_pow_left₀ hconstant_nonneg hconstant _
  have hpow_radius : (F.fastRadius⁻¹) ^ additiveFastDegree ν ≤
      L ^ additiveFastDegree ν :=
    pow_le_pow_left₀ hInv0 hInvL _
  have hpow_degree : L ^ additiveFastDegree ν ≤ L ^ additiveFastDegree (r'.index ν) :=
    pow_le_pow_right₀ hL1 hdegree
  calc
    ‖residualFormalCoeffs S kind (r'.index ν) j x‖ ≤
        (F.tailConstant kind r' 0 ^ (j + 1) * (j.factorial : ℝ)) /
          F.fastRadius ^ additiveFastDegree ν := htail
    _ = (F.tailConstant kind r' 0 ^ (j + 1) * (j.factorial : ℝ)) *
          (F.fastRadius⁻¹) ^ additiveFastDegree ν := by
        rw [div_eq_mul_inv, inv_pow]
    _ ≤ (D ^ (j + 1) * (j.factorial : ℝ)) *
          (F.fastRadius⁻¹) ^ additiveFastDegree ν :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow_constant hfactorial)
          (pow_nonneg hInv0 _)
    _ ≤ (D ^ (j + 1) * (j.factorial : ℝ)) *
          L ^ additiveFastDegree ν :=
        mul_le_mul_of_nonneg_left hpow_radius (mul_nonneg (pow_nonneg hD0 _) hfactorial)
    _ ≤ (D ^ (j + 1) * (j.factorial : ℝ)) *
          L ^ additiveFastDegree (r'.index ν) :=
        mul_le_mul_of_nonneg_left hpow_degree (mul_nonneg (pow_nonneg hD0 _) hfactorial)

private lemma norm_residualFormalStateDeriv_le_uniformGevrey {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    (r : AdditiveBTailRequest S) {μ : AdditiveFastIndex S}
    (hμ : μ ∈ residualRequestBlock r) {x : AdditiveBSlowArguments S}
    (hx : x ∈ additiveBFormalBox S (2 * F.profileRadius) (2 * F.ordinaryRadius))
    (j : ℕ) :
    ‖formalStateDeriv S (residualFormalCoeffs S true μ j) x‖ ≤
      requestTailBound F r ^ (j + 1) * (j.factorial : ℝ) *
        formalFastMajorantBase F ^ additiveFastDegree μ := by
  classical
  obtain ⟨r', hr', ν, hindex, hdegree⟩ := exists_request_of_mem_block hμ
  subst μ
  let D := requestTailBound F r
  let L := formalFastMajorantBase F
  have hD1 : 1 ≤ D := one_le_requestTailBound F r
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hL1 : 1 ≤ L := one_le_formalFastMajorantBase F
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hInvL : F.fastRadius⁻¹ ≤ L := le_max_right _ _
  have hInv0 : 0 ≤ F.fastRadius⁻¹ := inv_nonneg.mpr F.fastRadius_positive.le
  have hx4 := formalBox_two_subset_four F hx
  have htail := norm_residualFormalStateDeriv_le_tailBound F hF hx4 r' ν j
  have hconstant : F.tailConstant true r' 1 ≤ D :=
    tailConstant_le_requestTailBound F hr' true 1 (by omega)
  have hconstant_nonneg : 0 ≤ F.tailConstant true r' 1 :=
    (F.tailConstant_positive true r' 1).le
  have hfactorial : 0 ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
  have hpow_constant : F.tailConstant true r' 1 ^ (j + 1) ≤ D ^ (j + 1) :=
    pow_le_pow_left₀ hconstant_nonneg hconstant _
  have hpow_radius : (F.fastRadius⁻¹) ^ additiveFastDegree ν ≤
      L ^ additiveFastDegree ν :=
    pow_le_pow_left₀ hInv0 hInvL _
  have hpow_degree : L ^ additiveFastDegree ν ≤ L ^ additiveFastDegree (r'.index ν) :=
    pow_le_pow_right₀ hL1 hdegree
  calc
    ‖formalStateDeriv S (residualFormalCoeffs S true (r'.index ν) j) x‖ ≤
        (F.tailConstant true r' 1 ^ (j + 1) * (j.factorial : ℝ)) /
          F.fastRadius ^ additiveFastDegree ν := htail
    _ = (F.tailConstant true r' 1 ^ (j + 1) * (j.factorial : ℝ)) *
          (F.fastRadius⁻¹) ^ additiveFastDegree ν := by
        rw [div_eq_mul_inv, inv_pow]
    _ ≤ (D ^ (j + 1) * (j.factorial : ℝ)) *
          (F.fastRadius⁻¹) ^ additiveFastDegree ν :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow_constant hfactorial)
          (pow_nonneg hInv0 _)
    _ ≤ (D ^ (j + 1) * (j.factorial : ℝ)) *
          L ^ additiveFastDegree ν :=
        mul_le_mul_of_nonneg_left hpow_radius (mul_nonneg (pow_nonneg hD0 _) hfactorial)
    _ ≤ (D ^ (j + 1) * (j.factorial : ℝ)) *
          L ^ additiveFastDegree (r'.index ν) :=
        mul_le_mul_of_nonneg_left hpow_degree (mul_nonneg (pow_nonneg hD0 _) hfactorial)

private lemma norm_residualFormalTruncation_eval_le {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    (r : AdditiveBTailRequest S) {μ : AdditiveFastIndex S}
    (hμ : μ ∈ residualRequestBlock r) {x : AdditiveBSlowArguments S}
    (hx : x ∈ additiveBFormalBox S (2 * F.profileRadius) (2 * F.ordinaryRadius))
    (kind : Bool) (J : ℕ) (hJ : 1 ≤ J) (h : ℂ)
    (hh : ‖h‖ ≤ 1 / (4 * requestTailBound F r * (J : ℝ))) :
    ‖(residualTruncation (fun j => residualFormalCoeffs S kind μ j x) J).eval h‖ ≤
      2 * requestTailBound F r * formalFastMajorantBase F ^ additiveFastDegree μ := by
  let D := requestTailBound F r
  let L := formalFastMajorantBase F
  have hD1 : 1 ≤ D := one_le_requestTailBound F r
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hL : 0 ≤ L ^ additiveFastDegree μ := pow_nonneg (nonneg_formalFastMajorantBase F) _
  have hc : ∀ j < J, ‖residualFormalCoeffs S kind μ j x‖ ≤
      L ^ additiveFastDegree μ * D ^ (j + 1) * (j.factorial : ℝ) := by
    intro j hj
    calc
      ‖residualFormalCoeffs S kind μ j x‖ ≤
          D ^ (j + 1) * (j.factorial : ℝ) * L ^ additiveFastDegree μ :=
            norm_residualFormalCoeff_le_uniformGevrey F hF r hμ hx kind j
      _ = L ^ additiveFastDegree μ * D ^ (j + 1) * (j.factorial : ℝ) := by ring
  have htr := norm_residualTruncation_eval_le
    (fun j => residualFormalCoeffs S kind μ j x) J h (L ^ additiveFastDegree μ) D
    hL hD hc hh hJ
  calc
    ‖(residualTruncation (fun j => residualFormalCoeffs S kind μ j x) J).eval h‖ ≤
        2 * (L ^ additiveFastDegree μ) * D := htr
    _ = 2 * D * L ^ additiveFastDegree μ := by ring

private lemma norm_residualFormalStateDerivTruncation_eval_le {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    (r : AdditiveBTailRequest S) {μ : AdditiveFastIndex S}
    (hμ : μ ∈ residualRequestBlock r) {x : AdditiveBSlowArguments S}
    (hx : x ∈ additiveBFormalBox S (2 * F.profileRadius) (2 * F.ordinaryRadius))
    (J : ℕ) (hJ : 1 ≤ J) (h : ℂ)
    (hh : ‖h‖ ≤ 1 / (4 * requestTailBound F r * (J : ℝ))) :
    ‖(residualTruncation
        (fun j => formalStateDeriv S (residualFormalCoeffs S true μ j) x) J).eval h‖ ≤
      2 * requestTailBound F r * formalFastMajorantBase F ^ additiveFastDegree μ := by
  let D := requestTailBound F r
  let L := formalFastMajorantBase F
  have hD1 : 1 ≤ D := one_le_requestTailBound F r
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hL : 0 ≤ L ^ additiveFastDegree μ := pow_nonneg (nonneg_formalFastMajorantBase F) _
  have hc : ∀ j < J,
      ‖formalStateDeriv S (residualFormalCoeffs S true μ j) x‖ ≤
        L ^ additiveFastDegree μ * D ^ (j + 1) * (j.factorial : ℝ) := by
    intro j hj
    calc
      ‖formalStateDeriv S (residualFormalCoeffs S true μ j) x‖ ≤
          D ^ (j + 1) * (j.factorial : ℝ) * L ^ additiveFastDegree μ :=
            norm_residualFormalStateDeriv_le_uniformGevrey F hF r hμ hx j
      _ = L ^ additiveFastDegree μ * D ^ (j + 1) * (j.factorial : ℝ) := by ring
  have htr := norm_residualTruncation_eval_le
    (fun j => formalStateDeriv S (residualFormalCoeffs S true μ j) x) J h
    (L ^ additiveFastDegree μ) D
    hL hD hc hh hJ
  calc
    ‖(residualTruncation
        (fun j => formalStateDeriv S (residualFormalCoeffs S true μ j) x) J).eval h‖ ≤
        2 * (L ^ additiveFastDegree μ) * D := htr
    _ = 2 * D * L ^ additiveFastDegree μ := by ring

private lemma residualFormalTransform_zero_index {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    (j : ℕ) (x : AdditiveBSlowArguments S) :
    residualFormalCoeffs S true 0 j x = 0 := by
  have h := F.transform_support 0 j x (by simp [additiveImbalance, additiveLeftCharge, additiveRightCharge])
  rw [hF] at h
  exact h

private lemma residualFormalDrift_zero_index {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    (j : ℕ) (x : AdditiveBSlowArguments S) :
    residualFormalCoeffs S false 0 j x = 0 := by
  have hcharge : additiveLeftCharge S 0 = 0 := by simp [additiveLeftCharge]
  have h := F.drift_support 0 j x (Or.inl hcharge)
  rw [hF] at h
  exact h

private lemma residualFormalStateDeriv_zero_index {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    (j : ℕ) (x : AdditiveBSlowArguments S) :
    formalStateDeriv S (residualFormalCoeffs S true 0 j) x = 0 := by
  simp [formalStateDeriv, residualFormalTransform_zero_index F hF j]

private lemma norm_formalEuler_le_uniformGevrey {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    (r : AdditiveBTailRequest S) {μ : AdditiveFastIndex S}
    (hμ : μ ∈ residualRequestBlock r) {x : AdditiveBSlowArguments S}
    (hx : x ∈ additiveBFormalBox S (2 * F.profileRadius) (2 * F.ordinaryRadius))
    (j : ℕ) :
    ‖formalEuler S (residualFormalCoeffs S true μ j) x‖ ≤
      (1 / formalEulerRadius S) * requestTailBound F r ^ (j + 1) *
        (j.factorial : ℝ) * formalFastMajorantBase F ^ additiveFastDegree μ := by
  classical
  obtain ⟨r', hr', ν, hindex, hdegree⟩ := exists_request_of_mem_block hμ
  subst μ
  let D := requestTailBound F r
  let L := formalFastMajorantBase F
  have hD1 : 1 ≤ D := one_le_requestTailBound F r
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hL1 : 1 ≤ L := one_le_formalFastMajorantBase F
  have hInvL : F.fastRadius⁻¹ ≤ L := le_max_right _ _
  have hInv0 : 0 ≤ F.fastRadius⁻¹ := inv_nonneg.mpr F.fastRadius_positive.le
  have hE0 : 0 ≤ 1 / formalEulerRadius S :=
    div_nonneg zero_le_one (formalEulerRadius_pos S).le
  have hEuler := norm_formalEuler_le_of_box S F ν j hx
  rw [hF] at hEuler
  have htail := formalMajorant_le_tailConstant_div_fastRadius F true r' 0 j ν
  have hconstant : F.tailConstant true r' 0 ≤ D :=
    tailConstant_le_requestTailBound F hr' true 0 (by omega)
  have hconstant_nonneg : 0 ≤ F.tailConstant true r' 0 :=
    (F.tailConstant_positive true r' 0).le
  have hfactorial : 0 ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
  have hpow_constant : F.tailConstant true r' 0 ^ (j + 1) ≤ D ^ (j + 1) :=
    pow_le_pow_left₀ hconstant_nonneg hconstant _
  have hpow_radius : (F.fastRadius⁻¹) ^ additiveFastDegree ν ≤
      L ^ additiveFastDegree ν := pow_le_pow_left₀ hInv0 hInvL _
  have hpow_degree : L ^ additiveFastDegree ν ≤ L ^ additiveFastDegree (r'.index ν) :=
    pow_le_pow_right₀ hL1 hdegree
  have hmajorant : F.formalMajorant true r' 0 j ν ≤
      D ^ (j + 1) * (j.factorial : ℝ) * L ^ additiveFastDegree (r'.index ν) := by
    calc
      F.formalMajorant true r' 0 j ν ≤
          (F.tailConstant true r' 0 ^ (j + 1) * (j.factorial : ℝ)) /
            F.fastRadius ^ additiveFastDegree ν := htail
      _ = (F.tailConstant true r' 0 ^ (j + 1) * (j.factorial : ℝ)) *
            (F.fastRadius⁻¹) ^ additiveFastDegree ν := by rw [div_eq_mul_inv, inv_pow]
      _ ≤ (D ^ (j + 1) * (j.factorial : ℝ)) *
            (F.fastRadius⁻¹) ^ additiveFastDegree ν :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow_constant hfactorial)
            (pow_nonneg hInv0 _)
      _ ≤ (D ^ (j + 1) * (j.factorial : ℝ)) *
            L ^ additiveFastDegree ν :=
          mul_le_mul_of_nonneg_left hpow_radius (mul_nonneg (pow_nonneg hD0 _) hfactorial)
      _ ≤ (D ^ (j + 1) * (j.factorial : ℝ)) *
            L ^ additiveFastDegree (r'.index ν) :=
          mul_le_mul_of_nonneg_left hpow_degree (mul_nonneg (pow_nonneg hD0 _) hfactorial)
  calc
    ‖formalEuler S (residualFormalCoeffs S true (r'.index ν) j) x‖ ≤
        (1 / formalEulerRadius S) * F.formalMajorant true r' 0 j ν := hEuler
    _ ≤ (1 / formalEulerRadius S) *
          (D ^ (j + 1) * (j.factorial : ℝ) * L ^ additiveFastDegree (r'.index ν)) :=
        mul_le_mul_of_nonneg_left hmajorant hE0
    _ = (1 / formalEulerRadius S) * D ^ (j + 1) * (j.factorial : ℝ) *
          formalFastMajorantBase F ^ additiveFastDegree (r'.index ν) := by
        dsimp [D, L]
        ring

private lemma norm_formalEulerMinusIndexTruncation_mul_eval_le {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    (r : AdditiveBTailRequest S) {μ : AdditiveFastIndex S}
    (hμ : μ ∈ residualRequestBlock r) {x : AdditiveBSlowArguments S}
    (hx : x ∈ additiveBFormalBox S (2 * F.profileRadius) (2 * F.ordinaryRadius))
    (J : ℕ) (hJ : 1 ≤ J) (h : ℂ)
    (hh : ‖h‖ ≤ 1 / (4 * requestTailBound F r * (J : ℝ))) :
    ‖h * (residualTruncation
      (fun j => formalEuler S (residualFormalCoeffs S true μ j) x -
        (j : ℂ) * residualFormalCoeffs S true μ j x) J).eval h‖ ≤
      (1 / formalEulerRadius S + 1) * formalFastMajorantBase F ^ additiveFastDegree μ := by
  let D := requestTailBound F r
  let L := formalFastMajorantBase F
  let E := 1 / formalEulerRadius S
  have hD1 : 1 ≤ D := one_le_requestTailBound F r
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hL : 0 ≤ L ^ additiveFastDegree μ := pow_nonneg (nonneg_formalFastMajorantBase F) _
  have hE : 0 < E := div_pos one_pos (formalEulerRadius_pos S)
  have hcoeff : ∀ j < J, ‖formalEuler S (residualFormalCoeffs S true μ j) x -
      (j : ℂ) * residualFormalCoeffs S true μ j x‖ ≤
        (E + (J : ℝ)) * L ^ additiveFastDegree μ * D ^ (j + 1) * (j.factorial : ℝ) := by
    intro j hj
    have hEuler0 := norm_formalEuler_le_uniformGevrey F hF r hμ hx j
    have hEuler : ‖formalEuler S (residualFormalCoeffs S true μ j) x‖ ≤
        E * (D ^ (j + 1) * (j.factorial : ℝ) * L ^ additiveFastDegree μ) := by
      simpa [E, D, L, mul_assoc] using hEuler0
    have hCoeff := norm_residualFormalCoeff_le_uniformGevrey F hF r hμ hx true j
    have hjle : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.le_of_lt hj
    have hM : 0 ≤ D ^ (j + 1) * (j.factorial : ℝ) * L ^ additiveFastDegree μ :=
      mul_nonneg (mul_nonneg (pow_nonneg hD.le _) (Nat.cast_nonneg _)) (pow_nonneg (nonneg_formalFastMajorantBase F) _)
    calc
      ‖formalEuler S (residualFormalCoeffs S true μ j) x -
          (j : ℂ) * residualFormalCoeffs S true μ j x‖ ≤
          ‖formalEuler S (residualFormalCoeffs S true μ j) x‖ +
            ‖(j : ℂ) * residualFormalCoeffs S true μ j x‖ := norm_sub_le _ _
      _ ≤ E * (D ^ (j + 1) * (j.factorial : ℝ) * L ^ additiveFastDegree μ) +
            (j : ℝ) * (D ^ (j + 1) * (j.factorial : ℝ) * L ^ additiveFastDegree μ) := by
          refine add_le_add hEuler ?_
          rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left hCoeff (by positivity)
      _ ≤ (E + (J : ℝ)) *
            (D ^ (j + 1) * (j.factorial : ℝ) * L ^ additiveFastDegree μ) := by
          nlinarith [hM, hjle]
      _ = (E + (J : ℝ)) * L ^ additiveFastDegree μ * D ^ (j + 1) *
            (j.factorial : ℝ) := by ring
  have htr := norm_residualTruncation_eval_le
    (fun j => formalEuler S (residualFormalCoeffs S true μ j) x -
      (j : ℂ) * residualFormalCoeffs S true μ j x) J h
    ((E + (J : ℝ)) * L ^ additiveFastDegree μ) D
    (mul_nonneg (by positivity) (pow_nonneg (nonneg_formalFastMajorantBase F) _)) hD
    hcoeff hh hJ
  have hJreal : 1 ≤ (J : ℝ) := by exact_mod_cast hJ
  have hJpos : 0 < (J : ℝ) := lt_of_lt_of_le zero_lt_one hJreal
  have hratio : (E + (J : ℝ)) / (2 * (J : ℝ)) ≤ E + 1 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [hJreal, hE]
  have hreduce :
      1 / (4 * D * (J : ℝ)) * (2 * ((E + (J : ℝ)) * L ^ additiveFastDegree μ) * D) =
        ((E + (J : ℝ)) / (2 * (J : ℝ))) * L ^ additiveFastDegree μ := by
    field_simp
    ring
  calc
    ‖h * (residualTruncation
      (fun j => formalEuler S (residualFormalCoeffs S true μ j) x -
        (j : ℂ) * residualFormalCoeffs S true μ j x) J).eval h‖ =
        ‖h‖ * ‖(residualTruncation
          (fun j => formalEuler S (residualFormalCoeffs S true μ j) x -
            (j : ℂ) * residualFormalCoeffs S true μ j x) J).eval h‖ := norm_mul _ _
    _ ≤ 1 / (4 * D * (J : ℝ)) *
          (2 * ((E + (J : ℝ)) * L ^ additiveFastDegree μ) * D) := by
        exact mul_le_mul hh htr (norm_nonneg _) (by positivity)
    _ = ((E + (J : ℝ)) / (2 * (J : ℝ))) * L ^ additiveFastDegree μ := hreduce
    _ ≤ (E + 1) * L ^ additiveFastDegree μ :=
        mul_le_mul_of_nonneg_right hratio hL

private lemma norm_residualCompositionPolynomial_coeff_le {S : AdditiveBSpec}
    (x : AdditiveBSlowArguments S) (N : ℕ) (t : AdditiveFastIndex S → ℂ)
    (β : AdditiveFastIndex S → ℝ) (m : Fin (S.left.count + S.right.count) →₀ ℕ)
    (hfield : ∀ α, ‖residualFormalTaylor S x α‖ ≤ residualFieldMajorant S α)
    (ht : ∀ ν, ‖t ν‖ ≤ β ν) :
    ‖(MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (S.left.count + S.right.count + 1) =>
          if hi : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, hi⟩
          else ringFastPolynomial N t)
        (ringFastPolynomial N (fun α => residualFormalTaylor S x α))).coeff m‖ ≤
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (S.left.count + S.right.count + 1) =>
          if hi : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, hi⟩
          else realFastPolynomial N β)
        (realFastPolynomial N (residualFieldMajorant S))).coeff m := by
  classical
  have hF : ∀ a, ‖(ringFastPolynomial N (fun α => residualFormalTaylor S x α)).coeff a‖ ≤
      (realFastPolynomial N (residualFieldMajorant S)).coeff a := by
    intro a
    change ‖(ringFastPolynomial N (fun α => residualFormalTaylor S x α)).coeff a‖ ≤
      (ringFastPolynomial N (residualFieldMajorant S)).coeff a
    rw [ringFastPolynomial_coeff, ringFastPolynomial_coeff]
    split_ifs with ha
    · exact hfield (fun i => a i)
    · simp
  have hT : ∀ a, ‖(ringFastPolynomial N t).coeff a‖ ≤ (realFastPolynomial N β).coeff a := by
    intro a
    change ‖(ringFastPolynomial N t).coeff a‖ ≤ (ringFastPolynomial N β).coeff a
    rw [ringFastPolynomial_coeff, ringFastPolynomial_coeff]
    split_ifs with ha
    · exact ht (fun i => a i)
    · simp
  exact norm_coeff_eval₂_le_of_majorant _ _ _ _ hF hT m

private lemma norm_residualFormalCompositionCoefficient_le_eval {S : AdditiveBSpec}
    (x : AdditiveBSlowArguments S) (t : AdditiveFastIndex S → ℂ)
    (β : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S)
    (f : ℝ) (hf : 0 < f)
    (hfield : ∀ α, ‖residualFormalTaylor S x α‖ ≤ residualFieldMajorant S α)
    (ht : ∀ ν, ‖t ν‖ ≤ β ν) :
    ‖ringCompositionCoefficient (fun α => residualFormalTaylor S x α) t μ‖ ≤
      (MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => f)
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (S.left.count + S.right.count + 1) =>
            if hi : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, hi⟩
            else realFastPolynomial (additiveFastDegree μ) β)
          (realFastPolynomial (additiveFastDegree μ) (residualFieldMajorant S)))) /
        f ^ additiveFastDegree μ := by
  classical
  let N := additiveFastDegree μ
  let m : Fin (S.left.count + S.right.count) →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let P := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i : Fin (S.left.count + S.right.count + 1) =>
      if hi : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, hi⟩
      else realFastPolynomial N β)
    (realFastPolynomial N (residualFieldMajorant S))
  let Q := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i : Fin (S.left.count + S.right.count + 1) =>
      if hi : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, hi⟩
      else ringFastPolynomial N t)
    (ringFastPolynomial N (fun α => residualFormalTaylor S x α))
  have hcoeff (a : Fin (S.left.count + S.right.count) →₀ ℕ) :
      ‖Q.coeff a‖ ≤ P.coeff a := by
    exact norm_residualCompositionPolynomial_coeff_le x N t β a hfield ht
  have hnonneg : ∀ a, 0 ≤ P.coeff a := fun a => (norm_nonneg _).trans (hcoeff a)
  have hsum := sum_coeff_mul_le_eval P hnonneg
    (fun _ : Fin (S.left.count + S.right.count) => f) (fun _ => hf.le) {m}
  have hweights : ∏ i : Fin (S.left.count + S.right.count), f ^ m i =
      f ^ additiveFastDegree μ := by
    rw [additiveFastDegree]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by simp [m]
  simp only [Finset.sum_singleton] at hsum
  rw [hweights] at hsum
  have hcomp := norm_ringCompositionCoefficient_le_residualMajorant x t β μ hfield ht
  change ‖ringCompositionCoefficient (fun α => residualFormalTaylor S x α) t μ‖ ≤ P.coeff m at hcomp
  apply (le_div_iff₀ (pow_pos hf _)).2
  calc
    ‖ringCompositionCoefficient (fun α => residualFormalTaylor S x α) t μ‖ *
        f ^ additiveFastDegree μ ≤ P.coeff m * f ^ additiveFastDegree μ :=
      mul_le_mul_of_nonneg_right hcomp (pow_nonneg hf.le _)
    _ ≤ MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => f) P := hsum

private lemma formalBox_two_subset_residualFormalFieldBox {S : AdditiveBSpec}
    (F : ResidualFormalSeries S)
    (hFρ : 8 * F.profileRadius ≤ min S.profileRadius (1 / 2))
    (hFo : 8 * F.ordinaryRadius ≤ min S.parameterRadius S.stateRadius)
    {x : AdditiveBSlowArguments S}
    (hx : x ∈ additiveBFormalBox S (2 * F.profileRadius) (2 * F.ordinaryRadius)) :
    x ∈ residualFormalFieldBox S := by
  have hprof1 : 8 * F.profileRadius ≤ S.profileRadius :=
    hFρ.trans (min_le_left _ _)
  have hprof2 : 8 * F.profileRadius ≤ 1 / 2 :=
    hFρ.trans (min_le_right _ _)
  have hord1 : 8 * F.ordinaryRadius ≤ S.parameterRadius :=
    hFo.trans (min_le_left _ _)
  have hord2 : 8 * F.ordinaryRadius ≤ S.stateRadius :=
    hFo.trans (min_le_right _ _)
  have hprof : 2 * F.profileRadius < min S.profileRadius (1 / 2) := by
    apply lt_min
    · nlinarith [F.profileRadius_positive, hprof1]
    · nlinarith [F.profileRadius_positive, hprof2]
  have hord : 2 * F.ordinaryRadius < min S.parameterRadius S.stateRadius := by
    apply lt_min
    · nlinarith [F.ordinaryRadius_positive, hord1]
    · nlinarith [F.ordinaryRadius_positive, hord2]
  change x ∈ additiveBFormalBox S (min S.profileRadius (1 / 2))
    (min S.parameterRadius S.stateRadius)
  exact ⟨lt_trans hx.1 hprof, lt_trans hx.2 hord⟩

private lemma abs_rationalWeightedSum_le {n : ℕ} (β : Fin n → ℚ) (m : Fin n → ℕ)
    (N : ℕ) (hm : ∀ i, m i ≤ N) :
    |((∑ i, β i * (m i : ℚ)) : ℝ)| ≤ (∑ i, |(β i : ℝ)|) * (N : ℝ) := by
  have hcast : ((∑ i, β i * (m i : ℚ)) : ℝ) =
      ∑ i, (β i : ℝ) * (m i : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  calc
    |∑ i, (β i : ℝ) * (m i : ℝ)| ≤
        ∑ i, |(β i : ℝ) * (m i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |(β i : ℝ)| * (m i : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        have hm0 : 0 ≤ (m i : ℝ) := Nat.cast_nonneg _
        rw [abs_mul, abs_of_nonneg hm0]
    _ ≤ ∑ i, |(β i : ℝ)| * (N : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm i)) (abs_nonneg _)
    _ = (∑ i, |(β i : ℝ)|) * (N : ℝ) := by rw [Finset.sum_mul]

private lemma additiveLeftCharge_le_weightSum_mul_degree (S : AdditiveBSpec)
    (μ : AdditiveFastIndex S) :
    additiveLeftCharge S μ ≤ (∑ i, S.left.weight i) * additiveFastDegree μ := by
  unfold additiveLeftCharge additiveFastDegree
  calc
    ∑ i, S.left.weight i * μ (Fin.castAdd S.right.count i) ≤
        ∑ i, S.left.weight i * (∑ j, μ j) := by
          refine Finset.sum_le_sum ?_
          intro i _
          have hi : μ (Fin.castAdd S.right.count i) ≤ ∑ j, μ j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          exact Nat.mul_le_mul_left _ hi
    _ = (∑ i, S.left.weight i) * ∑ j, μ j := by rw [Finset.sum_mul]

private lemma additiveRightCharge_le_weightSum_mul_degree (S : AdditiveBSpec)
    (μ : AdditiveFastIndex S) :
    additiveRightCharge S μ ≤ (∑ i, S.right.weight i) * additiveFastDegree μ := by
  unfold additiveRightCharge additiveFastDegree
  calc
    ∑ i, S.right.weight i * μ (Fin.natAdd S.left.count i) ≤
        ∑ i, S.right.weight i * (∑ j, μ j) := by
          refine Finset.sum_le_sum ?_
          intro i _
          have hi : μ (Fin.natAdd S.left.count i) ≤ ∑ j, μ j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          exact Nat.mul_le_mul_left _ hi
    _ = (∑ i, S.right.weight i) * ∑ j, μ j := by rw [Finset.sum_mul]

private def residualFastLinearWeightSum (S : AdditiveBSpec) : ℝ :=
  (∑ i : Fin S.left.count, (S.left.weight i : ℝ)) +
    (∑ i : Fin S.right.count, (S.right.weight i : ℝ)) +
    (∑ i, |(S.leftPower i : ℝ)|) +
    (∑ i, |(S.rightPower i : ℝ)|)

private lemma residualFastLinearWeightSum_nonneg (S : AdditiveBSpec) :
    0 ≤ residualFastLinearWeightSum S := by
  dsimp [residualFastLinearWeightSum]
  positivity

private lemma abs_additiveFastPower_le_powerWeightSum_mul_degree
    (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    |(additiveFastPower S μ : ℝ)| ≤
      ((∑ i, |(S.leftPower i : ℝ)|) + ∑ j, |(S.rightPower j : ℝ)|) *
        (additiveFastDegree μ : ℝ) := by
  have hleft (i : Fin S.left.count) : residualLeftPart μ i ≤ additiveFastDegree μ := by
    change μ (Fin.castAdd S.right.count i) ≤ ∑ j, μ j
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hright (i : Fin S.right.count) : residualRightPart μ i ≤ additiveFastDegree μ := by
    change μ (Fin.natAdd S.left.count i) ≤ ∑ j, μ j
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hsum : (additiveFastPower S μ : ℝ) =
      ((∑ i, S.leftPower i * (residualLeftPart μ i : ℚ)) : ℝ) +
        ((∑ j, S.rightPower j * (residualRightPart μ j : ℚ)) : ℝ) := by
    rw [additiveFastPower, Rat.cast_add]
    congr 1
    · have hmap := map_sum (Rat.castHom ℝ)
        (fun i => S.leftPower i * (μ (Fin.castAdd S.right.count i) : ℚ)) Finset.univ
      simp only [Rat.coe_castHom] at hmap
      rw [hmap]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Rat.cast_mul, residualLeftPart]
    · have hmap := map_sum (Rat.castHom ℝ)
        (fun j => S.rightPower j * (μ (Fin.natAdd S.left.count j) : ℚ)) Finset.univ
      simp only [Rat.coe_castHom] at hmap
      rw [hmap]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Rat.cast_mul, residualRightPart]
  have hL := abs_rationalWeightedSum_le S.leftPower (residualLeftPart μ)
    (additiveFastDegree μ) hleft
  have hR := abs_rationalWeightedSum_le S.rightPower (residualRightPart μ)
    (additiveFastDegree μ) hright
  calc
    |(additiveFastPower S μ : ℝ)| =
        |((∑ i, S.leftPower i * (residualLeftPart μ i : ℚ)) : ℝ) +
          ((∑ j, S.rightPower j * (residualRightPart μ j : ℚ)) : ℝ)| := by rw [hsum]
    _ ≤ |((∑ i, S.leftPower i * (residualLeftPart μ i : ℚ)) : ℝ)| +
          |((∑ j, S.rightPower j * (residualRightPart μ j : ℚ)) : ℝ)| := abs_add_le _ _
    _ ≤ (∑ i, |(S.leftPower i : ℝ)|) * (additiveFastDegree μ : ℝ) +
          (∑ j, |(S.rightPower j : ℝ)|) * (additiveFastDegree μ : ℝ) := add_le_add hL hR
    _ = ((∑ i, |(S.leftPower i : ℝ)|) + ∑ j, |(S.rightPower j : ℝ)|) *
          (additiveFastDegree μ : ℝ) := by ring

private lemma additiveFastDiagonal_linear_bounds (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    |(additiveImbalance S μ : ℝ)| ≤ residualFastLinearWeightSum S * additiveFastDegree μ ∧
    ‖(additiveFastPower S μ : ℂ)‖ ≤ residualFastLinearWeightSum S * additiveFastDegree μ := by
  have hleft := additiveLeftCharge_le_weightSum_mul_degree S μ
  have hright := additiveRightCharge_le_weightSum_mul_degree S μ
  have hleftR : (additiveLeftCharge S μ : ℝ) ≤
      (∑ i : Fin S.left.count, (S.left.weight i : ℝ)) * (additiveFastDegree μ : ℝ) := by
    exact_mod_cast hleft
  have hrightR : (additiveRightCharge S μ : ℝ) ≤
      (∑ i : Fin S.right.count, (S.right.weight i : ℝ)) * (additiveFastDegree μ : ℝ) := by
    exact_mod_cast hright
  have hcast : (additiveImbalance S μ : ℝ) =
      (additiveRightCharge S μ : ℝ) - (additiveLeftCharge S μ : ℝ) := by
    unfold additiveImbalance
    push_cast
    rfl
  have hcharge : |(additiveImbalance S μ : ℝ)| ≤
      ((additiveLeftCharge S μ : ℝ) + (additiveRightCharge S μ : ℝ)) := by
    rw [hcast, abs_le]
    have hL0 : 0 ≤ (additiveLeftCharge S μ : ℝ) := Nat.cast_nonneg _
    have hR0 : 0 ≤ (additiveRightCharge S μ : ℝ) := Nat.cast_nonneg _
    constructor <;> nlinarith [hL0, hR0]
  have hweight :
      (∑ i : Fin S.left.count, (S.left.weight i : ℝ)) +
        (∑ i : Fin S.right.count, (S.right.weight i : ℝ)) ≤ residualFastLinearWeightSum S := by
    dsimp [residualFastLinearWeightSum]
    have hp1 : 0 ≤ ∑ i, |(S.leftPower i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hp2 : 0 ≤ ∑ i, |(S.rightPower i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hdegree_nonneg : 0 ≤ (additiveFastDegree μ : ℝ) := Nat.cast_nonneg _
  have himbal : |(additiveImbalance S μ : ℝ)| ≤
      residualFastLinearWeightSum S * additiveFastDegree μ := by
    calc
      |(additiveImbalance S μ : ℝ)| ≤
          (additiveLeftCharge S μ : ℝ) + (additiveRightCharge S μ : ℝ) := hcharge
      _ ≤ ((∑ i : Fin S.left.count, (S.left.weight i : ℝ)) +
            ∑ i : Fin S.right.count, (S.right.weight i : ℝ)) *
            (additiveFastDegree μ : ℝ) := by
          rw [add_mul]
          exact add_le_add hleftR hrightR
      _ ≤ residualFastLinearWeightSum S * additiveFastDegree μ :=
          mul_le_mul_of_nonneg_right hweight hdegree_nonneg
  have hpower0 := abs_additiveFastPower_le_powerWeightSum_mul_degree S μ
  have hpowerweight :
      (∑ i, |(S.leftPower i : ℝ)|) + ∑ j, |(S.rightPower j : ℝ)| ≤
        residualFastLinearWeightSum S := by
    dsimp [residualFastLinearWeightSum]
    have hw1 : 0 ≤ ∑ i : Fin S.left.count, (S.left.weight i : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hw2 : 0 ≤ ∑ i : Fin S.right.count, (S.right.weight i : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hpower : |(additiveFastPower S μ : ℝ)| ≤
      residualFastLinearWeightSum S * additiveFastDegree μ := by
    exact hpower0.trans (mul_le_mul_of_nonneg_right hpowerweight hdegree_nonneg)
  have hnorm : ‖(additiveFastPower S μ : ℂ)‖ = |(additiveFastPower S μ : ℝ)| := by
    exact Complex.norm_ratCast _
  exact ⟨himbal, hnorm ▸ hpower⟩

private lemma norm_residualFormalCompositionCoefficient_uniform {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    (hFρ : 8 * F.profileRadius ≤ min S.profileRadius (1 / 2))
    (hFo : 8 * F.ordinaryRadius ≤ min S.parameterRadius S.stateRadius)
    (r : AdditiveBTailRequest S) {μ : AdditiveFastIndex S}
    (hμ : μ ∈ residualRequestBlock r) {x : AdditiveBSlowArguments S}
    (hx : x ∈ additiveBFormalBox S (2 * F.profileRadius) (2 * F.ordinaryRadius))
    (J : ℕ) (hJ : 1 ≤ J) (h : ℂ)
    (hh : ‖h‖ ≤ 1 / (4 * requestTailBound F r * (J : ℝ)))
    (f : ℝ) (hf : 0 < f)
    (hprofile : 2 * residualCauchyConstant S * f ≤ S.profileRadius)
    (hLf : formalFastMajorantBase F * f ≤ 1 / 2)
    (hxn : 4 * ((S.left.count + S.right.count : ℕ) : ℝ) *
      (formalFastMajorantBase F * f) ≤ 1)
    (Z : ℝ)
    (hZupper : (2 * requestTailBound F r) *
      (4 * ((S.left.count + S.right.count + 1 : ℕ) : ℝ) *
        (formalFastMajorantBase F * f)) ≤ Z)
    (hZ : 2 * residualCauchyConstant S * Z ≤ S.stateRadius) :
    ‖ringCompositionCoefficient (fun α => residualFormalTaylor S x α)
      (fun ν => (residualTruncation (fun j => residualFormalCoeffs S true ν j x) J).eval h) μ‖ ≤
      2 * S.field.bound * (2 : ℝ) ^ (S.left.count + S.right.count) *
        (f⁻¹) ^ additiveFastDegree μ := by
  classical
  let D := requestTailBound F r
  let L := formalFastMajorantBase F
  let B := 2 * D
  let n := S.left.count + S.right.count
  let y : Fin n → ℝ := fun _ => f
  let β : AdditiveFastIndex S → ℝ := fun ν =>
    if ν = 0 then 0 else B * L ^ additiveFastDegree ν
  let t : AdditiveFastIndex S → ℂ := fun ν =>
    (residualTruncation (fun j => residualFormalCoeffs S true ν j x) J).eval h
  let t' : AdditiveFastIndex S → ℂ := fun ν => if ν < μ then t ν else 0
  have hD1 : 1 ≤ D := one_le_requestTailBound F r
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hL0 : 0 ≤ L := nonneg_formalFastMajorantBase F
  have hβ0 : β 0 = 0 := by simp [β]
  have hβnonneg : ∀ ν, 0 ≤ β ν := by
    intro ν
    by_cases hν : ν = 0
    · simp [β, hν]
    · simp [β, hν]
      exact mul_nonneg hB0 (pow_nonneg hL0 _)
  have hβle : ∀ ν, ν ≠ 0 → β ν ≤ B * L ^ additiveFastDegree ν := by
    intro ν hν
    simp [β, hν]
  have hzero : t 0 = 0 := by
    simp [t, residualTruncation, residualFormalTransform_zero_index F hF]
  have hzero' : t' 0 = 0 := by
    dsimp [t']
    split_ifs with hzeroMu
    · exact hzero
    · rfl
  have hlow : ∀ ν, ν < μ → t ν = t' ν := by
    intro ν hν
    simp [t', hν]
  have hfieldBox := formalBox_two_subset_residualFormalFieldBox F hFρ hFo hx
  have hfieldPure : ∀ α : Fin (n + 1) → ℕ,
      (∀ i : Fin n, α (Fin.castAdd 1 i) = 0) → residualFormalTaylor S x α = 0 := by
    intro α hα
    exact residualFormalTaylor_pure S x hfieldBox α hα
  have hcongr := ringCompositionCoefficient_congr_lt
    (fun α => residualFormalTaylor S x α) t t' μ hfieldPure hzero hzero' hlow
  have ht' : ∀ ν, ‖t' ν‖ ≤ β ν := by
    intro ν
    by_cases hν : ν < μ
    · have hνblock : ν ∈ residualRequestBlock r :=
        residualRequestBlock_downward hμ (le_of_lt hν)
      by_cases hν0 : ν = 0
      · subst ν
        simp [t', hν, hzero, β]
      · have htrunc := norm_residualFormalTruncation_eval_le F hF r hνblock hx true J hJ h hh
        simpa [t', t, β, B, D, L, hν, hν0] using htrunc
    · simpa [t', hν] using hβnonneg ν
  have hfield : ∀ α, ‖residualFormalTaylor S x α‖ ≤ residualFieldMajorant S α :=
    fun α => norm_residualFormalTaylor_le_of_box S hFρ hFo hx α
  have hcoeff := norm_residualFormalCompositionCoefficient_le_eval x t' β μ f hf hfield ht'
  let P := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i : Fin (n + 1) =>
      if hi : i.val < n then MvPolynomial.X ⟨i.val, hi⟩ else realFastPolynomial (additiveFastDegree μ) β)
    (realFastPolynomial (additiveFastDegree μ) (residualFieldMajorant S))
  have hEvalβ := eval_const_realFastPolynomial_le (additiveFastDegree μ) β hβnonneg hβ0 f
    hf.le B hB0 L hL0 hβle hLf hxn
  have hdim : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hdimTerm : 4 * (n : ℝ) * (L * f) ≤
      4 * ((n + 1 : ℕ) : ℝ) * (L * f) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdim (by norm_num))
      (mul_nonneg hL0 hf.le)
  have hZeval : MvPolynomial.eval y (realFastPolynomial (additiveFastDegree μ) β) ≤ Z := by
    calc
      MvPolynomial.eval y (realFastPolynomial (additiveFastDegree μ) β) ≤
          B * (4 * (n : ℝ) * (L * f)) := hEvalβ
      _ ≤ B * (4 * ((n + 1 : ℕ) : ℝ) * (L * f)) :=
        mul_le_mul_of_nonneg_left hdimTerm hB0
      _ ≤ Z := by
        simpa [B, D, L, n] using hZupper
  have hhyc : ∀ j, 2 * residualCauchyConstant S * y j ≤ S.profileRadius := by
    intro j
    simpa [y] using hprofile
  have hEvalComp := eval_residualComposition_le S (additiveFastDegree μ) β hβnonneg y
    (fun _ => le_of_lt hf) hhyc Z hZeval hZ
  have hc : 0 < residualCauchyConstant S := residualCauchyConstant_pos S
  have hratio0 : 0 ≤ residualCauchyConstant S * f / S.profileRadius :=
    div_nonneg (mul_nonneg hc.le hf.le) S.profileRadius_positive.le
  have hratio : residualCauchyConstant S * f / S.profileRadius ≤ 1 / 2 := by
    rw [div_le_iff₀ S.profileRadius_positive]
    nlinarith [hprofile]
  let q := residualCauchyConstant S * f / S.profileRadius
  have hbase : 0 < 1 - q := by dsimp [q]; linarith
  have hbase0 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr hbase.le
  have hbasele : (1 - q)⁻¹ ≤ 2 := by
    have hmul : 1 ≤ 2 * (1 - q) := by dsimp [q]; nlinarith [hratio]
    have hdiv : 1 / (1 - q) ≤ 2 := (div_le_iff₀ hbase).2 hmul
    simpa only [one_div] using hdiv
  have hprod : (∏ j : Fin n, (1 - residualCauchyConstant S * y j /
      S.profileRadius)⁻¹) - 1 = (1 - q)⁻¹ ^ n - 1 := by
    simp [y, q]
  have hprodle : (∏ j : Fin n, (1 - residualCauchyConstant S * y j /
      S.profileRadius)⁻¹) - 1 ≤ (2 : ℝ) ^ n := by
    rw [hprod]
    have hpow : (1 - q)⁻¹ ^ n ≤ (2 : ℝ) ^ n :=
      pow_le_pow_left₀ hbase0 hbasele _
    have hsub : (1 - q)⁻¹ ^ n - 1 ≤ (1 - q)⁻¹ ^ n := by linarith
    exact hsub.trans hpow
  have hEvalP : MvPolynomial.eval y P ≤
      2 * S.field.bound * (2 : ℝ) ^ n := by
    calc
      MvPolynomial.eval y P ≤ 2 * S.field.bound *
          ((∏ j : Fin n, (1 - residualCauchyConstant S * y j /
            S.profileRadius)⁻¹) - 1) := by
              simpa [P] using hEvalComp
      _ ≤ 2 * S.field.bound * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hprodle (mul_nonneg (by norm_num) S.field.bound_positive.le)
  have hconv :
      ‖ringCompositionCoefficient (fun α => residualFormalTaylor S x α) t μ‖ ≤
        MvPolynomial.eval y P / f ^ additiveFastDegree μ := by
    rw [hcongr]
    exact hcoeff
  have hfdeg : 0 < f ^ additiveFastDegree μ := pow_pos hf (additiveFastDegree μ)
  have hdiv := div_le_div_of_nonneg_right hEvalP hfdeg.le
  calc
    ‖ringCompositionCoefficient (fun α => residualFormalTaylor S x α) t μ‖ ≤
        MvPolynomial.eval y P / f ^ additiveFastDegree μ := hconv
    _ ≤ 2 * S.field.bound * (2 : ℝ) ^ n / f ^ additiveFastDegree μ := hdiv
    _ = 2 * S.field.bound * (2 : ℝ) ^ n * (f⁻¹) ^ additiveFastDegree μ := by
        rw [div_eq_mul_inv, inv_pow]
    _ = 2 * S.field.bound * (2 : ℝ) ^ (S.left.count + S.right.count) *
        (f⁻¹) ^ additiveFastDegree μ := by simp [n]

private lemma eval_nonneg_of_coeff_nonneg {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (hP : ∀ a, 0 ≤ P.coeff a) (y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i) :
    0 ≤ MvPolynomial.eval y P := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_nonneg ?_
  intro a ha
  exact mul_nonneg (hP a) (Finset.prod_nonneg fun i _ => pow_nonneg (hy i) _)

private lemma norm_residualFormalDriftConvolution_uniform {S : AdditiveBSpec}
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    (r : AdditiveBTailRequest S) {μ : AdditiveFastIndex S}
    (hμ : μ ∈ residualRequestBlock r) {x : AdditiveBSlowArguments S}
    (hx : x ∈ additiveBFormalBox S (2 * F.profileRadius) (2 * F.ordinaryRadius))
    (J : ℕ) (hJ : 1 ≤ J) (h : ℂ)
    (hh : ‖h‖ ≤ 1 / (4 * requestTailBound F r * (J : ℝ)))
    (f : ℝ) (hf : 0 < f)
    (hLf : formalFastMajorantBase F * f ≤ 1 / 2)
    (hxn : 4 * ((S.left.count + S.right.count : ℕ) : ℝ) *
      (formalFastMajorantBase F * f) ≤ 1)
    (Z : ℝ)
    (hZupper : (2 * requestTailBound F r) *
      (4 * ((S.left.count + S.right.count + 1 : ℕ) : ℝ) *
        (formalFastMajorantBase F * f)) ≤ Z) :
    ‖ringConvolutionCoefficient
      (fun ν => (residualTruncation
        (fun j => formalStateDeriv S (residualFormalCoeffs S true ν j) x) J).eval h)
      (fun ν => (residualTruncation
        (fun j => residualFormalCoeffs S false ν j x) J).eval h) μ‖ ≤
      Z ^ 2 * (f⁻¹) ^ additiveFastDegree μ := by
  classical
  let D := requestTailBound F r
  let L := formalFastMajorantBase F
  let B := 2 * D
  let n := S.left.count + S.right.count
  let y : Fin n → ℝ := fun _ => f
  let β : AdditiveFastIndex S → ℝ := fun ν =>
    if ν = 0 then 0 else B * L ^ additiveFastDegree ν
  let a : AdditiveFastIndex S → ℂ := fun ν =>
    (residualTruncation
      (fun j => formalStateDeriv S (residualFormalCoeffs S true ν j) x) J).eval h
  let b : AdditiveFastIndex S → ℂ := fun ν =>
    (residualTruncation (fun j => residualFormalCoeffs S false ν j x) J).eval h
  let a' : AdditiveFastIndex S → ℂ := fun ν => if ν < μ then a ν else 0
  let b' : AdditiveFastIndex S → ℂ := fun ν => if ν < μ then b ν else 0
  have hD1 : 1 ≤ D := one_le_requestTailBound F r
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hL0 : 0 ≤ L := nonneg_formalFastMajorantBase F
  have hβ0 : β 0 = 0 := by simp [β]
  have hβnonneg : ∀ ν, 0 ≤ β ν := by
    intro ν
    by_cases hν : ν = 0
    · simp [β, hν]
    · simp [β, hν]
      exact mul_nonneg hB0 (pow_nonneg hL0 _)
  have hβle : ∀ ν, ν ≠ 0 → β ν ≤ B * L ^ additiveFastDegree ν := by
    intro ν hν
    simp [β, hν]
  have hA0 : a 0 = 0 := by
    simp [a, residualTruncation, residualFormalStateDeriv_zero_index F hF]
  have hB0' : b 0 = 0 := by
    simp [b, residualTruncation, residualFormalDrift_zero_index F hF]
  have hA'0 : a' 0 = 0 := by
    dsimp [a']
    split_ifs with hzeroMu
    · exact hA0
    · rfl
  have hB'0 : b' 0 = 0 := by
    dsimp [b']
    split_ifs with hzeroMu
    · exact hB0'
    · rfl
  have hlowA : ∀ ν, ν < μ → a ν = a' ν := by
    intro ν hν
    simp [a', hν]
  have hlowB : ∀ ν, ν < μ → b ν = b' ν := by
    intro ν hν
    simp [b', hν]
  have hcongr := ringConvolutionCoefficient_congr_lt a a' b b' μ
    hA0 hA'0 hB0' hB'0 hlowA hlowB
  have hAmajor : ∀ ν, ‖a' ν‖ ≤ β ν := by
    intro ν
    by_cases hν : ν < μ
    · have hνblock : ν ∈ residualRequestBlock r :=
        residualRequestBlock_downward hμ (le_of_lt hν)
      by_cases hν0 : ν = 0
      · subst ν
        simp [a', hν, hA0, β]
      · have htrunc := norm_residualFormalStateDerivTruncation_eval_le F hF r hνblock hx J hJ h hh
        simpa [a', a, β, B, D, L, hν, hν0] using htrunc
    · simpa [a', hν] using hβnonneg ν
  have hBmajor : ∀ ν, ‖b' ν‖ ≤ β ν := by
    intro ν
    by_cases hν : ν < μ
    · have hνblock : ν ∈ residualRequestBlock r :=
        residualRequestBlock_downward hμ (le_of_lt hν)
      by_cases hν0 : ν = 0
      · subst ν
        simp [b', hν, hB0', β]
      · have htrunc := norm_residualFormalTruncation_eval_le F hF r hνblock hx false J hJ h hh
        simpa [b', b, β, B, D, L, hν, hν0] using htrunc
    · simpa [b', hν] using hβnonneg ν
  have hconv := norm_ringConvolutionCoefficient_le_eval a' b' β β μ f hf hAmajor hBmajor
  let U := realFastPolynomial (additiveFastDegree μ) β
  have hUcoeff : ∀ c, 0 ≤ U.coeff c := by
    intro c
    change 0 ≤ (ringFastPolynomial (additiveFastDegree μ) β).coeff c
    rw [ringFastPolynomial_coeff]
    split_ifs
    · exact hβnonneg _
    · simp
  have hUeval0 : 0 ≤ MvPolynomial.eval y U :=
    eval_nonneg_of_coeff_nonneg U hUcoeff y (fun _ => hf.le)
  have hUeval : MvPolynomial.eval y U ≤ Z := by
    have hEvalβ := eval_const_realFastPolynomial_le (additiveFastDegree μ) β hβnonneg hβ0 f
      hf.le B hB0 L hL0 hβle hLf hxn
    have hdim : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hdimTerm : 4 * (n : ℝ) * (L * f) ≤
        4 * ((n + 1 : ℕ) : ℝ) * (L * f) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdim (by norm_num))
        (mul_nonneg hL0 hf.le)
    calc
      MvPolynomial.eval y U ≤ B * (4 * (n : ℝ) * (L * f)) := hEvalβ
      _ ≤ B * (4 * ((n + 1 : ℕ) : ℝ) * (L * f)) :=
        mul_le_mul_of_nonneg_left hdimTerm hB0
      _ ≤ Z := by simpa [B, D, L, n] using hZupper
  have hZ0 : 0 ≤ Z := by
    have hbase0 : 0 ≤ B *
        (4 * ((n + 1 : ℕ) : ℝ) * (L * f)) :=
      mul_nonneg hB0 (mul_nonneg (by positivity) (mul_nonneg hL0 hf.le))
    exact hbase0.trans hZupper
  have hUprod : MvPolynomial.eval y (U * U) ≤ Z ^ 2 := by
    rw [map_mul]
    simpa [pow_two] using mul_le_mul hUeval hUeval hUeval0 hZ0
  have hconv' : ‖ringConvolutionCoefficient a b μ‖ ≤
      MvPolynomial.eval y (U * U) / f ^ additiveFastDegree μ := by
    rw [hcongr]
    exact hconv
  have hfdeg : 0 < f ^ additiveFastDegree μ := pow_pos hf _
  have hdiv := div_le_div_of_nonneg_right hUprod hfdeg.le
  calc
    ‖ringConvolutionCoefficient a b μ‖ ≤
        MvPolynomial.eval y (U * U) / f ^ additiveFastDegree μ := hconv'
    _ ≤ Z ^ 2 / f ^ additiveFastDegree μ := hdiv
    _ = Z ^ 2 * (f⁻¹) ^ additiveFastDegree μ := by rw [div_eq_mul_inv, inv_pow]


/-- On the doubled formal box, for every order `J ≥ 1` and `‖h‖ ≤ 1 / (K₂ J)`, the transport defect
of the truncated formal transformation at every imbalanced index of a request's block, and the
defect of the truncated balanced drift, are at most `C Λ ^ |μ|`, uniformly in `J`.
Source: `06-additive.tex:474–512,562–632`. -/
theorem norm_residualFormalDefect_le {S : AdditiveBSpec} (F : ResidualFormalSeries S)
    (hF : F.coefficient = residualFormalCoeffs S)
    (hFρ : 8 * F.profileRadius ≤ min S.profileRadius (1 / 2))
    (hFo : 8 * F.ordinaryRadius ≤ min S.parameterRadius S.stateRadius) (r : AdditiveBTailRequest S) :
    ∃ C Λ K₂ : ℝ, 0 < C ∧ 0 < Λ ∧ 1 ≤ K₂ ∧
      ∀ (J : ℕ), 1 ≤ J → ∀ μ ∈ residualRequestBlock r,
      ∀ x ∈ additiveBFormalBox S (2 * F.profileRadius) (2 * F.ordinaryRadius),
      ∀ h : ℂ, ‖h‖ ≤ 1 / (K₂ * J) →
        (additiveImbalance S μ ≠ 0 →
          ‖(residualFormalDefect S (residualFormalCoeffs S) J μ x).eval h‖ ≤
            C * Λ ^ additiveFastDegree μ) ∧
        (additiveImbalance S μ = 0 →
          ‖(residualFormalDriftDefect S (residualFormalCoeffs S) J μ x).eval h‖ ≤
            C * Λ ^ additiveFastDegree μ) := by
  classical
  let D := requestTailBound F r
  let L := formalFastMajorantBase F
  let n := S.left.count + S.right.count
  let nR : ℝ := ((n + 1 : ℕ) : ℝ)
  let c := residualCauchyConstant S
  let B := 2 * D
  let f : ℝ := min (1 / (4 * nR * L))
    (min (S.profileRadius / (4 * c)) (S.stateRadius / (8 * c * B * nR * L)))
  let Z := B * (4 * nR * (L * f))
  let E := 1 / formalEulerRadius S
  let W := residualFastLinearWeightSum S
  let Clinear := 2 * D * W * (2 + S.profileRadius)
  let Ccomp := 2 * S.field.bound * (2 : ℝ) ^ n
  let Cconv := Z ^ 2
  let C := 1 + (E + 1) + Clinear + Ccomp + Cconv + 2 * D
  let Λ := f⁻¹
  let K₂ := 4 * D
  have hD1 : 1 ≤ D := one_le_requestTailBound F r
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hD0 : 0 ≤ D := hD.le
  have hL1 : 1 ≤ L := one_le_formalFastMajorantBase F
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hL0 : 0 ≤ L := hL.le
  have hc : 0 < c := residualCauchyConstant_pos S
  have hB : 0 < B := by dsimp [B]; positivity
  have hB0 : 0 ≤ B := hB.le
  have hnR1 : 1 ≤ nR := by
    dsimp [nR]
    have hnplus : 1 ≤ n + 1 := by omega
    exact_mod_cast hnplus
  have hnR : 0 < nR := lt_of_lt_of_le zero_lt_one hnR1
  have hn : (n : ℝ) ≤ nR := by
    dsimp [nR]
    exact_mod_cast Nat.le_succ n
  have hW0 : 0 ≤ W := residualFastLinearWeightSum_nonneg S
  have hE : 0 < E := div_pos one_pos (formalEulerRadius_pos S)
  have hE0 : 0 ≤ E := hE.le
  have hfirstPos : 0 < 1 / (4 * nR * L) :=
    div_pos (by norm_num) (mul_pos (mul_pos (by norm_num) hnR) hL)
  have hsecondPos : 0 < S.profileRadius / (4 * c) :=
    div_pos S.profileRadius_positive (mul_pos (by norm_num) hc)
  have hthirdPos : 0 < S.stateRadius / (8 * c * B * nR * L) := by
    apply div_pos S.stateRadius_positive
    positivity
  have hf : 0 < f := by
    dsimp [f]
    exact lt_min hfirstPos (lt_min hsecondPos hthirdPos)
  have hf1 : f ≤ 1 / (4 * nR * L) := min_le_left _ _
  have hf2 : f ≤ S.profileRadius / (4 * c) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hf3 : f ≤ S.stateRadius / (8 * c * B * nR * L) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hprofile : 2 * c * f ≤ S.profileRadius := by
    calc
      2 * c * f ≤ 2 * c * (S.profileRadius / (4 * c)) :=
        mul_le_mul_of_nonneg_left hf2 (by positivity)
      _ = S.profileRadius / 2 := by
        field_simp
        ring
      _ ≤ S.profileRadius := by linarith [S.profileRadius_positive]
  have hLf : L * f ≤ 1 / 2 := by
    calc
      L * f ≤ L * (1 / (4 * nR * L)) := mul_le_mul_of_nonneg_left hf1 hL0
      _ = 1 / (4 * nR) := by field_simp
      _ ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hnR1]
  have hxn : 4 * (n : ℝ) * (L * f) ≤ 1 := by
    calc
      4 * (n : ℝ) * (L * f) = (4 * (n : ℝ) * L) * f := by ring
      _ ≤ (4 * (n : ℝ) * L) * (1 / (4 * nR * L)) :=
        mul_le_mul_of_nonneg_left hf1 (by positivity)
      _ = (n : ℝ) / nR := by field_simp
      _ ≤ 1 := (div_le_one hnR).2 hn
  have hZupper : (2 * D) * (4 * nR * (L * f)) ≤ Z := by
    simpa [Z, B]
  have hZ : 2 * c * Z ≤ S.stateRadius := by
    calc
      2 * c * Z = (8 * c * B * nR * L) * f := by
        dsimp [Z]
        ring
      _ ≤ (8 * c * B * nR * L) * (S.stateRadius / (8 * c * B * nR * L)) :=
        mul_le_mul_of_nonneg_left hf3 (by positivity)
      _ = S.stateRadius := by field_simp
  have h2Lf : 2 * L * f ≤ 1 := by
    calc
      2 * L * f ≤ 2 * L * (1 / (4 * nR * L)) :=
        mul_le_mul_of_nonneg_left hf1 (by positivity)
      _ = 1 / (2 * nR) := by
        field_simp
        ring
      _ ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith [hnR1])
  have h2LΛ : 2 * L ≤ Λ := by
    change 2 * L ≤ f⁻¹
    have htmp : 2 * L ≤ 1 / f := (le_div_iff₀ hf).2 h2Lf
    simpa [one_div] using htmp
  have hLΛ : L ≤ Λ := le_trans (by nlinarith [hL1]) h2LΛ
  have hΛ : 0 < Λ := by dsimp [Λ]; exact inv_pos.mpr hf
  have hΛ0 : 0 ≤ Λ := hΛ.le
  have hCpos : 0 < C := by
    have hlin0 : 0 ≤ Clinear := by
      dsimp [Clinear]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD0) hW0)
        (by linarith [S.profileRadius_positive])
    have hcomp0 : 0 ≤ Ccomp := by
      dsimp [Ccomp]
      exact mul_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le) (by positivity)
    have hconv0 : 0 ≤ Cconv := by dsimp [Cconv]; exact sq_nonneg _
    have h2D0 : 0 ≤ 2 * D := by positivity
    have hbase0 : 0 ≤ (E + 1) + Clinear + Ccomp + Cconv + 2 * D := by
      positivity
    dsimp [C]
    linarith
  have hCsum : (E + 1) + Clinear + Ccomp + Cconv ≤ C := by
    dsimp [C]
    have h2D0 : 0 ≤ 2 * D := by positivity
    linarith
  have hK₂ : 1 ≤ K₂ := by dsimp [K₂]; nlinarith [hD1]
  refine ⟨C, Λ, K₂, hCpos, hΛ, hK₂, ?_⟩
  intro J hJ μ hμ x hx h hh
  have hJreal : 1 ≤ (J : ℝ) := by exact_mod_cast hJ
  have hden : 1 ≤ 4 * D * (J : ℝ) := by nlinarith [hD1, hJreal]
  have hhSmall : ‖h‖ ≤ 1 / (4 * D * (J : ℝ)) := by
    simpa [K₂, mul_assoc] using hh
  have hhOne : ‖h‖ ≤ 1 := by
    exact hhSmall.trans ((div_le_one (by positivity)).2 hden)
  have hTruncTrue := norm_residualFormalTruncation_eval_le F hF r hμ hx true J hJ h hhSmall
  have hTruncFalse := norm_residualFormalTruncation_eval_le F hF r hμ hx false J hJ h hhSmall
  have hEulerTrunc := norm_formalEulerMinusIndexTruncation_mul_eval_le
    F hF r hμ hx J hJ h hhSmall
  have hComp := norm_residualFormalCompositionCoefficient_uniform
    F hF hFρ hFo r hμ hx J hJ h hhSmall f hf hprofile hLf hxn Z hZupper hZ
  have hConv := norm_residualFormalDriftConvolution_uniform
    F hF r hμ hx J hJ h hhSmall f hf hLf hxn Z hZupper
  have hCompBound :
      ‖ringCompositionCoefficient (fun α => residualFormalTaylor S x α)
        (fun ν => (residualTruncation
          (fun j => residualFormalCoeffs S true ν j x) J).eval h) μ‖ ≤
        Ccomp * Λ ^ additiveFastDegree μ := by
    simpa [Ccomp, Λ, n] using hComp
  have hConvBound :
      ‖ringConvolutionCoefficient
        (fun ν => (residualTruncation
          (fun j => formalStateDeriv S (residualFormalCoeffs S true ν j) x) J).eval h)
        (fun ν => (residualTruncation
          (fun j => residualFormalCoeffs S false ν j x) J).eval h) μ‖ ≤
        Cconv * Λ ^ additiveFastDegree μ := by
    simpa [Cconv, Λ] using hConv
  have hΛpow : 0 ≤ Λ ^ additiveFastDegree μ := pow_nonneg hΛ0 _
  have hLpow : 0 ≤ L ^ additiveFastDegree μ := pow_nonneg hL0 _
  have hLpow_le : L ^ additiveFastDegree μ ≤ Λ ^ additiveFastDegree μ :=
    pow_le_pow_left₀ hL0 hLΛ _
  have h2Lpow_le : (2 * L) ^ additiveFastDegree μ ≤ Λ ^ additiveFastDegree μ :=
    pow_le_pow_left₀ (by positivity) h2LΛ _
  have hprof2 : 2 * F.profileRadius < S.profileRadius := by
    have h8 := hFρ.trans (min_le_left _ _)
    linarith [F.profileRadius_positive]
  have hxProfiles : ‖formalProfiles S x‖ < 2 * F.profileRadius := by
    change ‖(fun i : Fin (S.slow.count + 1) =>
      x (Fin.castAdd (1 + S.ordinaryDimension) i))‖ < 2 * F.profileRadius
    exact hx.1
  have hprofileLast :
      ‖formalProfiles S x (Fin.last S.slow.count)‖ ≤ S.profileRadius := by
    have hcoord := norm_le_pi_norm (formalProfiles S x) (Fin.last S.slow.count)
    exact le_trans hcoord (le_of_lt (hxProfiles.trans hprof2))
  have hprofileAdd :
      ‖(1 : ℂ) + formalProfiles S x (Fin.last S.slow.count)‖ ≤ 1 + S.profileRadius := by
    calc
      ‖(1 : ℂ) + formalProfiles S x (Fin.last S.slow.count)‖ ≤
          ‖(1 : ℂ)‖ + ‖formalProfiles S x (Fin.last S.slow.count)‖ := norm_add_le _ _
      _ ≤ 1 + S.profileRadius := by simpa using add_le_add_left hprofileLast (1 : ℝ)
  have hdiagBounds := additiveFastDiagonal_linear_bounds S μ
  have hDeltaNorm : ‖(additiveImbalance S μ : ℂ)‖ ≤ W * additiveFastDegree μ := by
    rw [Complex.norm_intCast]
    exact hdiagBounds.1
  have hPowerNorm : ‖(additiveFastPower S μ : ℂ)‖ ≤ W * additiveFastDegree μ :=
    hdiagBounds.2
  have hdegree0 : 0 ≤ (additiveFastDegree μ : ℝ) := Nat.cast_nonneg _
  have hWdegree0 : 0 ≤ W * additiveFastDegree μ := mul_nonneg hW0 hdegree0
  have hdiagonal :
      ‖(additiveImbalance S μ : ℂ) *
          (1 + formalProfiles S x (Fin.last S.slow.count)) +
        (additiveFastPower S μ : ℂ) * h‖ ≤
      W * additiveFastDegree μ * (2 + S.profileRadius) := by
    calc
      ‖(additiveImbalance S μ : ℂ) *
          (1 + formalProfiles S x (Fin.last S.slow.count)) +
        (additiveFastPower S μ : ℂ) * h‖ ≤
          ‖(additiveImbalance S μ : ℂ) *
              (1 + formalProfiles S x (Fin.last S.slow.count))‖ +
            ‖(additiveFastPower S μ : ℂ) * h‖ := norm_add_le _ _
      _ = ‖(additiveImbalance S μ : ℂ)‖ *
              ‖1 + formalProfiles S x (Fin.last S.slow.count)‖ +
            ‖(additiveFastPower S μ : ℂ)‖ * ‖h‖ := by rw [norm_mul, norm_mul]
      _ ≤ (W * additiveFastDegree μ) * (1 + S.profileRadius) +
            (W * additiveFastDegree μ) * 1 := by
          exact add_le_add
            (mul_le_mul hDeltaNorm hprofileAdd (norm_nonneg _) hWdegree0)
            (mul_le_mul hPowerNorm hhOne (norm_nonneg _) hWdegree0)
      _ = W * additiveFastDegree μ * (2 + S.profileRadius) := by ring
  have hdiagonal_nonneg :
      0 ≤ W * additiveFastDegree μ * (2 + S.profileRadius) :=
    mul_nonneg hWdegree0 (by linarith [S.profileRadius_positive])
  have hdegreeExp := additiveFastDegree_le_pow_two μ
  have hClinear0 : 0 ≤ Clinear := by
    dsimp [Clinear]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD0) hW0)
      (by linarith [S.profileRadius_positive])
  have hLinear :
      ‖((additiveImbalance S μ : ℂ) *
          (1 + formalProfiles S x (Fin.last S.slow.count)) +
        (additiveFastPower S μ : ℂ) * h) *
        (residualTruncation (fun j => residualFormalCoeffs S true μ j x) J).eval h‖ ≤
      Clinear * Λ ^ additiveFastDegree μ := by
    calc
      ‖((additiveImbalance S μ : ℂ) *
          (1 + formalProfiles S x (Fin.last S.slow.count)) +
        (additiveFastPower S μ : ℂ) * h) *
        (residualTruncation (fun j => residualFormalCoeffs S true μ j x) J).eval h‖ =
          ‖(additiveImbalance S μ : ℂ) *
            (1 + formalProfiles S x (Fin.last S.slow.count)) +
              (additiveFastPower S μ : ℂ) * h‖ *
            ‖(residualTruncation (fun j => residualFormalCoeffs S true μ j x) J).eval h‖ :=
        norm_mul _ _
      _ ≤ (W * additiveFastDegree μ * (2 + S.profileRadius)) *
            (2 * D * L ^ additiveFastDegree μ) :=
        mul_le_mul hdiagonal hTruncTrue (norm_nonneg _) hdiagonal_nonneg
      _ = Clinear * ((additiveFastDegree μ : ℝ) * L ^ additiveFastDegree μ) := by
        dsimp [Clinear]
        ring
      _ ≤ Clinear * ((2 : ℝ) ^ additiveFastDegree μ * L ^ additiveFastDegree μ) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hdegreeExp (pow_nonneg hL0 _)) hClinear0
      _ = Clinear * (2 * L) ^ additiveFastDegree μ := by rw [← mul_pow]
      _ ≤ Clinear * Λ ^ additiveFastDegree μ :=
        mul_le_mul_of_nonneg_left h2Lpow_le hClinear0
  have hEulerBound :
      ‖h * (residualTruncation
        (fun j => formalEuler S (residualFormalCoeffs S true μ j) x -
          (j : ℂ) * residualFormalCoeffs S true μ j x) J).eval h‖ ≤
        (E + 1) * Λ ^ additiveFastDegree μ := by
    exact hEulerTrunc.trans (mul_le_mul_of_nonneg_left hLpow_le (by positivity))
  have hTransportBound :
      ‖(residualFormalDefect S (residualFormalCoeffs S) J μ x).eval h‖ ≤
        C * Λ ^ additiveFastDegree μ := by
    rw [eval_residualFormalDefect]
    let A := h * (residualTruncation
      (fun j => formalEuler S (residualFormalCoeffs S true μ j) x -
        (j : ℂ) * residualFormalCoeffs S true μ j x) J).eval h
    let Bv := ((additiveImbalance S μ : ℂ) *
        (1 + formalProfiles S x (Fin.last S.slow.count)) +
      (additiveFastPower S μ : ℂ) * h) *
        (residualTruncation (fun j => residualFormalCoeffs S true μ j x) J).eval h
    let Cv := ringCompositionCoefficient (fun α => residualFormalTaylor S x α)
      (fun ν => (residualTruncation (fun j => residualFormalCoeffs S true ν j x) J).eval h) μ
    let Dv := ringConvolutionCoefficient
      (fun ν => (residualTruncation
        (fun j => formalStateDeriv S (residualFormalCoeffs S true ν j) x) J).eval h)
      (fun ν => (residualTruncation (fun j => residualFormalCoeffs S false ν j x) J).eval h) μ
    have htri : ‖A + Bv - Cv + Dv‖ ≤ ‖A‖ + ‖Bv‖ + ‖Cv‖ + ‖Dv‖ := by
      have hAB : ‖A + Bv‖ ≤ ‖A‖ + ‖Bv‖ := norm_add_le _ _
      have hABC : ‖A + Bv - Cv‖ ≤ ‖A + Bv‖ + ‖Cv‖ := norm_sub_le _ _
      have hABCD : ‖A + Bv - Cv + Dv‖ ≤ ‖A + Bv - Cv‖ + ‖Dv‖ := norm_add_le _ _
      calc
        ‖A + Bv - Cv + Dv‖ ≤ ‖A + Bv - Cv‖ + ‖Dv‖ := hABCD
        _ ≤ (‖A + Bv‖ + ‖Cv‖) + ‖Dv‖ := add_le_add hABC le_rfl
        _ ≤ ((‖A‖ + ‖Bv‖) + ‖Cv‖) + ‖Dv‖ := by
          exact add_le_add (add_le_add hAB le_rfl) le_rfl
    have hsum : ‖A‖ + ‖Bv‖ + ‖Cv‖ + ‖Dv‖ ≤
        ((E + 1) + Clinear + Ccomp + Cconv) * Λ ^ additiveFastDegree μ := by
      calc
        ‖A‖ + ‖Bv‖ + ‖Cv‖ + ‖Dv‖ ≤
            (E + 1) * Λ ^ additiveFastDegree μ +
              Clinear * Λ ^ additiveFastDegree μ +
              Ccomp * Λ ^ additiveFastDegree μ +
              Cconv * Λ ^ additiveFastDegree μ := by
          dsimp [A, Bv, Cv, Dv]
          exact add_le_add (add_le_add (add_le_add hEulerBound hLinear) hCompBound) hConvBound
        _ = ((E + 1) + Clinear + Ccomp + Cconv) *
              Λ ^ additiveFastDegree μ := by ring
    calc
      ‖A + Bv - Cv + Dv‖ ≤ ‖A‖ + ‖Bv‖ + ‖Cv‖ + ‖Dv‖ := htri
      _ ≤ ((E + 1) + Clinear + Ccomp + Cconv) * Λ ^ additiveFastDegree μ := hsum
      _ ≤ C * Λ ^ additiveFastDegree μ :=
        mul_le_mul_of_nonneg_right hCsum hΛpow
  have hDriftBound :
      ‖(residualFormalDriftDefect S (residualFormalCoeffs S) J μ x).eval h‖ ≤
        C * Λ ^ additiveFastDegree μ := by
    rw [eval_residualFormalDriftDefect]
    have hsum :
        ‖(residualTruncation (fun j => residualFormalCoeffs S false μ j x) J).eval h -
          ringCompositionCoefficient (fun α => residualFormalTaylor S x α)
            (fun ν => (residualTruncation
              (fun j => residualFormalCoeffs S true ν j x) J).eval h) μ‖ ≤
          2 * D * L ^ additiveFastDegree μ + Ccomp * Λ ^ additiveFastDegree μ := by
      calc
        ‖(residualTruncation (fun j => residualFormalCoeffs S false μ j x) J).eval h -
          ringCompositionCoefficient (fun α => residualFormalTaylor S x α)
            (fun ν => (residualTruncation
              (fun j => residualFormalCoeffs S true ν j x) J).eval h) μ‖ ≤
            ‖(residualTruncation (fun j => residualFormalCoeffs S false μ j x) J).eval h‖ +
              ‖ringCompositionCoefficient (fun α => residualFormalTaylor S x α)
                (fun ν => (residualTruncation
                  (fun j => residualFormalCoeffs S true ν j x) J).eval h) μ‖ := norm_sub_le _ _
        _ ≤ 2 * D * L ^ additiveFastDegree μ + Ccomp * Λ ^ additiveFastDegree μ :=
          add_le_add hTruncFalse hCompBound
    calc
      ‖(residualTruncation (fun j => residualFormalCoeffs S false μ j x) J).eval h -
          ringCompositionCoefficient (fun α => residualFormalTaylor S x α)
            (fun ν => (residualTruncation
              (fun j => residualFormalCoeffs S true ν j x) J).eval h) μ‖ ≤
          2 * D * L ^ additiveFastDegree μ + Ccomp * Λ ^ additiveFastDegree μ := hsum
      _ ≤ (2 * D + Ccomp) * Λ ^ additiveFastDegree μ := by
          calc
            2 * D * L ^ additiveFastDegree μ + Ccomp * Λ ^ additiveFastDegree μ
              ≤ 2 * D * Λ ^ additiveFastDegree μ + Ccomp * Λ ^ additiveFastDegree μ := by
                exact add_le_add
                  (mul_le_mul_of_nonneg_left hLpow_le (by positivity)) le_rfl
            _ = (2 * D + Ccomp) * Λ ^ additiveFastDegree μ := by ring
      _ ≤ C * Λ ^ additiveFastDegree μ := by
          have hDriftC : 2 * D + Ccomp ≤ C := by
            have hExtra : 0 ≤ 1 + (E + 1) + Clinear + Cconv := by positivity
            dsimp [C]
            linarith
          exact mul_le_mul_of_nonneg_right hDriftC hΛpow
  exact ⟨fun _ => hTransportBound, fun _ => hDriftBound⟩

end Hilbert16.AdditiveB
