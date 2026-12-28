import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartStateArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastBall
import Hilbert16.MixedLayers.FastBaseUniformBound
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastFieldBound
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Pending.CompositionCongrStrict
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastExtraWeightBound
import Hilbert16.MixedLayers.Weighted.Pending.FastFactorBound
import Hilbert16.MixedLayers.Weighted.Pending.FastNaturalStageBall
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioNext
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmallBox
/-!
# The two stages agree at the band after the ratio
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}


/- Chart comparison lemmas. -/

/- Proof sketch. If `0 ≤ t`: `‖t + c‖ ^ 2 = t ^ 2 + 2 t c.re + ‖c‖ ^ 2`
(`Complex.sq_norm`, `Complex.normSq_apply`) `≥ t ^ 2 - t ‖c‖ + ‖c‖ ^ 2 ≥ (3/4) ‖c‖ ^ 2`
(by `hre`), so `‖t + c‖ ≥ ‖c‖ / 2`. If `t < 0`, then `-N < t` gives `|t| < N` and
`‖t + c‖ ≥ ‖c‖ - |t| ≥ ‖c‖ - N ≥ ‖c‖ / 2` since `‖c‖ > 64 (N + 1)` (`norm_sub_norm_le`,
`Complex.norm_real`). -/
/-- A real shift bounded below by `-N` keeps a complex number of modulus above
`64 (N + 1)` in the sector `Re c > -‖c‖ / 2` at least half its modulus away
from zero. -/
private theorem stageClose_half_norm_le_norm_real_add {c : ℂ} {t N : ℝ} (hN : 0 ≤ N) (hc : 64 * (N + 1) < ‖c‖)
    (hre : -‖c‖ / 2 < c.re) (ht : -N < t) : ‖c‖ / 2 ≤ ‖(t : ℂ) + c‖ := by
  by_cases ht0 : 0 ≤ t
  · have hnorm_sq : ‖(t : ℂ) + c‖ ^ 2 = t ^ 2 + 2 * t * c.re + ‖c‖ ^ 2 := by
      calc
        ‖(t : ℂ) + c‖ ^ 2 = Complex.normSq ((t : ℂ) + c) := Complex.sq_norm _
        _ = Complex.normSq (t : ℂ) + Complex.normSq c +
            2 * (((t : ℂ) * star c).re) := Complex.normSq_add _ _
        _ = t ^ 2 + 2 * t * c.re + ‖c‖ ^ 2 := by
          simp [Complex.normSq_eq_norm_sq, Complex.mul_re]
          ring
    have hcross : 2 * t * (-‖c‖ / 2) ≤ 2 * t * c.re :=
      mul_le_mul_of_nonneg_left hre.le (by positivity)
    have hsq : (‖c‖ / 2) ^ 2 ≤ ‖(t : ℂ) + c‖ ^ 2 := by
      nlinarith [sq_nonneg (t - ‖c‖ / 2)]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  · have htneg : t < 0 := lt_of_not_ge ht0
    have htn : -t < N := by linarith
    have hrN : N ≤ ‖c‖ / 2 := by
      calc
        N ≤ 32 * (N + 1) := by nlinarith [hN]
        _ ≤ ‖c‖ / 2 := le_of_lt (by nlinarith [hc])
    have hshift : ‖c‖ - ‖(t : ℂ) + c‖ ≤ |t| := by
      calc
        ‖c‖ - ‖(t : ℂ) + c‖ ≤ ‖c - ((t : ℂ) + c)‖ := norm_sub_norm_le _ _
        _ = ‖((-t : ℝ) : ℂ)‖ := by
          congr 1
          push_cast
          ring
        _ = |t| := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ -t),
            abs_of_neg htneg]
    have habs : |t| ≤ N := by rw [abs_of_neg htneg]; linarith
    linarith


/- Chart comparison lemmas. -/

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. In the damped model every intercept is positive (`S.damped_rates h`),
and `mixedLeftCost S false μ = ∑ j, S.left.intercept j * μ (castAdd _ j)` (unfold
`mixedChartLeftCharge`, `mixedLeftCost`; `if false` reduces). Compare termwise
(`Finset.sum_le_sum`, `mul_le_mul_of_nonneg_left`, `Nat.cast_le.mpr (hνμ _)`); the same for
the right charge with `Fin.natAdd`. -/
/-- In the damped model both layer charges are monotone in the fast index. -/
private theorem stageClose_mixedChartCharge_mono (S : MixedSpec) (h : S.damped = true)
    {ν μ : MixedFastIndex S} (hνμ : ν ≤ μ) :
    mixedChartLeftCharge S ν ≤ mixedChartLeftCharge S μ ∧
      mixedChartRightCharge S ν ≤ mixedChartRightCharge S μ := by
  obtain ⟨h_left, h_right⟩ := S.damped_rates h
  constructor
  · change (∑ j, S.left.intercept j * (ν (Fin.castAdd S.right.count j) : ℚ)) ≤
      ∑ j, S.left.intercept j * (μ (Fin.castAdd S.right.count j) : ℚ)
    apply Finset.sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left
    · exact Nat.cast_le.mpr (hνμ (Fin.castAdd S.right.count j))
    · exact le_of_lt (h_left j).2.1
  · change (∑ j, S.right.intercept j * (ν (Fin.natAdd S.left.count j) : ℚ)) ≤
      ∑ j, S.right.intercept j * (μ (Fin.natAdd S.left.count j) : ℚ)
    apply Finset.sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left
    · exact Nat.cast_le.mpr (hνμ (Fin.natAdd S.left.count j))
    · exact le_of_lt (h_right j).2.1


/- Chart comparison lemmas. -/

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `mixedChartField S η 0 v` is `profileTaylorCoefficient (p := 0) 0 _ 0`, the
empty jet (`complexProfileJet []`) divided by an empty product, i.e. the field value at
zero fast profiles: `S.field.value (Fin.append (Fin.append (Fin.append 0 0) (fun _ => v)) η)`
(`List.finRange`/`flatMap` of `replicate 0` is `[]`; check the `Fin.append` bookkeeping by
`funext`/`Fin.addCases`). In the damped model `S.stateCenter = 0` (`S.damped_center h`), so
for `‖v‖ < S.stateRadius` this value is `0` by `S.fast_vanishing` (zero profiles have norm
`0 < S.profileRadius`). Thus the function is eventually `0` near `v = 0`
(`Metric.ball_mem_nhds`), and all its iterated derivatives at `0` vanish
(`Filter.EventuallyEq.iteratedDeriv_eq`, `iteratedDeriv_const`/`iteratedDeriv_zero_fun`). -/
/-- In the damped model the field vanishes at zero fast profiles, so its
fast-constant row has no state Taylor coefficients. -/
private theorem stageClose_mixedChartField_zero_row (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) (j : ℕ) :
    iteratedDeriv j (mixedChartField S η 0) 0 = 0 := by
  have hzero (v : ℂ) (hv : ‖v‖ < S.stateRadius) :
      mixedChartField S η 0 v = 0 := by
    have hcenter := S.damped_center h
    have hstate : ‖v - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      simpa [hcenter] using hv
    have hvan := S.fast_vanishing (0 : ComplexSpace S.left.count)
      (0 : ComplexSpace S.right.count) v η
      (by simpa using S.profileRadius_positive)
      (by simpa using S.profileRadius_positive) hstate hη
      (by simp) (by simp)
    have hword :
        List.flatMap (fun _ : Fin (S.left.count + S.right.count) =>
          ([] : List (Fin (S.left.count + S.right.count))))
          (List.finRange (S.left.count + S.right.count)) = [] := by
      induction List.finRange (S.left.count + S.right.count) with
      | nil => rfl
      | cons i is ih => simp [ih]
    have hAppend0 {n : ℕ} (x : ComplexSpace n) (y : ComplexSpace 0) :
        Fin.append x y = x := by
      have hy : y = Fin.elim0 := Subsingleton.elim _ _
      rw [hy, Fin.append_elim0]
      funext i
      simp
    have hprofilesZero :
        Fin.append (0 : ComplexSpace S.left.count) (0 : ComplexSpace S.right.count) =
          (0 : ComplexSpace (S.left.count + S.right.count)) := by
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    have hprofilesFun :
        Fin.append (fun _ : Fin S.left.count => (0 : ℂ))
          (fun _ : Fin S.right.count => (0 : ℂ)) =
          (0 : ComplexSpace (S.left.count + S.right.count)) := by
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    simpa [mixedChartField, profileTaylorCoefficient, complexProfileJet, hword, hAppend0,
      hprofilesZero, hprofilesFun] using hvan
  have hiter : ∀ n : ℕ, ∀ z : ℂ, ‖z‖ < S.stateRadius →
      iteratedDeriv n (mixedChartField S η 0) z = 0 := by
    intro n
    induction n with
    | zero =>
      intro z hz
      simpa using hzero z hz
    | succ n ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      have hEq : (fun w : ℂ => iteratedDeriv n (mixedChartField S η 0) w) =ᶠ[nhds z]
          (fun _ => (0 : ℂ)) := by
        have hball : z ∈ Metric.ball (0 : ℂ) S.stateRadius := by
          simpa [Metric.mem_ball] using hz
        filter_upwards [(Metric.isOpen_ball : IsOpen (Metric.ball (0 : ℂ) S.stateRadius)).mem_nhds
          hball] with w hw
        exact ih w (by simpa [Metric.mem_ball] using hw)
      rw [Filter.EventuallyEq.deriv_eq hEq]
      simp
  exact hiter j 0 (by simpa using S.stateRadius_positive)


/- Chart comparison lemmas. -/

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem coeff_pow_congr_le {n : ℕ} (P P' : MvPolynomial (Fin n) ℂ)
    (m : Fin n →₀ ℕ) (hP : ∀ a, a ≤ m → P.coeff a = P'.coeff a) :
    ∀ k a, a ≤ m → (P ^ k).coeff a = (P' ^ k).coeff a := by
  classical
  intro k
  induction k with
  | zero =>
      intro a ha
      simp
  | succ k ih =>
      intro a ha
      rw [pow_succ, MvPolynomial.coeff_mul, pow_succ, MvPolynomial.coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have hpadd : p.1 + p.2 = a :=
        (Finset.HasAntidiagonal.mem_antidiagonal (n := a) (a := p)).mp hp
      have hp1 : p.1 ≤ a := by
        rw [← hpadd]
        exact le_add_right le_rfl
      have hp2 : p.2 ≤ a := by
        rw [← hpadd]
        exact le_add_left le_rfl
      rw [ih p.1 (hp1.trans ha), hP p.2 (hp2.trans ha)]

private theorem eval₂_last_monomial {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (ν : Fin (n + 1) →₀ ℕ) (c : ℂ) :
    MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
        (MvPolynomial.monomial ν c) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))) c *
        P ^ ν (Fin.last n) := by
  classical
  let f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
  let g : Fin (n + 1) → MvPolynomial (Fin n) ℂ :=
    fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
  have hcast (i : Fin n) : g (Fin.castSucc i) = MvPolynomial.X i := by
    simp [g]
  have hlast : g (Fin.last n) = P := by
    simp [g]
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

private theorem finiteFastPolynomial_eval₂_last_coeff_congr {n N : ℕ}
    (c c' : (Fin (n + 1) → ℕ) → ℂ) (P P' : MvPolynomial (Fin n) ℂ)
    (μ : Fin n → ℕ)
    (hc : ∀ ν, (∀ i, ν (Fin.castSucc i) ≤ μ i) → c ν = c' ν)
    (hP : ∀ a, a ≤ Finsupp.equivFunOnFinite.symm μ → P.coeff a = P'.coeff a) :
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
      (finiteFastPolynomial N c)).coeff (Finsupp.equivFunOnFinite.symm μ) =
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P')
      (finiteFastPolynomial N c')).coeff (Finsupp.equivFunOnFinite.symm μ) := by
  classical
  let I : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun v => (∑ i, (v i).val) ≤ N)
  let e (v : Fin (n + 1) → Fin (N + 1)) : Fin (n + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (v i).val)
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  change (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
      (∑ v ∈ I, MvPolynomial.monomial (e v) (c (fun i => (v i).val)))).coeff m =
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P')
      (∑ v ∈ I, MvPolynomial.monomial (e v) (c' (fun i => (v i).val)))).coeff m
  rw [map_sum, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro v hv
  let f : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (fun i => (v (Fin.castSucc i)).val)
  by_cases hf : f ≤ m
  · have hc' : c (fun i => (v i).val) = c' (fun i => (v i).val) := by
      apply hc
      intro i
      have hi := hf i
      simpa [f, m, Finsupp.equivFunOnFinite] using hi
    have hpow := coeff_pow_congr_le P P' m hP (v (Fin.last n)) (m - f)
      (tsub_le_self)
    rw [eval₂_last_monomial, eval₂_last_monomial,
      MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
    simp [f, e, hf, hc', hpow]
  · rw [eval₂_last_monomial, eval₂_last_monomial,
      MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
    simp [f, e, hf]

/- Proof sketch. Unfold `mixedStateComposition` and `mixedStateTaylorPolynomial` with
`N = additiveFastDegree μ`. The Taylor polynomial is a finite sum of monomials
`monomial (κ, j) (iteratedDeriv j (F κ) 0 / j!)` (`finiteFastPolynomial`); `eval₂Hom` sends
such a monomial to `C r * X^κ * P ^ j` with `P = finiteFastPolynomial N φ`. Its coefficient
at `μ` vanishes unless `κ ≤ μ` (the coefficient of `X^κ * Q` at `μ` is `Q.coeff (μ - κ)` or
`0`, `MvPolynomial.coeff_X_mul'`/`coeff_monomial_mul'`), so only `κ ≤ μ` rows matter, and
these Taylor coefficients agree by `hF`. The coefficient of `P ^ j` at any `ν ≤ μ` only
reads `P.coeff ρ` for `ρ ≤ ν` (induction on `j`, `coeff_mul`), which agree by
`finiteFastPolynomial_coeff` and `hφ`. -/
/-- A coefficient of a state composition only reads the Taylor rows and the
substituted coefficients at smaller indices. -/
private theorem stageClose_mixedStateComposition_congr (S : MixedSpec) {F F' : MixedFastIndex S → ℂ → ℂ}
    {φ φ' : MixedFastIndex S → ℂ} {μ : MixedFastIndex S}
    (hF : ∀ κ, κ ≤ μ → ∀ j, iteratedDeriv j (F κ) 0 = iteratedDeriv j (F' κ) 0)
    (hφ : ∀ ν, ν ≤ μ → φ ν = φ' ν) :
    mixedStateComposition S F φ μ = mixedStateComposition S F' φ' μ := by
  classical
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let P : MvPolynomial (Fin n) ℂ := finiteFastPolynomial N φ
  let P' : MvPolynomial (Fin n) ℂ := finiteFastPolynomial N φ'
  let c : (Fin (n + 1) → ℕ) → ℂ := fun ν =>
    iteratedDeriv (ν (Fin.last n)) (F (fun i => ν (Fin.castSucc i))) 0 /
      ((ν (Fin.last n)).factorial : ℂ)
  let c' : (Fin (n + 1) → ℕ) → ℂ := fun ν =>
    iteratedDeriv (ν (Fin.last n)) (F' (fun i => ν (Fin.castSucc i))) 0 /
      ((ν (Fin.last n)).factorial : ℂ)
  have hc : ∀ ν, (∀ i, ν (Fin.castSucc i) ≤ μ i) → c ν = c' ν := by
    intro ν hν
    dsimp [c, c']
    rw [hF (fun i => ν (Fin.castSucc i)) hν (ν (Fin.last n))]
  have hP : ∀ a, a ≤ Finsupp.equivFunOnFinite.symm μ → P.coeff a = P'.coeff a := by
    intro a ha
    have hsum : (∑ i : Fin n, a i) ≤ N := by
      calc
        (∑ i : Fin n, a i) ≤ ∑ i : Fin n, μ i :=
          Finset.sum_le_sum (fun i _ => by
            simpa [Finsupp.equivFunOnFinite] using ha i)
        _ = N := rfl
    change (finiteFastPolynomial N φ).coeff a = (finiteFastPolynomial N φ').coeff a
    rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff, if_pos hsum,
      Hilbert16.OneRateLayers.finiteFastPolynomial_coeff, if_pos hsum]
    apply hφ
    intro i
    simpa [Finsupp.equivFunOnFinite] using ha i
  have hcomp := finiteFastPolynomial_eval₂_last_coeff_congr
    (N := N) c c' P P' μ hc hP
  simpa [mixedStateComposition, mixedStateTaylorPolynomial, n, N, P, P', c, c', Fin.castSucc]
    using hcomp


/- Chart comparison lemmas. -/

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem eval₂Hom_monomial_last {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (d : Fin (n + 1) →₀ ℕ) (r : ℂ) :
    MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)
        (MvPolynomial.monomial d r) =
      MvPolynomial.C r *
        (MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm (fun i : Fin n => d (Fin.castAdd 1 i))) 1 *
          P ^ d (Fin.last n)) := by
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_pow, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.is_lt, ↓reduceDIte,
    dif_neg (lt_irrefl n)]
  change MvPolynomial.C r *
      ((∏ i : Fin n, MvPolynomial.X i ^ d (Fin.castAdd 1 i)) * P ^ d (Fin.last n)) = _
  rw [MvPolynomial.prod_X_pow (fun i : Fin n => d (Fin.castAdd 1 i)) Finset.univ]
  have hidx : Finsupp.indicator (Finset.univ : Finset (Fin n))
      (fun i _ => d (Fin.castAdd 1 i)) =
      Finsupp.equivFunOnFinite.symm (fun i : Fin n => d (Fin.castAdd 1 i)) := by
    ext i
    simp only [Finsupp.indicator_apply, Finset.mem_univ, dite_true,
      Finsupp.coe_equivFunOnFinite_symm]
  rw [hidx]

private theorem pow_coeff_congr_strict {n : ℕ}
    {P Q : MvPolynomial (Fin n) ℂ} {m : Fin n →₀ ℕ}
    (hcoeff : ∀ ν, ν ≤ m → ν ≠ m → P.coeff ν = Q.coeff ν) :
    ∀ j ν, ν ≤ m → ν ≠ m → (P ^ j).coeff ν = (Q ^ j).coeff ν := by
  intro j
  induction j with
  | zero =>
      intro ν hν hne
      simp
  | succ j ih =>
      intro ν hν hne
      rw [pow_succ, MvPolynomial.coeff_mul, pow_succ, MvPolynomial.coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have hpq : p.1 + p.2 = ν := by
        exact Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hpν : p.1 ≤ ν := by rw [← hpq]; exact le_add_right le_rfl
      have hqν : p.2 ≤ ν := by rw [← hpq]; exact le_add_left le_rfl
      have hp_m : p.1 ≤ m := hpν.trans hν
      have hq_m : p.2 ≤ m := hqν.trans hν
      have hpne : p.1 ≠ m := by
        intro hpm
        apply hne
        apply le_antisymm hν
        calc
          m = p.1 := hpm.symm
          _ ≤ p.1 + p.2 := le_add_right le_rfl
          _ = ν := hpq
      have hqne : p.2 ≠ m := by
        intro hqm
        apply hne
        apply le_antisymm hν
        calc
          m = p.2 := hqm.symm
          _ ≤ p.1 + p.2 := le_add_left le_rfl
          _ = ν := hpq
      rw [ih p.1 hp_m hpne, hcoeff p.2 hq_m hqne]

/- Proof sketch. As in `stageClose_mixedStateComposition_congr`, the coefficient at `μ` is a finite
sum over Taylor monomials `(κ, j)` of `T κ j * (X^κ * P ^ j).coeff μ` with
`P = finiteFastPolynomial N φ`. The row `κ = 0` vanishes by `hF`. For `κ ≠ 0`,
`(X^κ * P^j).coeff μ = (P^j).coeff (μ - κ)` when `κ ≤ μ` (else `0`), and `(P ^ j).coeff ν`
for `ν ≤ μ - κ` only reads `P.coeff ρ` with `ρ ≤ μ - κ`; such `ρ` satisfy `ρ ≤ μ` and
`ρ ≠ μ` (some coordinate of `κ` is positive). Conclude with `hφ`. -/
/-- Without a fast-constant Taylor row, a coefficient of a state composition
does not read the substituted coefficient at the same index. -/
private theorem stageClose_mixedStateComposition_congr_strict (S : MixedSpec) {F : MixedFastIndex S → ℂ → ℂ}
    {φ φ' : MixedFastIndex S → ℂ} {μ : MixedFastIndex S}
    (hF : ∀ j, iteratedDeriv j (F 0) 0 = 0) (hφ : ∀ ν, ν ≤ μ → ν ≠ μ → φ ν = φ' ν) :
    mixedStateComposition S F φ μ = mixedStateComposition S F φ' μ := by
  classical
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let P : MvPolynomial (Fin n) ℂ := finiteFastPolynomial N φ
  let P' : MvPolynomial (Fin n) ℂ := finiteFastPolynomial N φ'
  let T : MvPolynomial (Fin (n + 1)) ℂ := mixedStateTaylorPolynomial S F N
  let g : Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
  let g' : Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P'
  change (MvPolynomial.eval₂Hom MvPolynomial.C g T).coeff m =
    (MvPolynomial.eval₂Hom MvPolynomial.C g' T).coeff m
  have hcoeff : ∀ ν, ν ≤ m → ν ≠ m → P.coeff ν = P'.coeff ν := by
    intro ν hν hνne
    have hsum : (∑ i : Fin n, ν i) ≤ N := by
      calc
        (∑ i : Fin n, ν i) ≤ ∑ i : Fin n, m i :=
          Finset.sum_le_sum fun i _ => hν i
        _ = N := by simp [m, N, n, additiveFastDegree, Finsupp.equivFunOnFinite]
    have hfun : (fun i : Fin n => ν i) ≤ μ := by
      intro i
      simpa [m, Finsupp.equivFunOnFinite] using hν i
    have hfunne : (fun i : Fin n => ν i) ≠ μ := by
      intro he
      apply hνne
      ext i
      have hi := congrFun he i
      simpa [m, Finsupp.equivFunOnFinite] using hi
    change (finiteFastPolynomial N φ).coeff ν =
      (finiteFastPolynomial N φ').coeff ν
    rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
      Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
    rw [if_pos hsum, if_pos hsum]
    exact hφ (fun i => ν i) hfun hfunne
  have hTsum := T.as_sum
  conv_lhs => rw [hTsum, map_sum, MvPolynomial.coeff_sum]
  conv_rhs => rw [hTsum, map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  let k : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i : Fin n => d (Fin.castAdd 1 i))
  let j : ℕ := d (Fin.last n)
  rw [eval₂Hom_monomial_last P d (T.coeff d),
    eval₂Hom_monomial_last P' d (T.coeff d)]
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
  by_cases hkm : k ≤ m
  · rw [if_pos hkm, if_pos hkm]
    by_cases hk0 : k = 0
    · have hc0 : T.coeff d = 0 := by
        change (finiteFastPolynomial N (fun ν : Fin (n + 1) → ℕ =>
          iteratedDeriv (ν (Fin.last n))
            (F (fun i : Fin n => ν (Fin.castAdd 1 i))) 0 /
              ((ν (Fin.last n)).factorial : ℂ))).coeff d = 0
        rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
        by_cases hdegree : (∑ i : Fin (n + 1), d i) ≤ N
        · rw [if_pos hdegree]
          have hfast0 : (fun i : Fin n => d (Fin.castAdd 1 i)) = 0 := by
            have h := congrArg Finsupp.equivFunOnFinite hk0
            simpa [k, Finsupp.equivFunOnFinite] using h
          simp [hfast0, hF]
        · simp [hdegree]
      simp [hc0]
    · have hmSub : m - k ≠ m := by
        intro heq
        apply hk0
        ext i
        have hi : (m - k) i = m i := congrArg (fun a : Fin n →₀ ℕ => a i) heq
        have hki : k i ≤ m i := hkm i
        have hki0 : k i = 0 := by
          have hs : m i - k i = m i := by simpa using hi
          omega
        simpa [hki0]
      rw [pow_coeff_congr_strict hcoeff j (m - k) (tsub_le_self) hmSub]
  · rw [if_neg hkm, if_neg hkm]


/- Chart comparison lemmas. -/

/- Proof sketch. Write `F k = step^[k] init`. First show, by strong induction on `rank i`,
that `F k i = F k' i` whenever `rank i < k` and `rank i < k'`: for `k = k₀ + 1`,
`F k i = step (F k₀) i` (`Function.iterate_succ_apply'`), and `F k₀`, `F k₀'` agree on all
`j` with `rank j < rank i` by the induction hypothesis, so `hloc` applies. Then
`triangularFix rank step init i = F (rank i + 1) i = step (F (rank i)) i`, and
`F (rank i)` agrees with `triangularFix rank step init` at every `j` with `rank j < rank i`
(both are stable values: `rank j < rank j + 1` and `rank j < rank i`); conclude by `hloc`. -/
/-- The value of a triangular recursion is a fixed point of its step. -/
private theorem stageClose_triangularFix_eq {I α : Type*} (rank : I → ℕ) (step : (I → α) → I → α)
    (init : I → α)
    (hloc : ∀ (f f' : I → α) (i : I), (∀ j, rank j < rank i → f j = f' j) → step f i = step f' i)
    (i : I) : triangularFix rank step init i = step (triangularFix rank step init) i := by
  let F : ℕ → I → α := fun k => (step^[k] init)
  have hstable : ∀ r, ∀ i, rank i = r → ∀ k k', r < k → r < k' → F k i = F k' i := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hir k k' hk hk'
      cases k with
      | zero => omega
      | succ k =>
        cases k' with
        | zero => omega
        | succ k' =>
          change (step^[Nat.succ k] init) i = (step^[Nat.succ k'] init) i
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          apply hloc
          intro j hj
          exact ih (rank j) (by omega) j rfl k k' (by omega) (by omega)
  change (step^[rank i + 1] init) i = step (triangularFix rank step init) i
  rw [Function.iterate_succ_apply']
  change step (F (rank i)) i = step (triangularFix rank step init) i
  apply hloc
  intro j hj
  have h := hstable (rank j) j rfl (rank i) (rank j + 1) hj (by omega)
  simpa [F, triangularFix] using h


/- Chart comparison lemmas. -/

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Unfold `fastGraphCoeff` and apply `stageClose_triangularFix_eq` with
`rank = additiveFastDegree`. Locality of `fastGraphStep S c η` at `μ`: for `μ = 0` both
sides are `0`; otherwise use `stageClose_mixedStateComposition_congr_strict` with
`F = fastField S η` (its row `0` is the zero function: `fastField`, `if_pos rfl`, and
`iteratedDeriv` of the zero function is `0`, `iteratedDeriv_const`/`iteratedDeriv_zero`), and
note that `ν ≤ μ`, `ν ≠ μ` imply `additiveFastDegree ν < additiveFastDegree μ`
(`Finset.sum_lt_sum`). -/
/-- The output graph coefficients are a fixed point of the graph step. -/
private theorem stageClose_fastGraphCoeff_fix (S : MixedSpec) (c : ℂ) (η : ComplexSpace S.ordinaryDimension)
    (μ : MixedFastIndex S) :
    fastGraphCoeff S c η μ = fastGraphStep S c η (fastGraphCoeff S c η) μ := by
  change triangularFix additiveFastDegree (fastGraphStep S c η) 0 μ =
    fastGraphStep S c η (triangularFix additiveFastDegree (fastGraphStep S c η) 0) μ
  apply stageClose_triangularFix_eq
  intro f f' μ hloc
  by_cases hzero : μ = 0
  · simp [fastGraphStep, hzero]
  · rw [show (fastGraphStep S c η f μ) =
        mixedStateComposition S (fastField S η) f μ /
          ((mixedChartImbalance S μ : ℂ) + c) by
        simp [fastGraphStep, hzero]]
    rw [show (fastGraphStep S c η f' μ) =
        mixedStateComposition S (fastField S η) f' μ /
          ((mixedChartImbalance S μ : ℂ) + c) by
        simp [fastGraphStep, hzero]]
    congr 1
    apply stageClose_mixedStateComposition_congr_strict (S := S) (F := fastField S η)
    · intro j
      simp [fastField]
    · intro ν hνμ hνne
      apply hloc
      unfold additiveFastDegree
      apply Finset.sum_lt_sum
      · intro i _
        exact hνμ i
      · have hcoord : ∃ i, ν i < μ i := by
          by_contra hn
          apply hνne
          funext i
          apply le_antisymm (hνμ i)
          exact le_of_not_gt (by
            intro hlt
            exact hn ⟨i, hlt⟩)
        obtain ⟨i, hi⟩ := hcoord
        exact ⟨i, Finset.mem_univ i, hi⟩


/- Chart comparison lemmas. -/

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `mixedChartImbalance S μ = B - A` with `B ≥ 0` (`stageClose_mixedChartCharge_mono` with
`0 ≤ μ`, and both charges vanish at `0`: unfold, `Nat.cast_zero`, `mul_zero`), so
`(imb : ℝ) > -N` from `hA`. Apply `stageClose_half_norm_le_norm_real_add` with `t = (imb : ℝ)`,
`N` cast to `ℝ`, `hx.1`, `hx.2.1`; rewrite `((imb : ℚ) : ℂ) = ((imb : ℝ) : ℂ)`
(`Complex.ofReal_ratCast`/`Rat.cast` coercions). -/
/-- On the room of a cutoff the graph divisors are at least half the modulus
of the scalar rate. -/
private theorem stageClose_fastGraph_divisor (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N ρ) {μ : MixedFastIndex S}
    (hA : mixedChartLeftCharge S μ < N) :
    ‖x.1‖ / 2 ≤ ‖(mixedChartImbalance S μ : ℂ) + x.1‖ := by
  let zero : MixedFastIndex S := fun _ => 0
  have hzero : mixedChartRightCharge S zero = 0 := by
    simp [zero, mixedChartRightCharge, mixedRightCost]
  have hzero_le : zero ≤ μ := by
    intro i
    exact Nat.zero_le (μ i)
  have hcharges := stageClose_mixedChartCharge_mono S h hzero_le
  have hB : 0 ≤ mixedChartRightCharge S μ := by
    rw [← hzero]
    exact hcharges.2
  have himbQ : -(N : ℚ) < mixedChartImbalance S μ := by
    unfold mixedChartImbalance
    linarith
  have himb : -(N : ℝ) < (mixedChartImbalance S μ : ℝ) := by
    exact_mod_cast himbQ
  have hmain : ‖x.1‖ / 2 ≤ ‖((mixedChartImbalance S μ : ℝ) : ℂ) + x.1‖ :=
    stageClose_half_norm_le_norm_real_add (c := x.1) (t := (mixedChartImbalance S μ : ℝ))
      (N := (N : ℝ)) (by positivity) hx.1 hx.2.1 himb
  simpa only [Complex.ofReal_ratCast] using hmain


/- Chart comparison lemmas. -/

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `hA` makes `leftTrunc` the universal graph at `μ`. By
`stageClose_mixedStateComposition_congr` the right side equals
`mixedStateComposition S (fastField S x.2.2) (fun ν => fastGraph S ν x) μ`: rows `κ ≠ 0` of
`fastField` are those of `mixedChartField`; row `0` has zero Taylor coefficients on both
sides (`stageClose_mixedChartField_zero_row`, using `‖x.2.2 - center‖ < ρ ≤ S.parameterRadius`); and
for `ν ≤ μ`, `A ν ≤ A μ < N` (`stageClose_mixedChartCharge_mono`), so `leftTrunc` is the identity
there. If `μ = 0` both sides vanish (`stageClose_fastGraphCoeff_fix`, `fastGraphStep`, `if_pos`; the
composition at `0` is the `(0, 0)` Taylor coefficient of row `0`, again
`stageClose_mixedChartField_zero_row` — or apply the congruence with row `0` replaced first). Otherwise
`stageClose_fastGraphCoeff_fix` gives `fastGraph S μ x = comp / (imb + x.1)` and the divisor is nonzero
by `stageClose_fastGraph_divisor` (`‖x.1‖ > 0` from `hx.1`); `mul_div_cancel₀`. -/
/-- The restricted output graph solves `(Δ + c) φ = g(X, Y, φ)` below the cutoff. -/
private theorem stageClose_fastGraph_equation (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (hρ : ρ ≤ S.parameterRadius) (μ : MixedFastIndex S) (x : MixedChartParameter S)
    (hx : x ∈ fastBaseDomain S N ρ) (hA : mixedChartLeftCharge S μ < N) :
    ((mixedChartImbalance S μ : ℂ) + x.1) * leftTrunc S N (fastGraph S) μ x =
      mixedStateComposition S (mixedChartField S x.2.2)
        (fun ν => leftTrunc S N (fastGraph S) ν x) μ := by
  have hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hx.2.2.2 hρ
  by_cases hμ : μ = 0
  · subst μ
    have hcomp : mixedStateComposition S (mixedChartField S x.2.2)
        (fun ν => leftTrunc S N (fastGraph S) ν x) 0 = 0 := by
      calc
        mixedStateComposition S (mixedChartField S x.2.2)
            (fun ν => leftTrunc S N (fastGraph S) ν x) 0 =
            mixedStateComposition S (fun _ _ => (0 : ℂ))
              (fun ν => leftTrunc S N (fastGraph S) ν x) 0 := by
                apply stageClose_mixedStateComposition_congr
                · intro κ hκ j
                  have hκ0 : κ = 0 := by
                    funext i
                    exact Nat.eq_zero_of_le_zero (hκ i)
                  subst κ
                  simpa using stageClose_mixedChartField_zero_row S h hη j
                · intro ν hν
                  rfl
        _ = 0 := by
          simp [mixedStateComposition, mixedStateTaylorPolynomial, finiteFastPolynomial]
    have hcoeff : fastGraphCoeff S x.1 x.2.2 0 = 0 := by
      simpa [fastGraphStep] using stageClose_fastGraphCoeff_fix S x.1 x.2.2 0
    have hleft : leftTrunc S N (fastGraph S) 0 x = 0 := by
      simp [leftTrunc, hA, fastGraph, hcoeff]
    rw [hleft, hcomp]
    simp
  · have hcomp :
        mixedStateComposition S (mixedChartField S x.2.2)
            (fun ν => leftTrunc S N (fastGraph S) ν x) μ =
          mixedStateComposition S (fastField S x.2.2)
            (fun ν => fastGraphCoeff S x.1 x.2.2 ν) μ := by
      apply stageClose_mixedStateComposition_congr
      · intro κ hκ j
        by_cases hκ0 : κ = 0
        · subst κ
          rw [stageClose_mixedChartField_zero_row S h hη j]
          simp [fastField]
        · simp [fastField, hκ0]
      · intro ν hν
        have hνA : mixedChartLeftCharge S ν < N :=
          lt_of_le_of_lt (stageClose_mixedChartCharge_mono S h hν).1 hA
        simp [leftTrunc, hνA, fastGraph]
    have hdiv : (mixedChartImbalance S μ : ℂ) + x.1 ≠ 0 := by
      have hxnorm : 0 < ‖x.1‖ := by
        exact lt_trans (by positivity) hx.1
      have hhalf : 0 < ‖x.1‖ / 2 := div_pos hxnorm (by norm_num)
      have hnorm : 0 < ‖(mixedChartImbalance S μ : ℂ) + x.1‖ :=
        lt_of_lt_of_le hhalf (stageClose_fastGraph_divisor S h hx hA)
      exact norm_pos_iff.mp hnorm
    have hfix := stageClose_fastGraphCoeff_fix S x.1 x.2.2 μ
    have hfix' : fastGraphCoeff S x.1 x.2.2 μ =
        mixedStateComposition S (fastField S x.2.2)
          (fastGraphCoeff S x.1 x.2.2) μ /
            ((mixedChartImbalance S μ : ℂ) + x.1) := by
      simpa [fastGraphStep, hμ] using hfix
    calc
      ((mixedChartImbalance S μ : ℂ) + x.1) * leftTrunc S N (fastGraph S) μ x =
          ((mixedChartImbalance S μ : ℂ) + x.1) * fastGraphCoeff S x.1 x.2.2 μ := by
            simp [leftTrunc, hA, fastGraph]
      _ = ((mixedChartImbalance S μ : ℂ) + x.1) *
          (mixedStateComposition S (fastField S x.2.2)
            (fastGraphCoeff S x.1 x.2.2) μ /
              ((mixedChartImbalance S μ : ℂ) + x.1)) := by rw [hfix']
      _ = mixedStateComposition S (fastField S x.2.2)
            (fastGraphCoeff S x.1 x.2.2) μ := mul_div_cancel₀ _ hdiv
      _ = mixedStateComposition S (mixedChartField S x.2.2)
            (fun ν => leftTrunc S N (fastGraph S) ν x) μ := hcomp.symm


private theorem fastIndex_degree_lt_of_le_ne {S : MixedSpec} {ν μ : MixedFastIndex S}
    (hνμ : ν ≤ μ) (hne : ν ≠ μ) : additiveFastDegree ν < additiveFastDegree μ := by
  unfold additiveFastDegree
  apply Finset.sum_lt_sum
  · intro i _
    exact hνμ i
  · have hcoord : ∃ i, ν i < μ i := by
      by_contra hn
      apply hne
      funext i
      exact le_antisymm (hνμ i) (le_of_not_gt (fun hlt => hn ⟨i, hlt⟩))
    obtain ⟨i, hi⟩ := hcoord
    exact ⟨i, Finset.mem_univ i, hi⟩

private theorem chart_graph_eq_leftTrunc (h : S.damped = true) (Φ : MixedFastChartLibrary S)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (x : MixedChartParameter S)
    (hx : x ∈ mixedFastChartDomain S N M (4 * Φ.parameterRadius)) (μ : MixedFastIndex S) :
    (Φ.chart N M hN hM).graph μ x = leftTrunc S N (fastGraph S) μ x := by
  classical
  have hρ : 4 * Φ.parameterRadius ≤ S.parameterRadius := by
    have h16 := Φ.parameter_inside
    have hp := Φ.parameter_positive
    nlinarith
  have hxbase : x ∈ fastBaseDomain S N (4 * Φ.parameterRadius) :=
    mixedFastChartDomain_subset_base S N M _ hx
  have hclaim : ∀ r (μ : MixedFastIndex S), additiveFastDegree μ = r →
      (Φ.chart N M hN hM).graph μ x = leftTrunc S N (fastGraph S) μ x := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro μ hr
      by_cases hA : mixedChartLeftCharge S μ < N
      · have heqU := stageClose_fastGraph_equation S h hρ μ x hxbase hA
        have heqC := (Φ.chart N M hN hM).graph_equation μ x hx hA
        have hcomp : mixedStateComposition S (mixedChartField S x.2.2)
            (fun ν => (Φ.chart N M hN hM).graph ν x) μ =
            mixedStateComposition S (mixedChartField S x.2.2)
              (fun ν => leftTrunc S N (fastGraph S) ν x) μ := by
          apply stageClose_mixedStateComposition_congr_strict
          · intro j
            have hparam : ‖x.2.2 - complexify S.parameterCenter‖ < 4 * Φ.parameterRadius := by
              rcases hx with ⟨_, _, _, hparam, _⟩
              exact hparam
            exact stageClose_mixedChartField_zero_row S h (lt_of_lt_of_le hparam hρ) j
          · intro ν hνμ hne
            have hlt : additiveFastDegree ν < r := by
              simpa [hr] using fastIndex_degree_lt_of_le_ne hνμ hne
            exact ih (additiveFastDegree ν) hlt ν rfl
        have hdiv : (mixedChartImbalance S μ : ℂ) + x.1 ≠ 0 := by
          have hxnorm : 0 < ‖x.1‖ := lt_trans (by positivity) hx.1
          have hhalf : 0 < ‖x.1‖ / 2 := div_pos hxnorm (by norm_num)
          have hnorm : 0 < ‖(mixedChartImbalance S μ : ℂ) + x.1‖ :=
            lt_of_lt_of_le hhalf (stageClose_fastGraph_divisor S h hxbase hA)
          exact norm_pos_iff.mp hnorm
        have hmul : ((mixedChartImbalance S μ : ℂ) + x.1) *
            (Φ.chart N M hN hM).graph μ x =
            ((mixedChartImbalance S μ : ℂ) + x.1) * leftTrunc S N (fastGraph S) μ x := by
          rw [heqC, heqU, hcomp]
        exact mul_left_cancel₀ hdiv hmul
      · have h0c : (Φ.chart N M hN hM).graph μ x = 0 :=
          (Φ.chart N M hN hM).graph_support μ x hA
        have h0u : leftTrunc S N (fastGraph S) μ x = 0 := by
          simp [leftTrunc, hA]
        rw [h0c, h0u]
  exact hclaim _ μ rfl

/-- A smaller parameter radius gives a smaller chart domain. -/
private theorem mixedFastChartDomain_of_le {N M : ℕ} {ρ ρ' : ℝ} (hρ : ρ ≤ ρ')
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M ρ) :
    x ∈ mixedFastChartDomain S N M ρ' := by
  rcases hx with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, h3, lt_of_lt_of_le h4 hρ, h5, h6⟩

/-- At charge zero the cutoff chart and the left truncation of the universal graph
evaluate to the same layer sum on the chart domain. -/
private theorem fastChargeTerm_zero_leftTrunc (h : S.damped = true) (Φ : MixedFastChartLibrary S)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (beta fiber : MixedChartArray S) (inputLog : MixedChartStateArray S)
    (constant : MixedChartArray S) (c Dv LDv q : ℂ) (pt : MixedCoefficientPoint S)
    (hx : ((c, (0 : ℂ), pt.2.2.2) : MixedChartParameter S) ∈
      mixedFastChartDomain S N M (4 * Φ.parameterRadius)) :
    fastChargeTerm S (Φ.chart N M hN hM).graph beta fiber inputLog constant
        0 c Dv LDv q pt =
      fastLayerEval S false (fun μ => leftTrunc S N (fastGraph S) μ (c, 0, pt.2.2.2))
        (fastAmplitudes pt) Dv := by
  unfold fastChargeTerm fastLayerEval
  rw [if_pos (rfl : (0 : ℕ) = 0)]
  refine tsum_congr fun μ => ?_
  have hg := chart_graph_eq_leftTrunc h Φ hN hM (c, (0 : ℂ), pt.2.2.2) hx μ
  simpa using congrArg (fun z : ℂ => z * fastMonomial (fastAmplitudes pt) μ *
    Dv ^ fastDampingSteps S false μ) hg

/-- A finite fast polynomial’s coefficient is analytic when every coefficient function is. -/
private theorem analyticOnNhd_coeff_finiteFastPolynomial_local
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (N : ℕ)
    (c : (Fin n → ℕ) → E → ℂ) (hc : ∀ ν, AnalyticOnNhd ℂ (c ν) U)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (finiteFastPolynomial N (fun ν => c ν x)).coeff m) U := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ ν ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
          (fun ν => (∑ i, (ν i).val) ≤ N),
        fun x => if Finsupp.equivFunOnFinite.symm (fun i => (ν i).val) = m
          then c (fun i => (ν i).val) x else 0) U := by
    apply Finset.analyticOnNhd_sum
    intro ν hν
    by_cases h : Finsupp.equivFunOnFinite.symm (fun i => (ν i).val) = m
    · simpa [h] using hc (fun i => (ν i).val)
    · simpa [h] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  simpa only [finiteFastPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    ← Finset.sum_fn] using hsum

/-- The coefficient of a product is analytic when both factors’ coefficients are. -/
private theorem analyticOnNhd_coeff_mul_family_local
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (P Q : E → MvPolynomial (Fin n) ℂ)
    (hP : ∀ k, AnalyticOnNhd ℂ (fun x => (P x).coeff k) U)
    (hQ : ∀ k, AnalyticOnNhd ℂ (fun x => (Q x).coeff k) U)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (P x * Q x).coeff m) U := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        fun x => (P x).coeff p.1 * (Q x).coeff p.2) U := by
    apply Finset.analyticOnNhd_sum
    intro p hp
    exact (hP p.1).mul (hQ p.2)
  simpa only [← Finset.sum_fn, MvPolynomial.coeff_mul] using hsum

/-- Substituting the last variable by a polynomial splits a monomial into a fast monomial times a power. -/
private theorem eval₂Hom_fastLast_monomial_local {n : ℕ}
    (P : MvPolynomial (Fin n) ℂ) (g : Fin (n + 1) → MvPolynomial (Fin n) ℂ)
    (hg : ∀ i, g (Fin.castSucc i) = MvPolynomial.X i)
    (hlast : g (Fin.last n) = P) (ν : Fin (n + 1) →₀ ℕ) (c : ℂ) :
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))) c *
        P ^ ν (Fin.last n) := by
  classical
  let fast := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
  have hmon : MvPolynomial.monomial fast c =
      MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i) := by
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype fast (fun i e => MvPolynomial.X i ^ e) (by intro i; simp)]
    simp [fast, Finsupp.equivFunOnFinite]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
        MvPolynomial.C c * (∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i)) *
          P ^ ν (Fin.last n) := by
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
      rw [Finsupp.prod_fintype ν (fun i e => g i ^ e) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp only [hg, hlast]
      ac_rfl
    _ = MvPolynomial.monomial fast c * P ^ ν (Fin.last n) := by rw [← hmon]

/-- The fast/state substitution’s coefficient stays analytic in a parameter. -/
private theorem analyticOnNhd_coeff_eval₂_fastLast_local {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (N : ℕ)
    (w : (Fin (n + 1) → ℕ) → E → ℂ) (τ : (Fin n → ℕ) → E → ℂ)
    (hw : ∀ ν, AnalyticOnNhd ℂ (w ν) U) (hτ : ∀ ν, AnalyticOnNhd ℂ (τ ν) U)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ
      (fun x =>
        let P := finiteFastPolynomial N (fun ν => τ ν x)
        let g := fun i : Fin (n + 1) =>
          if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
        (MvPolynomial.eval₂Hom MvPolynomial.C g
          (finiteFastPolynomial N (fun ν => w ν x))).coeff m) U := by
  classical
  let P : E → MvPolynomial (Fin n) ℂ := fun x =>
    finiteFastPolynomial N (fun ν => τ ν x)
  have hP : ∀ k, AnalyticOnNhd ℂ (fun x => (P x).coeff k) U := by
    intro k
    exact analyticOnNhd_coeff_finiteFastPolynomial_local N τ hτ k
  have hpow : ∀ j k, AnalyticOnNhd ℂ (fun x => ((P x) ^ j).coeff k) U := by
    intro j
    induction j with
    | zero =>
        intro k
        simpa using (analyticOnNhd_const :
          AnalyticOnNhd ℂ (fun _ : E => ((1 : MvPolynomial (Fin n) ℂ).coeff k)) U)
    | succ j ih =>
        intro k
        simpa only [pow_succ] using
          (analyticOnNhd_coeff_mul_family_local (fun x => (P x) ^ j) P ih hP k)
  let g : E → Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun x i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P x
  have hg (x : E) (i : Fin n) : g x (Fin.castSucc i) = MvPolynomial.X i := by
    simp [g]
  have hlast (x : E) : g x (Fin.last n) = P x := by
    simp [g]
  have hterm (ν : Fin (n + 1) → ℕ) : AnalyticOnNhd ℂ
      (fun x =>
        (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (w ν x))).coeff m) U := by
    let fast := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
    have hmono : ∀ k, AnalyticOnNhd ℂ
        (fun x => (MvPolynomial.monomial fast (w ν x)).coeff k) U := by
      intro k
      by_cases hk : fast = k
      · simpa [hk] using hw ν
      · simpa [hk] using (analyticOnNhd_const :
          AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
    have heval : ∀ x,
        MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (w ν x)) =
        MvPolynomial.monomial fast (w ν x) * (P x) ^ ν (Fin.last n) := by
      intro x
      simpa [fast] using
        (eval₂Hom_fastLast_monomial_local (P x) (g x) (hg x) (hlast x)
          (Finsupp.equivFunOnFinite.symm ν) (w ν x))
    have hmul := analyticOnNhd_coeff_mul_family_local
      (fun x => MvPolynomial.monomial fast (w ν x))
      (fun x => (P x) ^ ν (Fin.last n)) hmono (hpow _) m
    simpa only [← heval] using hmul
  have hsum : AnalyticOnNhd ℂ
      (fun x => (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
        (finiteFastPolynomial N (fun ν => w ν x))).coeff m) U := by
    change AnalyticOnNhd ℂ
      (fun x =>
        (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (∑ ν ∈ (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
            (fun ν => (∑ i, (ν i).val) ≤ N),
            MvPolynomial.monomial
              (Finsupp.equivFunOnFinite.symm (fun i => (ν i).val))
              (w (fun i => (ν i).val) x))).coeff m) U
    simp only [map_sum, MvPolynomial.coeff_sum, ← Finset.sum_fn]
    apply Finset.analyticOnNhd_sum
    intro ν hν
    exact hterm (fun i => (ν i).val)
  simpa only [P, g] using hsum

/-- State composition against the reduced field is analytic in an auxiliary complex parameter at `0`. -/
private theorem analyticAt_fastStateComposition
    (S : MixedSpec) (η : ComplexSpace S.ordinaryDimension) (μ : MixedFastIndex S)
    (φ : ℂ → MixedFastIndex S → ℂ)
    (hφ : ∀ ν, AnalyticAt ℂ (fun h => φ h ν) 0) :
    AnalyticAt ℂ (fun h => mixedStateComposition S (fastField S η) (φ h) μ) 0 := by
  classical
  let U : Set ℂ := {0}
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let w : (Fin (n + 1) → ℕ) → ℂ → ℂ := fun ν h =>
    iteratedDeriv (ν (Fin.last n))
      (fastField S η (fun i => ν (Fin.castAdd 1 i))) 0 /
        ((ν (Fin.last n)).factorial : ℂ)
  let τ : (Fin n → ℕ) → ℂ → ℂ := fun ν h => φ h ν
  have hw : ∀ ν, AnalyticOnNhd ℂ (w ν) U := by
    intro ν x hx
    exact analyticAt_const
  have hτ : ∀ ν, AnalyticOnNhd ℂ (τ ν) U := by
    intro ν x hx
    have hx0 : x = 0 := Set.mem_singleton_iff.mp hx
    subst x
    exact hφ ν
  have h := analyticOnNhd_coeff_eval₂_fastLast_local N w τ hw hτ
    (Finsupp.equivFunOnFinite.symm μ)
  have h0 : AnalyticAt ℂ
      (fun h =>
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (n + 1) =>
            if hi : i.val < n then MvPolynomial.X ⟨i.val, hi⟩
            else finiteFastPolynomial N (fun ν => τ ν h))
          (finiteFastPolynomial N (fun ν => w ν h))).coeff
          (Finsupp.equivFunOnFinite.symm μ)) 0 := by
    exact h 0 (by simp [U])
  simpa [mixedStateComposition, mixedStateTaylorPolynomial, w, τ, n, N] using h0

/-- State composition against the reduced field is analytic in an auxiliary complex parameter. -/
private theorem analyticOnNhd_fastStateComposition
    (S : MixedSpec) (η : ComplexSpace S.ordinaryDimension) (μ : MixedFastIndex S)
    (φ : ℂ → MixedFastIndex S → ℂ) {U : Set ℂ}
    (hφ : ∀ ν, AnalyticOnNhd ℂ (fun h => φ h ν) U) :
    AnalyticOnNhd ℂ (fun h => mixedStateComposition S (fastField S η) (φ h) μ) U := by
  classical
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let w : (Fin (n + 1) → ℕ) → ℂ → ℂ := fun ν _ =>
    iteratedDeriv (ν (Fin.last n))
      (fastField S η (fun i => ν (Fin.castAdd 1 i))) 0 /
        ((ν (Fin.last n)).factorial : ℂ)
  let τ : (Fin n → ℕ) → ℂ → ℂ := fun ν h => φ h ν
  have hw : ∀ ν, AnalyticOnNhd ℂ (w ν) U := by
    intro ν
    simpa [w] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ =>
        iteratedDeriv (ν (Fin.last n))
          (fastField S η (fun i => ν (Fin.castAdd 1 i))) 0 /
            ((ν (Fin.last n)).factorial : ℂ)) U)
  have h := analyticOnNhd_coeff_eval₂_fastLast_local N w τ hw hφ
    (Finsupp.equivFunOnFinite.symm μ)
  simpa [mixedStateComposition, mixedStateTaylorPolynomial, w, τ, n, N] using h

/-- A finite fast polynomial of degree `N` reads coefficients only up to additive degree `N`. -/
private theorem finiteFastPolynomial_congr_of_le {n : ℕ} (N : ℕ)
    {c c' : (Fin n → ℕ) → ℂ}
    (h : ∀ ν, additiveFastDegree ν ≤ N → c ν = c' ν) :
    finiteFastPolynomial N c = finiteFastPolynomial N c' := by
  unfold finiteFastPolynomial
  refine Finset.sum_congr rfl ?_
  intro ν hν
  have hsum : (∑ i, (ν i).val) ≤ N := (Finset.mem_filter.mp hν).2
  have hdeg : additiveFastDegree (fun i => (ν i).val) ≤ N := by
    simpa [additiveFastDegree] using hsum
  rw [h _ hdeg]

/-- State composition at `μ` reads the fast coefficients only up to the degree of `μ`. -/
private theorem mixedStateComposition_congr_le (S : MixedSpec)
    (F : MixedFastIndex S → ℂ → ℂ) {φ ψ : MixedFastIndex S → ℂ} {μ : MixedFastIndex S}
    (h : ∀ ν, additiveFastDegree ν ≤ additiveFastDegree μ → φ ν = ψ ν) :
    mixedStateComposition S F φ μ = mixedStateComposition S F ψ μ := by
  have hpoly : finiteFastPolynomial (additiveFastDegree μ) φ =
      finiteFastPolynomial (additiveFastDegree μ) ψ :=
    finiteFastPolynomial_congr_of_le _ h
  simp only [mixedStateComposition, hpoly]

/-- One triangular step with the divisor written as `h / (1 + Δ h)`, holomorphic at inverse slope zero. -/
private def inverseSlopeGraphStep (S : MixedSpec) (η : ComplexSpace S.ordinaryDimension)
    (h : ℂ) (φ : MixedFastIndex S → ℂ) (μ : MixedFastIndex S) : ℂ :=
  if μ = 0 then 0 else
    mixedStateComposition S (fastField S η) φ μ *
      (h / (1 + (mixedChartImbalance S μ : ℂ) * h))

/-- The triangular iteration in the inverse slope, started from zero. -/
private def inverseSlopeGraphIter (S : MixedSpec) (η : ComplexSpace S.ordinaryDimension) :
    ℕ → ℂ → MixedFastIndex S → ℂ
  | 0 => fun _ _ => 0
  | n + 1 => fun h μ => inverseSlopeGraphStep S η h (inverseSlopeGraphIter S η n h) μ

/-- Every iterate is analytic at inverse slope zero. -/
private theorem inverseSlopeGraphIter_analytic (S : MixedSpec)
    (η : ComplexSpace S.ordinaryDimension) :
    ∀ n μ, AnalyticAt ℂ (fun h => inverseSlopeGraphIter S η n h μ) 0 := by
  intro n
  induction n with
  | zero =>
      intro μ
      simpa [inverseSlopeGraphIter] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) 0)
  | succ n ih =>
      intro μ
      by_cases hμ : μ = 0
      · subst μ
        simpa [inverseSlopeGraphIter, inverseSlopeGraphStep] using
          (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) 0)
      · simp only [inverseSlopeGraphIter, inverseSlopeGraphStep, ite_eq_right hμ]
        have hcomp := analyticAt_fastStateComposition S η μ
          (fun h ν => inverseSlopeGraphIter S η n h ν) ih
        let d : ℂ := (mixedChartImbalance S μ : ℂ)
        have hden : AnalyticAt ℂ (fun h : ℂ => 1 + d * h) 0 :=
          analyticAt_const.add (analyticAt_const.mul analyticAt_id)
        have hden0 : (fun h : ℂ => 1 + d * h) 0 ≠ 0 := by simp
        have hfactor : AnalyticAt ℂ (fun h : ℂ => h / (1 + d * h)) 0 :=
          analyticAt_id.div hden hden0
        exact hcomp.mul hfactor

/-- Off zero, the inverse-slope step is the ordinary graph step at slope `h⁻¹`. -/
private theorem inverseSlopeGraphStep_eq (S : MixedSpec)
    (η : ComplexSpace S.ordinaryDimension) {h : ℂ} (hh : h ≠ 0)
    (φ : MixedFastIndex S → ℂ) (μ : MixedFastIndex S) :
    inverseSlopeGraphStep S η h φ μ = fastGraphStep S h⁻¹ η φ μ := by
  classical
  by_cases hμ : μ = 0
  · simp [inverseSlopeGraphStep, fastGraphStep, hμ]
  · simp only [inverseSlopeGraphStep, fastGraphStep, ite_eq_right hμ]
    let d : ℂ := (mixedChartImbalance S μ : ℂ)
    change mixedStateComposition S (fastField S η) φ μ * (h / (1 + d * h)) =
      mixedStateComposition S (fastField S η) φ μ / (d + h⁻¹)
    have hrel : d + h⁻¹ = (1 + d * h) * h⁻¹ := by
      dsimp [d]
      field_simp [hh]
      ring
    have hratio : h / (1 + d * h) = (d + h⁻¹)⁻¹ := by
      by_cases hd : 1 + d * h = 0
      · have hd' : d + h⁻¹ = 0 := by rw [hrel, hd]; simp
        simp [hd, hd']
      · have hd' : d + h⁻¹ ≠ 0 := by
          rw [hrel]
          exact mul_ne_zero hd (inv_ne_zero hh)
        field_simp [hh, hd, hd']
        <;> ring
    calc
      mixedStateComposition S (fastField S η) φ μ * (h / (1 + d * h)) =
          mixedStateComposition S (fastField S η) φ μ * (d + h⁻¹)⁻¹ := by rw [hratio]
      _ = mixedStateComposition S (fastField S η) φ μ / (d + h⁻¹) := by
          rw [div_eq_mul_inv]

/-- The inverse-slope iteration matches the ordinary triangular iteration. -/
private theorem inverseSlopeGraphIter_eq_iterate (S : MixedSpec)
    (η : ComplexSpace S.ordinaryDimension) {h : ℂ} (hh : h ≠ 0) :
    ∀ n, inverseSlopeGraphIter S η n h =
      (fastGraphStep S h⁻¹ η)^[n] 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      funext μ
      simp only [inverseSlopeGraphIter, Function.iterate_succ_apply']
      calc
        inverseSlopeGraphStep S η h (inverseSlopeGraphIter S η n h) μ =
            fastGraphStep S h⁻¹ η (inverseSlopeGraphIter S η n h) μ :=
          inverseSlopeGraphStep_eq S η hh _ _
        _ = fastGraphStep S h⁻¹ η ((fastGraphStep S h⁻¹ η)^[n] 0) μ := by rw [ih]

/-- After `degree + 1` steps the iteration is the graph coefficient. -/
private theorem inverseSlopeGraphIter_eq_coeff (S : MixedSpec)
    (η : ComplexSpace S.ordinaryDimension) {h : ℂ} (hh : h ≠ 0)
    (μ : MixedFastIndex S) :
    inverseSlopeGraphIter S η (additiveFastDegree μ + 1) h μ =
      fastGraphCoeff S h⁻¹ η μ := by
  change inverseSlopeGraphIter S η (additiveFastDegree μ + 1) h μ =
    ((fastGraphStep S h⁻¹ η)^[additiveFastDegree μ + 1] 0) μ
  exact (congrFun (inverseSlopeGraphIter_eq_iterate S η hh _)) μ

/-- The removable extension equals the inverse-slope iteration at every inverse slope. -/
private theorem fastGraph_infinity_extension_eq (S : MixedSpec) (mu : MixedFastIndex S)
    (eta : ComplexSpace S.ordinaryDimension) :
    fastInfinityExtension (fun c => fastGraph S mu (c, 0, eta)) =
      fun h => inverseSlopeGraphIter S eta (additiveFastDegree mu + 1) h mu := by
  let H : ℂ → ℂ := fun h =>
    inverseSlopeGraphIter S eta (additiveFastDegree mu + 1) h mu
  let G : ℂ → ℂ := fun h => fastGraph S mu (h⁻¹, 0, eta)
  have hH : AnalyticAt ℂ H 0 := inverseSlopeGraphIter_analytic S eta _ mu
  have hG_eq : G =ᶠ[𝓝[≠] (0 : ℂ)] H := by
    filter_upwards [eventually_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := by simpa using hh
    exact (inverseSlopeGraphIter_eq_coeff S eta hh0 mu).symm
  have hH_tendsto : Tendsto H (𝓝[≠] (0 : ℂ)) (𝓝 (H 0)) :=
    hH.continuousAt.tendsto.mono_left inf_le_left
  have hG_tendsto : Tendsto G (𝓝[≠] (0 : ℂ)) (𝓝 (H 0)) :=
    hH_tendsto.congr' hG_eq.symm
  have hlim : Filter.limUnder (𝓝[≠] (0 : ℂ))
      (fun z => (fun c => fastGraph S mu (c, 0, eta)) z⁻¹) = H 0 :=
    hG_tendsto.limUnder_eq
  funext h
  by_cases hh : h = 0
  · subst h
    simpa [fastInfinityExtension, H, G] using hlim
  · simp only [fastInfinityExtension, ite_eq_right hh, H]
    change fastGraphCoeff S h⁻¹ eta mu =
      inverseSlopeGraphIter S eta (additiveFastDegree mu + 1) h mu
    exact (inverseSlopeGraphIter_eq_coeff S eta hh mu).symm

/-- Each output-graph coefficient extends holomorphically through inverse slope zero. -/
private theorem stageClose_fastGraph_infinity_analytic (S : MixedSpec) (mu : MixedFastIndex S)
    (eta : ComplexSpace S.ordinaryDimension) :
    AnalyticAt ℂ (fastInfinityExtension (fun c => fastGraph S mu (c, 0, eta))) 0 := by
  rw [fastGraph_infinity_extension_eq]
  exact inverseSlopeGraphIter_analytic S eta _ mu

/-- At charge zero the endpoint factor is the output graph, and only at balanced degree zero
with zero input index. -/
private theorem fastEndpointFactor_zero_graph (S : MixedSpec) (ell : ℕ)
    (μout μin : MixedFastIndex S) (η : ComplexSpace S.ordinaryDimension) (v c : ℂ) :
    fastEndpointFactor S 0 ell μout μin η v c =
      if ell = 0 ∧ μin = 0 then fastGraph S μout (c, 0, η) else 0 := by
  classical
  simp [fastEndpointFactor]

/-- The removable extension of a charge-zero endpoint factor is the graph extension, or zero. -/
private theorem fastInfinityExtension_endpoint_zero (S : MixedSpec) (ell : ℕ)
    (μout μin : MixedFastIndex S) (η : ComplexSpace S.ordinaryDimension) (v : ℂ) :
    fastInfinityExtension (fastEndpointFactor S 0 ell μout μin η v) =
      if ell = 0 ∧ μin = 0 then
        fastInfinityExtension (fun c => fastGraph S μout (c, 0, η))
      else fun _ => 0 := by
  classical
  by_cases h : ell = 0 ∧ μin = 0
  · rcases h with ⟨rfl, rfl⟩
    have hfun : fastEndpointFactor S 0 0 μout 0 η v =
        fun c => fastGraph S μout (c, 0, η) := by
      funext c
      rw [fastEndpointFactor_zero_graph]
      simp
    rw [hfun]
    simp
  · have hfun : fastEndpointFactor S 0 ell μout μin η v = fun _ => 0 := by
      funext c
      rw [fastEndpointFactor_zero_graph]
      simp [h]
    rw [hfun, ite_eq_right h]
    funext z
    by_cases hz : z = 0
    · subst z
      simp only [fastInfinityExtension, if_pos rfl]
      exact tendsto_const_nhds.limUnder_eq
    · simp [fastInfinityExtension, hz]

/-- The zero index has left and right charge zero. -/
private theorem mixedChartCharge_zero (S : MixedSpec) :
    mixedChartLeftCharge S 0 = 0 ∧ mixedChartRightCharge S 0 = 0 := by
  constructor <;> simp [mixedChartLeftCharge, mixedChartRightCharge, mixedLeftCost, mixedRightCost]

/-- With a zero input index, the pair's damping power is the output damping power. -/
private theorem fastPairSteps_zero_input (S : MixedSpec) (μ : MixedFastIndex S) :
    fastPairSteps S (μ, 0) = fastDampingSteps S false μ := by
  unfold fastPairSteps fastDampingSteps
  rw [(mixedChartCharge_zero S).2, add_zero]
  rw [ite_eq_right (by decide : ¬ ((false : Bool) = true))]

/-- A charge-zero endpoint summand is the graph's inverse-slope Taylor coefficient, or zero. -/
private theorem fastChargeZero_summand_eq (S : MixedSpec) (i : ℕ)
    (μ : MixedFastIndex S × MixedFastIndex S) (ell : ℕ)
    (η : ComplexSpace S.ordinaryDimension) (v Dv LDv : ℂ)
    (amp : ComplexSpace (S.left.count + S.right.count)) :
    iteratedDeriv i (fastInfinityExtension
        (fastEndpointFactor S 0 ell μ.1 μ.2 η v)) 0 / (i.factorial : ℂ) *
      fastMonomial amp (fun t => μ.1 t + μ.2 t) *
      Dv ^ (fastPairSteps S μ - ell) * LDv ^ ell =
      if ell = 0 ∧ μ.2 = 0 then
        iteratedDeriv i (fastInfinityExtension (fun c => fastGraph S μ.1 (c, 0, η))) 0 /
            (i.factorial : ℂ) *
          fastMonomial amp μ.1 * Dv ^ fastDampingSteps S false μ.1
      else 0 := by
  classical
  by_cases h : ell = 0 ∧ μ.2 = 0
  · rw [if_pos h]
    rcases h with ⟨hell, hin⟩
    subst hell
    have hμ : μ = (μ.1, 0) := Prod.ext rfl hin
    rw [hμ]
    have hext := fastInfinityExtension_endpoint_zero S 0 μ.1 (0 : MixedFastIndex S) η v
    simp only [ite_true, true_and] at hext
    rw [hext, fastPairSteps_zero_input, Nat.sub_zero, pow_zero, mul_one]
    congr 1
  · rw [if_neg h]
    have hext : fastInfinityExtension (fastEndpointFactor S 0 ell μ.1 μ.2 η v) = fun _ => 0 := by
      simpa [h] using fastInfinityExtension_endpoint_zero S ell μ.1 μ.2 η v
    rw [hext, iteratedDeriv_const]
    simp

/-- At charge zero, the endpoint double sum is the layer sum of the graph’s inverse-slope
Taylor coefficients. -/
private theorem fastFullCharge_zero_inner (S : MixedSpec) (i : ℕ)
    (η : ComplexSpace S.ordinaryDimension) (v Dv LDv : ℂ)
    (amp : ComplexSpace (S.left.count + S.right.count)) :
    (∑' (μ : MixedFastIndex S × MixedFastIndex S) (ell : ℕ),
        iteratedDeriv i (fastInfinityExtension
            (fastEndpointFactor S 0 ell μ.1 μ.2 η v)) 0 / (i.factorial : ℂ) *
          fastMonomial amp (fun t => μ.1 t + μ.2 t) *
          Dv ^ (fastPairSteps S μ - ell) * LDv ^ ell) =
      ∑' μ : MixedFastIndex S,
        iteratedDeriv i (fastInfinityExtension (fun c => fastGraph S μ (c, 0, η))) 0 /
            (i.factorial : ℂ) *
          fastMonomial amp μ * Dv ^ fastDampingSteps S false μ := by
  classical
  let F : (MixedFastIndex S × MixedFastIndex S) → ℕ → ℂ := fun μ ell =>
    iteratedDeriv i (fastInfinityExtension
        (fastEndpointFactor S 0 ell μ.1 μ.2 η v)) 0 / (i.factorial : ℂ) *
      fastMonomial amp (fun t => μ.1 t + μ.2 t) *
      Dv ^ (fastPairSteps S μ - ell) * LDv ^ ell
  let term : MixedFastIndex S → ℂ := fun μ =>
    iteratedDeriv i (fastInfinityExtension (fun c => fastGraph S μ (c, 0, η))) 0 /
        (i.factorial : ℂ) *
      fastMonomial amp μ * Dv ^ fastDampingSteps S false μ
  have hF : ∀ μ ell, F μ ell = if ell = 0 ∧ μ.2 = 0 then term μ.1 else 0 := by
    intro μ ell
    simpa [F, term] using fastChargeZero_summand_eq S i μ ell η v Dv LDv amp
  have hinner : ∀ μ, ∑' ell, F μ ell = if μ.2 = 0 then term μ.1 else 0 := by
    intro μ
    have hsingle : ∀ ell, ell ≠ 0 → F μ ell = 0 := by
      intro ell hne
      have hcond : ¬ (ell = 0 ∧ μ.2 = 0) := fun hc => hne hc.1
      simpa [hcond] using hF μ ell
    rw [tsum_eq_single 0 hsingle]
    simpa using hF μ 0
  let g : MixedFastIndex S → MixedFastIndex S × MixedFastIndex S := fun ν => (ν, 0)
  have hg : Function.Injective g := fun a b hab => congrArg Prod.fst hab
  let f : MixedFastIndex S × MixedFastIndex S → ℂ :=
    fun μ => if μ.2 = 0 then term μ.1 else 0
  have hsup : Function.support f ⊆ Set.range g := by
    intro μ hμ
    rw [Function.mem_support] at hμ
    cases μ with
    | mk a b =>
      by_cases h2 : b = 0
      · subst h2
        exact ⟨a, rfl⟩
      · exact False.elim (hμ (by simp [f, h2]))
  have hcomp : ∀ ν, f (g ν) = term ν := by
    intro ν
    simp [f, g]
  calc
    (∑' μ, ∑' ell, F μ ell) = ∑' μ, f μ := by
      simp only [f]
      exact tsum_congr hinner
    _ = ∑' ν, f (g ν) := (hg.tsum_eq hsup).symm
    _ = ∑' ν, term ν := tsum_congr hcomp

/-- At charge zero the truncated endpoint value is the layer sum of the graph’s Taylor polynomials
in the inverse slope. -/
private theorem fastFullChargeTerm_zero_eq_sum (S : MixedSpec) (Q : ℕ)
    (Dv LDv q h : ℂ) (pt : MixedCoefficientPoint S) :
    fastFullChargeTerm S Q 0 Dv LDv q h pt =
      ∑ i ∈ Finset.range Q, h ^ i *
        fastLayerEval S false
          (fun μ => iteratedDeriv i
              (fastInfinityExtension (fun c => fastGraph S μ (c, 0, pt.2.2.2))) 0 /
            (i.factorial : ℂ))
          (fastAmplitudes pt) Dv := by
  classical
  unfold fastFullChargeTerm fastLayerEval
  rw [if_pos (rfl : (0 : ℕ) = 0)]
  simp only [one_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [fastFullCharge_zero_inner S i pt.2.2.2 pt.2.2.1 Dv LDv (fastAmplitudes pt)]

/-- At charge zero, once every inverse-slope slice is summable, the truncated endpoint value is the
single layer sum of the graph’s Taylor polynomial in the inverse slope. -/
private theorem fastFullChargeTerm_zero_eq_eval (S : MixedSpec) (Q : ℕ)
    (Dv LDv q h : ℂ) (pt : MixedCoefficientPoint S)
    (hsum : ∀ i ∈ Finset.range Q, Summable fun μ : MixedFastIndex S =>
      iteratedDeriv i (fastInfinityExtension (fun c => fastGraph S μ (c, 0, pt.2.2.2))) 0 /
          (i.factorial : ℂ) *
        fastMonomial (fastAmplitudes pt) μ * Dv ^ fastDampingSteps S false μ) :
    fastFullChargeTerm S Q 0 Dv LDv q h pt =
      fastLayerEval S false
        (fun μ => ∑ i ∈ Finset.range Q, h ^ i *
          (iteratedDeriv i
            (fastInfinityExtension (fun c => fastGraph S μ (c, 0, pt.2.2.2))) 0 /
            (i.factorial : ℂ)))
        (fastAmplitudes pt) Dv := by
  classical
  rw [fastFullChargeTerm_zero_eq_sum]
  unfold fastLayerEval
  set amp := fastAmplitudes pt
  set c : ℕ → MixedFastIndex S → ℂ := fun i μ =>
    iteratedDeriv i (fastInfinityExtension (fun z => fastGraph S μ (z, 0, pt.2.2.2))) 0 /
      (i.factorial : ℂ)
  have hpull : ∀ μ, (∑ i ∈ Finset.range Q, h ^ i * c i μ) *
      fastMonomial amp μ * Dv ^ fastDampingSteps S false μ =
      ∑ i ∈ Finset.range Q, h ^ i * c i μ * fastMonomial amp μ *
        Dv ^ fastDampingSteps S false μ := by
    intro μ
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [tsum_congr hpull]
  have hslice : ∀ i ∈ Finset.range Q, Summable fun μ : MixedFastIndex S =>
      h ^ i * (c i μ * fastMonomial amp μ * Dv ^ fastDampingSteps S false μ) := by
    intro i hi
    simpa [c] using (hsum i hi).mul_left (h ^ i)
  have hslice' : ∀ i ∈ Finset.range Q, Summable fun μ : MixedFastIndex S =>
      h ^ i * c i μ * fastMonomial amp μ * Dv ^ fastDampingSteps S false μ := by
    intro i hi
    simpa [mul_assoc] using hslice i hi
  rw [Summable.tsum_finsetSum hslice']
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hassoc : (fun μ => h ^ i * c i μ * fastMonomial amp μ *
      Dv ^ fastDampingSteps S false μ) =
      fun μ => h ^ i * (c i μ * fastMonomial amp μ * Dv ^ fastDampingSteps S false μ) := by
    funext μ
    ring
  rw [hassoc, (hsum i hi).tsum_mul_left]

/-- At charge zero the inverse-slope coefficient of the output graph is the Taylor coefficient of
the graph’s removable extension. -/
private theorem fastGraphTaylor_coeff_eq_endpoint (S : MixedSpec) (i : ℕ)
    (μ : MixedFastIndex S) (η : ComplexSpace S.ordinaryDimension) (v : ℂ) :
    fastEndpointInfinityCoefficient S 0 0 i (μ, 0) (v, η) =
      iteratedDeriv i (fastInfinityExtension (fun c => fastGraph S μ (c, 0, η))) 0 /
        (i.factorial : ℂ) := by
  have hext := fastInfinityExtension_endpoint_zero S 0 μ (0 : MixedFastIndex S) η v
  have hext' : fastInfinityExtension (fastEndpointFactor S 0 0 μ 0 η v) =
      fastInfinityExtension (fun c => fastGraph S μ (c, 0, η)) := by
    simpa using hext
  unfold fastEndpointInfinityCoefficient
  rw [hext']

/-- Each inverse-slope Taylor slice of the output graph is absolutely summable on the coefficient
room, with damping argument at most `1`. -/
private theorem fastGraphTaylor_slice_summable {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (i : ℕ) (v : ℂ) (η : ComplexSpace S.ordinaryDimension)
    (amp : ComplexSpace (S.left.count + S.right.count)) (Dv : ℂ)
    (hv : ‖v‖ < 2 * κ.state) (hη : ‖η - complexify S.parameterCenter‖ < 2 * κ.parameter)
    (ha : ‖amp‖ ≤ 2 * κ.amplitude) (hDv : ‖Dv‖ ≤ 1) :
    Summable fun μ : MixedFastIndex S =>
      iteratedDeriv i (fastInfinityExtension (fun c => fastGraph S μ (c, 0, η))) 0 /
          (i.factorial : ℂ) *
        fastMonomial amp μ * Dv ^ fastDampingSteps S false μ := by
  classical
  obtain ⟨maj, hmaj0, hsum, hbd⟩ := κ.endpoint_gevrey 0 (1 : ℝ) le_rfl
  let ι : MixedFastIndex S → (MixedFastIndex S × MixedFastIndex S) × ℕ :=
    fun μ => ((μ, 0), 0)
  have hι : Function.Injective ι := fun a b h => by
    simpa [ι] using congrArg (fun z : (MixedFastIndex S × MixedFastIndex S) × ℕ => z.1.1) h
  let M : (MixedFastIndex S × MixedFastIndex S) × ℕ → ℝ := fun z =>
    maj z.1 z.2 * (2 * κ.amplitude) ^ (additiveFastDegree z.1.1 + additiveFastDegree z.1.2) *
      (1 : ℝ) ^ z.2
  have hM : Summable M := by
    simpa [M] using hsum
  have hMι : Summable (M ∘ ι) := hM.comp_injective hι
  set C : ℝ := κ.gevreyRate ^ i * (i.factorial : ℝ) with hC
  have hG : Summable fun μ : MixedFastIndex S =>
      C * maj (μ, 0) 0 * (2 * κ.amplitude) ^ additiveFastDegree μ := by
    have h0 : additiveFastDegree (0 : MixedFastIndex S) = 0 := by simp [additiveFastDegree]
    convert hMι.mul_left C using 1
    ext μ
    simp [M, ι, h0, C]
    ring
  refine Summable.of_norm_bounded hG ?_
  intro μ
  have hcoeff : ‖iteratedDeriv i
        (fastInfinityExtension (fun c => fastGraph S μ (c, 0, η))) 0 / (i.factorial : ℂ)‖ ≤
      C * maj (μ, 0) 0 := by
    rw [← fastGraphTaylor_coeff_eq_endpoint S i μ η v, hC]
    exact hbd 0 i (μ, 0) v η hv hη
  have hmono : ‖fastMonomial amp μ‖ ≤ (2 * κ.amplitude) ^ additiveFastDegree μ :=
    norm_fastMonomial_le_of_le amp μ (fun j => (norm_le_pi_norm amp j).trans ha)
  have hpow : ‖Dv ^ fastDampingSteps S false μ‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hDv
  have hmaj : 0 ≤ maj (μ, 0) 0 := hmaj0 (μ, 0) 0
  have hC0 : 0 ≤ C := by
    rw [hC]
    have := κ.gevreyRate_pos
    positivity
  calc
    ‖iteratedDeriv i (fastInfinityExtension (fun c => fastGraph S μ (c, 0, η))) 0 /
          (i.factorial : ℂ) * fastMonomial amp μ * Dv ^ fastDampingSteps S false μ‖
      = ‖iteratedDeriv i (fastInfinityExtension (fun c => fastGraph S μ (c, 0, η))) 0 /
          (i.factorial : ℂ)‖ * ‖fastMonomial amp μ‖ *
        ‖Dv ^ fastDampingSteps S false μ‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ (C * maj (μ, 0) 0) * ‖fastMonomial amp μ‖ *
        ‖Dv ^ fastDampingSteps S false μ‖ := by
        gcongr
    _ ≤ (C * maj (μ, 0) 0) * (2 * κ.amplitude) ^ additiveFastDegree μ *
        ‖Dv ^ fastDampingSteps S false μ‖ := by
        gcongr
    _ ≤ (C * maj (μ, 0) 0) * (2 * κ.amplitude) ^ additiveFastDegree μ * 1 := by
        have hnonneg : 0 ≤ (C * maj (μ, 0) 0) *
            (2 * κ.amplitude) ^ additiveFastDegree μ := by
          have hamp : 0 ≤ 2 * κ.amplitude := by linarith [κ.amplitude_pos]
          exact mul_nonneg (mul_nonneg hC0 hmaj) (pow_nonneg hamp _)
        exact mul_le_mul_of_nonneg_left hpow hnonneg
    _ = C * maj (μ, 0) 0 * (2 * κ.amplitude) ^ additiveFastDegree μ := by ring

/-- One left intercept is at most the sum of their moduli. -/
private theorem left_intercept_norm_le_sum (S : MixedSpec) (j : Fin S.left.count) :
    ‖(S.left.intercept j : ℂ)‖ ≤ ∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖ :=
  Finset.single_le_sum (fun i _ => norm_nonneg (S.left.intercept i : ℂ)) (Finset.mem_univ j)

/-- One right intercept is at most the sum of their moduli. -/
private theorem right_intercept_norm_le_sum (S : MixedSpec) (j : Fin S.right.count) :
    ‖(S.right.intercept j : ℂ)‖ ≤ ∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖ :=
  Finset.single_le_sum (fun i _ => norm_nonneg (S.right.intercept i : ℂ)) (Finset.mem_univ j)

/-- The left charge grows at most linearly with the left degree. -/
private theorem mixedLeftCost_norm_le_degree (S : MixedSpec) (μ : MixedFastIndex S) :
    ‖(mixedLeftCost S false μ : ℂ)‖ ≤
      (∑ j : Fin S.left.count, ‖(S.left.intercept j : ℂ)‖) *
        (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by
  unfold mixedLeftCost
  push_cast
  have hsum : ∑ j : Fin S.left.count,
      ‖(S.left.intercept j : ℂ) * (μ (Fin.castAdd S.right.count j) : ℂ)‖ ≤
      ∑ j : Fin S.left.count,
        (∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖) *
          (μ (Fin.castAdd S.right.count j) : ℝ) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (left_intercept_norm_le_sum S j) (Nat.cast_nonneg _)
  calc
    ‖∑ j : Fin S.left.count, (S.left.intercept j : ℂ) *
        (μ (Fin.castAdd S.right.count j) : ℂ)‖ ≤
        ∑ j : Fin S.left.count, ‖(S.left.intercept j : ℂ) *
          (μ (Fin.castAdd S.right.count j) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin S.left.count,
          (∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖) *
            (μ (Fin.castAdd S.right.count j) : ℝ) := hsum
    _ = (∑ i : Fin S.left.count, ‖(S.left.intercept i : ℂ)‖) *
          ∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ) := by
        rw [← Finset.mul_sum]

/-- The right charge grows at most linearly with the right degree. -/
private theorem mixedRightCost_norm_le_degree (S : MixedSpec) (μ : MixedFastIndex S) :
    ‖(mixedRightCost S false μ : ℂ)‖ ≤
      (∑ j : Fin S.right.count, ‖(S.right.intercept j : ℂ)‖) *
        (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) := by
  unfold mixedRightCost
  push_cast
  have hsum : ∑ j : Fin S.right.count,
      ‖(S.right.intercept j : ℂ) * (μ (Fin.natAdd S.left.count j) : ℂ)‖ ≤
      ∑ j : Fin S.right.count,
        (∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖) *
          (μ (Fin.natAdd S.left.count j) : ℝ) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (right_intercept_norm_le_sum S j) (Nat.cast_nonneg _)
  calc
    ‖∑ j : Fin S.right.count, (S.right.intercept j : ℂ) *
        (μ (Fin.natAdd S.left.count j) : ℂ)‖ ≤
        ∑ j : Fin S.right.count, ‖(S.right.intercept j : ℂ) *
          (μ (Fin.natAdd S.left.count j) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin S.right.count,
          (∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖) *
            (μ (Fin.natAdd S.left.count j) : ℝ) := hsum
    _ = (∑ i : Fin S.right.count, ‖(S.right.intercept i : ℂ)‖) *
          ∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ) := by
        rw [← Finset.mul_sum]

/-- The chart imbalance grows at most linearly with the additive degree. -/
private theorem mixedChartImbalance_norm_le_degree (S : MixedSpec) (μ : MixedFastIndex S) :
    ‖(mixedChartImbalance S μ : ℂ)‖ ≤
      ((∑ j : Fin S.left.count, ‖(S.left.intercept j : ℂ)‖) +
          ∑ j : Fin S.right.count, ‖(S.right.intercept j : ℂ)‖) *
        (additiveFastDegree μ : ℝ) := by
  rw [mixedChartImbalance, mixedChartLeftCharge, mixedChartRightCharge]
  push_cast
  set AL : ℝ := ∑ j : Fin S.left.count, ‖(S.left.intercept j : ℂ)‖
  set AR : ℝ := ∑ j : Fin S.right.count, ‖(S.right.intercept j : ℂ)‖
  set DL : ℝ := ∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)
  set DR : ℝ := ∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)
  have hAL : 0 ≤ AL := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hAR : 0 ≤ AR := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hDL : 0 ≤ DL := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hDR : 0 ≤ DR := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hdeg : (additiveFastDegree μ : ℝ) = DL + DR := by
    unfold additiveFastDegree DL DR
    rw [Fin.sum_univ_add]
    push_cast
    rfl
  calc
    ‖(mixedRightCost S false μ : ℂ) - (mixedLeftCost S false μ : ℂ)‖ ≤
        ‖(mixedRightCost S false μ : ℂ)‖ + ‖(mixedLeftCost S false μ : ℂ)‖ :=
          norm_sub_le _ _
    _ ≤ AR * DR + AL * DL :=
          add_le_add (mixedRightCost_norm_le_degree S μ) (mixedLeftCost_norm_le_degree S μ)
    _ ≤ (AL + AR) * (DL + DR) := by nlinarith
    _ = (AL + AR) * (additiveFastDegree μ : ℝ) := by
          rw [← hdeg]

/-- On the disk `‖h‖ Λ (degree + 1) < 1/2` the divisor `1 + Δ h` stays at least `1/2` from zero.
`Λ` is the sum of the intercept moduli. -/
private theorem inverseSlope_divisor_norm_ge (S : MixedSpec) (μ : MixedFastIndex S) {h : ℂ}
    (hh : ‖h‖ * (((∑ j : Fin S.left.count, ‖(S.left.intercept j : ℂ)‖) +
        ∑ j : Fin S.right.count, ‖(S.right.intercept j : ℂ)‖) *
      ((additiveFastDegree μ : ℝ) + 1)) < 1 / 2) :
    1 / 2 ≤ ‖1 + (mixedChartImbalance S μ : ℂ) * h‖ := by
  set Λ : ℝ := (∑ j : Fin S.left.count, ‖(S.left.intercept j : ℂ)‖) +
    ∑ j : Fin S.right.count, ‖(S.right.intercept j : ℂ)‖
  set d : ℂ := (mixedChartImbalance S μ : ℂ)
  have hΛ : 0 ≤ Λ := by
    refine add_nonneg ?_ ?_
    · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hdeg : 0 ≤ (additiveFastDegree μ : ℝ) := Nat.cast_nonneg _
  have hΔ : ‖d * h‖ ≤ Λ * (additiveFastDegree μ : ℝ) * ‖h‖ := by
    rw [norm_mul]
    have himb := mixedChartImbalance_norm_le_degree S μ
    have : ‖d‖ ≤ Λ * (additiveFastDegree μ : ℝ) := by simpa [d, Λ] using himb
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hΔ' : ‖d * h‖ < 1 / 2 := by
    have hle : Λ * (additiveFastDegree μ : ℝ) * ‖h‖ ≤
        ‖h‖ * (Λ * ((additiveFastDegree μ : ℝ) + 1)) := by
      calc
        Λ * (additiveFastDegree μ : ℝ) * ‖h‖ = ‖h‖ * (Λ * (additiveFastDegree μ : ℝ)) := by ring
        _ ≤ ‖h‖ * (Λ * ((additiveFastDegree μ : ℝ) + 1)) := by
            gcongr
            nlinarith
    have hhyp : ‖h‖ * (Λ * ((additiveFastDegree μ : ℝ) + 1)) < 1 / 2 := by
      simpa [Λ, mul_assoc] using hh
    exact lt_of_le_of_lt hΔ (lt_of_le_of_lt hle hhyp)
  have hsub := norm_sub_norm_le (1 : ℂ) (-(d * h))
  rw [norm_one, norm_neg, sub_neg_eq_add] at hsub
  linarith

/-- On that disk the inverse-slope factor is at most twice `‖h‖`. -/
private theorem inverseSlope_factor_norm_le (S : MixedSpec) (μ : MixedFastIndex S) {h : ℂ}
    (hh : ‖h‖ * (((∑ j : Fin S.left.count, ‖(S.left.intercept j : ℂ)‖) +
        ∑ j : Fin S.right.count, ‖(S.right.intercept j : ℂ)‖) *
      ((additiveFastDegree μ : ℝ) + 1)) < 1 / 2) :
    ‖h / (1 + (mixedChartImbalance S μ : ℂ) * h)‖ ≤ 2 * ‖h‖ := by
  have hden := inverseSlope_divisor_norm_ge S μ hh
  rw [norm_div]
  calc
    ‖h‖ / ‖1 + (mixedChartImbalance S μ : ℂ) * h‖ ≤ ‖h‖ / (1 / 2) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden
    _ = 2 * ‖h‖ := by ring

/-- Radius of a disk about inverse slope zero on which every divisor of additive degree at most
`D` stays at least `1/2` from zero. -/
private def inverseSlopeDiskRadius (S : MixedSpec) (D : ℕ) : ℝ :=
  1 / (2 * (((∑ j : Fin S.left.count, ‖(S.left.intercept j : ℂ)‖) +
      ∑ j : Fin S.right.count, ‖(S.right.intercept j : ℂ)‖) * ((D : ℝ) + 1) + 1))

private theorem inverseSlopeDiskRadius_pos (S : MixedSpec) (D : ℕ) :
    0 < inverseSlopeDiskRadius S D := by
  unfold inverseSlopeDiskRadius
  positivity

private theorem inverseSlope_disk_factor (S : MixedSpec) {D : ℕ} {μ : MixedFastIndex S}
    (hμ : additiveFastDegree μ ≤ D) {h : ℂ}
    (hh : h ∈ Metric.ball (0 : ℂ) (inverseSlopeDiskRadius S D)) :
    ‖h‖ * (((∑ j : Fin S.left.count, ‖(S.left.intercept j : ℂ)‖) +
        ∑ j : Fin S.right.count, ‖(S.right.intercept j : ℂ)‖) *
      ((additiveFastDegree μ : ℝ) + 1)) < 1 / 2 := by
  rw [Metric.mem_ball, dist_zero_right] at hh
  set Λ : ℝ := (∑ j : Fin S.left.count, ‖(S.left.intercept j : ℂ)‖) +
    ∑ j : Fin S.right.count, ‖(S.right.intercept j : ℂ)‖
  have hΛ : 0 ≤ Λ := by
    refine add_nonneg ?_ ?_
    · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hmul : (0 : ℝ) < Λ * ((D : ℝ) + 1) + 1 := by
    have : 0 ≤ Λ * ((D : ℝ) + 1) := by
      have hD : 0 ≤ (D : ℝ) + 1 := by positivity
      exact mul_nonneg hΛ hD
    linarith
  have hr : inverseSlopeDiskRadius S D * (Λ * ((D : ℝ) + 1) + 1) = 1 / 2 := by
    unfold inverseSlopeDiskRadius
    unfold Λ
    field_simp [hmul.ne']
  have hDlt : ‖h‖ * (Λ * ((D : ℝ) + 1)) < 1 / 2 := by
    have hlt : ‖h‖ * (Λ * ((D : ℝ) + 1) + 1) <
        inverseSlopeDiskRadius S D * (Λ * ((D : ℝ) + 1) + 1) :=
      mul_lt_mul_of_pos_right hh hmul
    rw [hr] at hlt
    refine lt_of_le_of_lt ?_ hlt
    gcongr
    linarith
  have hdeg : (additiveFastDegree μ : ℝ) + 1 ≤ (D : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hμ 1
  have hmain : ‖h‖ * (Λ * ((additiveFastDegree μ : ℝ) + 1)) < 1 / 2 := by
    calc
      ‖h‖ * (Λ * ((additiveFastDegree μ : ℝ) + 1)) ≤ ‖h‖ * (Λ * ((D : ℝ) + 1)) := by
        gcongr
      _ < 1 / 2 := hDlt
  simpa [Λ, mul_assoc] using hmain

/-- Every inverse-slope iterate of degree at most `D` is analytic on the imbalance disk. -/
private theorem inverseSlopeGraphIter_analyticOn_disk (S : MixedSpec)
    (η : ComplexSpace S.ordinaryDimension) (D : ℕ) :
    ∀ n (μ : MixedFastIndex S), additiveFastDegree μ ≤ D →
      AnalyticOnNhd ℂ (fun h => inverseSlopeGraphIter S η n h μ)
        (Metric.ball (0 : ℂ) (inverseSlopeDiskRadius S D)) := by
  intro n
  induction n with
  | zero =>
      intro μ _
      simpa [inverseSlopeGraphIter] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) _)
  | succ n ih =>
      intro μ hμ
      by_cases hμ0 : μ = 0
      · subst μ
        simpa [inverseSlopeGraphIter, inverseSlopeGraphStep] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) _)
      · let U := Metric.ball (0 : ℂ) (inverseSlopeDiskRadius S D)
        let φ : ℂ → MixedFastIndex S → ℂ := fun h ν =>
          if additiveFastDegree ν ≤ D then inverseSlopeGraphIter S η n h ν else 0
        have hφ : ∀ ν, AnalyticOnNhd ℂ (fun h => φ h ν) U := by
          intro ν
          by_cases hν : additiveFastDegree ν ≤ D
          · simpa [φ, if_pos hν] using ih ν hν
          · simpa [φ, if_neg hν] using
              (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) U)
        have hcomp := analyticOnNhd_fastStateComposition S η μ φ hφ
        have hne : ∀ z ∈ U, 1 + (mixedChartImbalance S μ : ℂ) * z ≠ 0 := by
          intro z hz
          have hnorm := inverseSlope_divisor_norm_ge S μ (inverseSlope_disk_factor S hμ hz)
          exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hnorm)
        have hfactor : AnalyticOnNhd ℂ
            (fun z : ℂ => z / (1 + (mixedChartImbalance S μ : ℂ) * z)) U :=
          AnalyticOnNhd.div analyticOnNhd_id
            (analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)) hne
        have hanal : AnalyticOnNhd ℂ (fun z =>
            mixedStateComposition S (fastField S η) (φ z) μ *
              (z / (1 + (mixedChartImbalance S μ : ℂ) * z))) U :=
          hcomp.mul hfactor
        simp only [inverseSlopeGraphIter, inverseSlopeGraphStep, ite_eq_right hμ0]
        refine hanal.congr Metric.isOpen_ball ?_
        intro z _
        have hcompμ : mixedStateComposition S (fastField S η) (φ z) μ =
            mixedStateComposition S (fastField S η) (inverseSlopeGraphIter S η n z) μ := by
          apply mixedStateComposition_congr_le
          intro ν hν
          have hνD : additiveFastDegree ν ≤ D := le_trans hν hμ
          simp only [φ, if_pos hνD]
        change mixedStateComposition S (fastField S η) (φ z) μ *
            (z / (1 + (mixedChartImbalance S μ : ℂ) * z)) =
          mixedStateComposition S (fastField S η) (inverseSlopeGraphIter S η n z) μ *
            (z / (1 + (mixedChartImbalance S μ : ℂ) * z))
        exact congr_arg (fun t => t * (z / (1 + (mixedChartImbalance S μ : ℂ) * z))) hcompμ

/- Field rows are analytic in the state on the damped state disc, and their
Taylor coefficients obey a geometric Cauchy bound. The box sum is the
degree-uniform input to a bound on `mixedStateComposition`. -/

private theorem mixedAppendSliceContinuous (n p : ℕ) (η : ComplexSpace p) :
    Continuous (fun x : ComplexSpace n => Fin.append x η) := by
  let L : ComplexSpace n →L[ℂ] ComplexSpace (n + p) :=
    ContinuousLinearMap.pi (Fin.addCases
      (fun i => (ContinuousLinearMap.proj i : ComplexSpace n →L[ℂ] ℂ))
      (fun _ => 0))
  have happend (x : ComplexSpace n) : Fin.append x η = L x + Fin.append 0 η := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [Fin.append_left, Fin.append_right, L]
  have heq : (fun x : ComplexSpace n => Fin.append x η) =
      fun x => L x + Fin.append 0 η := funext happend
  rw [heq]
  exact L.continuous.add continuous_const

private theorem mixedAppendSliceAnalytic (n p : ℕ) (η : ComplexSpace p) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace n => Fin.append x η) Set.univ := by
  intro x _
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [Fin.append_left]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) a).analyticAt x
  · simp only [Fin.append_right]
    exact analyticAt_const

private theorem mixedFderivAppendFixed {n p : ℕ}
    {f : ComplexSpace (n + p) → ℂ} (η : ComplexSpace p) (x : ComplexSpace n)
    (i : Fin n) (hf : DifferentiableAt ℂ f (Fin.append x η)) :
    fderiv ℂ (fun y => f (Fin.append y η)) x (Pi.single i (1 : ℂ)) =
      fderiv ℂ f (Fin.append x η) (Pi.single (Fin.castAdd p i) 1) := by
  let L : ComplexSpace n →L[ℂ] ComplexSpace (n + p) :=
    ContinuousLinearMap.pi (Fin.addCases
      (fun j => (ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ))
      (fun _ => 0))
  have happend (y : ComplexSpace n) : Fin.append y η = L y + Fin.append 0 η := by
    ext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
      simp [Fin.append_left, Fin.append_right, L]
  have hmap : HasFDerivAt (fun y : ComplexSpace n => Fin.append y η) L x := by
    have heq : (fun y : ComplexSpace n => Fin.append y η) =
        fun y => L y + Fin.append 0 η := funext happend
    rw [heq]
    exact L.hasFDerivAt.add_const (Fin.append 0 η)
  have hcomp := hf.hasFDerivAt.comp x hmap
  rw [show (fun y => f (Fin.append y η)) = f ∘ (fun y => Fin.append y η) from rfl,
    hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hsingle : L (Pi.single i (1 : ℂ)) = Pi.single (Fin.castAdd p i) 1 := by
    ext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · by_cases hik : k = i
      · subst k
        simp [L, Fin.append_left]
      · have hne : Fin.castAdd p k ≠ Fin.castAdd p i :=
          fun heq => hik (Fin.castAdd_inj.mp heq)
        simp [L, Fin.append_left, hik, hne]
    · have hne : Fin.natAdd n k ≠ Fin.castAdd p i := by
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv
        omega
      simp [L, Fin.append_right, hne]
  rw [hsingle]

private theorem mixedComplexProfileJetAnalytic {n : ℕ} {U : Set (ComplexSpace n)}
    {f : ComplexSpace n → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ word : List (Fin n), AnalyticOnNhd ℂ (complexProfileJet word f) U := by
  intro word
  induction word with
  | nil => exact hf
  | cons i word ih =>
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ (complexProfileJet word f)) U := ih.fderiv
      exact (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))).comp_analyticOnNhd hderiv

private theorem mixedComplexProfileJetAppendSlice {n p : ℕ}
    {f : ComplexSpace (n + p) → ℂ} {U : Set (ComplexSpace (n + p))}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (η : ComplexSpace p) :
    ∀ (word : List (Fin n)) (x : ComplexSpace n), Fin.append x η ∈ U →
      complexProfileJet word (fun y => f (Fin.append y η)) x =
        complexProfileJet (word.map (Fin.castAdd p)) f (Fin.append x η) := by
  intro word
  induction word with
  | nil => intro x hx; rfl
  | cons i word ih =>
      intro x hx
      let V : Set (ComplexSpace n) := {y | Fin.append y η ∈ U}
      have hV : IsOpen V := hU.preimage (mixedAppendSliceContinuous n p η)
      have htail : AnalyticOnNhd ℂ
          (complexProfileJet (word.map (Fin.castAdd p)) f) U :=
        mixedComplexProfileJetAnalytic hf (word.map (Fin.castAdd p))
      have hev : complexProfileJet word (fun y => f (Fin.append y η)) =ᶠ[𝓝 x]
          fun y => complexProfileJet (word.map (Fin.castAdd p)) f (Fin.append y η) := by
        filter_upwards [hV.mem_nhds hx] with y hy
        exact ih y hy
      change fderiv ℂ (complexProfileJet word (fun y => f (Fin.append y η))) x
          (Pi.single i (1 : ℂ)) =
        fderiv ℂ (complexProfileJet (word.map (Fin.castAdd p)) f)
          (Fin.append x η) (Pi.single (Fin.castAdd p i) (1 : ℂ))
      rw [hev.fderiv_eq]
      exact mixedFderivAppendFixed η x i
        ((htail (Fin.append x η) hx).differentiableAt)

private theorem mixedAppendZeroRight (n : ℕ) (x : ComplexSpace n) :
    Fin.append x (0 : ComplexSpace 0) = x := by
  have h0 : (0 : ComplexSpace 0) = Fin.elim0 := Subsingleton.elim _ _
  rw [h0, Fin.append_elim0]
  funext i
  simp

private theorem mixedProfileTaylorCoefficientZero {n : ℕ} (μ : Fin n → ℕ)
    (f : ComplexSpace n → ℂ) :
    profileTaylorCoefficient (p := 0) μ f 0 =
      complexProfileJet ((List.finRange n).flatMap fun i => List.replicate (μ i) i) f 0 /
        ∏ i : Fin n, ((μ i).factorial : ℂ) := by
  unfold profileTaylorCoefficient
  have hslice : (fun x : ComplexSpace n => f (Fin.append x (0 : ComplexSpace 0))) = f := by
    funext x
    rw [mixedAppendZeroRight n x]
  rw [hslice]

private theorem mixedFastCoordinatesAppend {l r : ℕ} (x : ComplexSpace (l + r)) :
    Fin.append (fun i : Fin l => x (Fin.castAdd r i))
      (fun i : Fin r => x (Fin.natAdd l i)) = x := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]

private theorem mixedFastZeroAppend {l r : ℕ} :
    Fin.append (0 : ComplexSpace l) (0 : ComplexSpace r) =
      (0 : ComplexSpace (l + r)) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]

/-- In the damped model every field row is analytic in the state on the state disc. -/
private theorem stageClose_mixedChartField_state_analytic (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) (κ : MixedFastIndex S) :
    AnalyticOnNhd ℂ (mixedChartField S η κ) (Metric.ball 0 S.stateRadius) := by
  let n := S.left.count + S.right.count
  let word := (List.finRange n).flatMap fun i => List.replicate (κ i) i
  let fullWord := word.map (Fin.castAdd 1)
  let denominator := ∏ i : Fin n, ((κ i).factorial : ℂ)
  let slice : ComplexSpace (n + 1) → ℂ := fun y => S.field.value (Fin.append y η)
  let U : Set (ComplexSpace (n + 1)) := {y | Fin.append y η ∈ S.field.domain}
  let statePoint : ℂ → ComplexSpace (n + 1) :=
    fun v => Fin.append (0 : ComplexSpace n) (fun _ : Fin 1 => v)
  let profileSlice : ℂ → ComplexSpace n → ℂ := fun v E =>
    S.field.value (Fin.append (Fin.append
      (Fin.append (fun i => E (Fin.castAdd S.right.count i))
        (fun i => E (Fin.natAdd S.left.count i)))
      (fun _ : Fin 1 => v)) η)
  have hUopen : IsOpen U := by
    exact S.field.domain_open.preimage
      (mixedAppendSliceContinuous (n + 1) S.ordinaryDimension η)
  have hsliceAnalytic : AnalyticOnNhd ℂ slice U := by
    exact S.field.analytic.comp
      ((mixedAppendSliceAnalytic (n + 1) S.ordinaryDimension η).mono (Set.subset_univ _))
      (by intro y hy; exact hy)
  have hjetAnalytic : AnalyticOnNhd ℂ (complexProfileJet fullWord slice) U :=
    mixedComplexProfileJetAnalytic hsliceAnalytic fullWord
  have hstatePointAnalytic : AnalyticOnNhd ℂ statePoint (Metric.ball 0 S.stateRadius) := by
    intro v hv
    refine AnalyticAt.pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact analyticAt_const
    · simp only [Fin.append_right]
      exact analyticAt_id
  have hstatePointMem : ∀ v ∈ Metric.ball (0 : ℂ) S.stateRadius, statePoint v ∈ U := by
    intro v hv
    have hv' : ‖v - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      have hc : S.stateCenter = 0 := S.damped_center h
      simpa [hc, Metric.mem_ball, dist_eq_norm] using hv
    have hroom := S.larger_room (0 : ComplexSpace S.left.count)
      (0 : ComplexSpace S.right.count) v η
      (by simpa using S.profileRadius_positive)
      (by simpa using S.profileRadius_positive) hv' hη
    have hzero := mixedFastZeroAppend (l := S.left.count) (r := S.right.count)
    have hpoint : Fin.append (Fin.append (Fin.append (0 : ComplexSpace S.left.count)
        (0 : ComplexSpace S.right.count)) (fun _ : Fin 1 => v)) η =
      Fin.append (statePoint v) η := by
      rw [hzero]
    change Fin.append (statePoint v) η ∈ S.field.domain
    rw [← hpoint]
    exact hroom
  have hcomposed : AnalyticOnNhd ℂ
      (fun v => complexProfileJet fullWord slice (statePoint v))
      (Metric.ball 0 S.stateRadius) := hjetAnalytic.comp hstatePointAnalytic hstatePointMem
  have hresult : AnalyticOnNhd ℂ
      (fun v => complexProfileJet fullWord slice (statePoint v) / denominator)
      (Metric.ball 0 S.stateRadius) := hcomposed.div_const (c := denominator)
  apply hresult.congr Metric.isOpen_ball
  intro v hv
  have hjet := mixedComplexProfileJetAppendSlice hUopen hsliceAnalytic
      (fun _ : Fin 1 => v) word (0 : ComplexSpace n) (hstatePointMem v hv)
  have hprofileSlice : profileSlice v =
      (fun E : ComplexSpace n => slice (Fin.append E (fun _ : Fin 1 => v))) := by
    funext E
    dsimp [profileSlice, slice]
    rw [mixedFastCoordinatesAppend E]
  have hcoeff : mixedChartField S η κ v =
      complexProfileJet fullWord slice (statePoint v) / denominator := by
    change profileTaylorCoefficient (p := 0) κ (profileSlice v) 0 = _
    rw [mixedProfileTaylorCoefficientZero]
    rw [hprofileSlice]
    simpa [word, fullWord, denominator, statePoint] using
      congrArg (fun z : ℂ => z / denominator) hjet
  exact hcoeff.symm

/-- The field argument with fast variables `X`, state `v` and parameter `η`. -/
private def chartArgument (S : MixedSpec) (η : ComplexSpace S.ordinaryDimension) (v : ℂ)
    (X : ComplexSpace (S.left.count + S.right.count)) :
    ComplexSpace (S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append (fun i => X (Fin.castAdd S.right.count i))
    (fun i => X (Fin.natAdd S.left.count i))) (fun _ : Fin 1 => v)) η

private theorem chartArgument_analyticAt (S : MixedSpec) (η : ComplexSpace S.ordinaryDimension)
    (v : ℂ) (X₀ : ComplexSpace (S.left.count + S.right.count)) :
    AnalyticAt ℂ (chartArgument S η v) X₀ := by
  apply AnalyticAt.pi
  intro i
  let n := S.left.count + S.right.count
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
      · have hcoord : AnalyticAt ℂ (fun X : ComplexSpace n => X (Fin.castAdd S.right.count l)) X₀ :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ)
            (Fin.castAdd S.right.count l)).analyticAt X₀
        simpa [chartArgument, Fin.append_left, Fin.append_right] using hcoord
      · have hcoord : AnalyticAt ℂ (fun X : ComplexSpace n => X (Fin.natAdd S.left.count l)) X₀ :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ)
            (Fin.natAdd S.left.count l)).analyticAt X₀
        simpa [chartArgument, Fin.append_left, Fin.append_right] using hcoord
    · simpa [chartArgument, Fin.append_left, Fin.append_right] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ComplexSpace n => v) X₀)
  · simpa [chartArgument, Fin.append_right] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ComplexSpace n => η j) X₀)

/-- Cauchy bound for the fast Taylor coefficients of the field at a fixed state.
Source: `08-mixed.tex:794–799`. -/
private theorem stageClose_mixedChartField_norm_le (S : MixedSpec) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) {v : ℂ}
    (hv : ‖v - (S.stateCenter : ℂ)‖ < S.stateRadius) (κ : MixedFastIndex S) :
    ‖mixedChartField S η κ v‖ ≤ S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree κ := by
  set s := S.left.count + S.right.count with hs
  have hR := S.profileRadius_positive
  let r : Fin s → ℝ := fun _ => S.profileRadius / 2
  have hr : ∀ i, 0 < r i := fun _ => by positivity
  let U : Set (ComplexSpace s) := chartArgument S η v ⁻¹' S.field.domain
  have hU : ∀ X : ComplexSpace s, (∀ i, ‖X i - (0 : ComplexSpace s) i‖ ≤ r i) → X ∈ U := by
    intro X hX
    have hX' : ∀ i, ‖X i‖ ≤ S.profileRadius / 2 := fun i => by simpa [r] using hX i
    have hleft : ‖fun i : Fin S.left.count => X (Fin.castAdd S.right.count i)‖ <
        S.profileRadius :=
      lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => hX' _)
        (half_lt_self hR)
    have hright : ‖fun i : Fin S.right.count => X (Fin.natAdd S.left.count i)‖ <
        S.profileRadius :=
      lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => hX' _)
        (half_lt_self hR)
    exact S.larger_room _ _ _ _ hleft hright hv hη
  have hf : AnalyticOnNhd ℂ (fun X => S.field.value (chartArgument S η v X)) U :=
    S.field.analytic.comp (fun X _ => chartArgument_analyticAt S η v X) (fun X hX => hX)
  have hM : ∀ X : ComplexSpace s, (∀ i, ‖X i - (0 : ComplexSpace s) i‖ ≤ r i) →
      ‖S.field.value (chartArgument S η v X)‖ ≤ S.field.bound :=
    fun X hX => S.field.bounded _ (hU X hX)
  have hmain := norm_complexProfileJet_div_factorial_le hf hr hU hM κ
  have hprod : ∏ i : Fin s, (r i)⁻¹ ^ κ i = (2 / S.profileRadius) ^ additiveFastDegree κ := by
    simp only [r, inv_div]
    rw [Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod] at hmain
  have hzero0 : (0 : ComplexSpace 0) = Fin.elim0 := Subsingleton.elim _ _
  change ‖profileTaylorCoefficient (p := 0) κ
    (fun X => S.field.value (chartArgument S η v X)) 0‖ ≤ _
  rw [profileTaylorCoefficient]
  simp only [hzero0, Fin.append_elim0]
  exact hmain

/-- Cauchy bound for the state Taylor coefficients of the reduced field at zero.
Source: `08-mixed.tex:794–799`. -/
private theorem stageClose_fastTaylor_norm_le (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) (κ : MixedFastIndex S)
    (j : ℕ) :
    ‖fastTaylor S η κ j‖ ≤ S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree κ *
      (2 / S.stateRadius) ^ j := by
  have hB := S.field.bound_positive
  have hR := S.profileRadius_positive
  have hRs := S.stateRadius_positive
  by_cases hκ : κ = 0
  · have hz : fastField S η κ = fun _ => 0 := by simp [fastField, hκ]
    rw [fastTaylor, hz]
    have h0 : iteratedDeriv j (fun _ : ℂ => (0 : ℂ)) 0 = 0 := by
      cases j with
      | zero => simp
      | succ j => simp [iteratedDeriv_const]
    rw [h0, zero_div, norm_zero]
    positivity
  have hfield : fastField S η κ = mixedChartField S η κ := by simp [fastField, hκ]
  rw [fastTaylor, hfield, norm_div]
  have hcenter : (S.stateCenter : ℂ) = 0 := by rw [S.damped_center h]; simp
  set C := S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree κ with hC
  have hr : 0 < S.stateRadius / 2 := by positivity
  have han := stageClose_mixedChartField_state_analytic S h hη κ
  have hdiff : DifferentiableOn ℂ (mixedChartField S η κ)
      (closure (Metric.ball (0 : ℂ) (S.stateRadius / 2))) := by
    rw [closure_ball _ hr.ne']
    intro z hz
    refine (han z ?_).differentiableAt.differentiableWithinAt
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) (S.stateRadius / 2),
      ‖mixedChartField S η κ z‖ ≤ C := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    apply stageClose_mixedChartField_norm_le S hη
    rw [hcenter, sub_zero, hz]
    linarith
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
    hdiff.diffContOnCl hsphere
  have hfac : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [Complex.norm_natCast, div_le_iff₀ hfac]
  calc
    _ ≤ (j.factorial : ℝ) * C / (S.stateRadius / 2) ^ j := hcauchy
    _ = C * (2 / S.stateRadius) ^ j * (j.factorial : ℝ) := by
      rw [div_pow, div_pow]
      field_simp


/-- A partial geometric series of ratio `r < 1` is at most `(1 - r)⁻¹`. -/
private theorem partial_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i ≤ (1 - r)⁻¹ := by
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  have hne : 1 - r ≠ 0 := hden.ne'
  have hsum : ∀ n, ∑ i ∈ Finset.range n, r ^ i = (1 - r ^ n) / (1 - r) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        field_simp [hne]
        ring
  rw [hsum n]
  have hnum : 1 - r ^ n ≤ 1 := by
    linarith [pow_nonneg hr0 n]
  calc
    (1 - r ^ n) / (1 - r) ≤ 1 / (1 - r) :=
      div_le_div_of_nonneg_right hnum hden.le
    _ = (1 - r)⁻¹ := by rw [one_div]

/-- One reduced-field coefficient, weighted by the profile radius, is at most the geometric term. -/
private theorem fastTaylor_weighted_le (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    (κ : MixedFastIndex S) (j : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    ‖fastTaylor S η κ j‖ * w ^ additiveFastDegree κ ≤
      S.field.bound * (2 / S.stateRadius) ^ j *
        (w * (2 / S.profileRadius)) ^ additiveFastDegree κ := by
  have hT := stageClose_fastTaylor_norm_le S h hη κ j
  refine le_trans (mul_le_mul_of_nonneg_right hT (pow_nonneg hw _)) ?_
  apply le_of_eq
  ring

/-- A coordinate box of a geometric weight is at most the infinite product `(1 - r)⁻¹ ^ n`. -/
private theorem geom_coord_sum_le {n D : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ μ : Fin n → Fin (D + 1), ∏ i, r ^ (μ i).val ≤ (1 - r)⁻¹ ^ n := by
  have hsplit :=
    (Fintype.prod_sum (fun (_i : Fin n) (k : Fin (D + 1)) => r ^ k.val)).symm
  refine le_trans (le_of_eq hsplit) ?_
  have hgeom : ∑ k : Fin (D + 1), r ^ k.val ≤ (1 - r)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range]
    exact partial_geom_sum_le hr0 hr1 (D + 1)
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hr0 _)
    (fun _ _ => hgeom)) ?_
  apply le_of_eq
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Sum of one state degree of the reduced field over a coordinate box. Each coordinate runs only up to `D`, and the bound is a product of geometric series, independent of `D`. -/
private theorem fastTaylor_boxSum_le (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) (j D : ℕ) {w : ℝ}
    (hw : 0 ≤ w) (hrw : w * (2 / S.profileRadius) < 1) :
    ∑ μ : Fin (S.left.count + S.right.count) → Fin (D + 1),
        ‖fastTaylor S η (fun i => (μ i).val) j‖ *
          w ^ additiveFastDegree (fun i => (μ i).val) ≤
      S.field.bound * (2 / S.stateRadius) ^ j *
        (1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count) := by
  let n := S.left.count + S.right.count
  let r : ℝ := w * (2 / S.profileRadius)
  let coeff : ℝ := S.field.bound * (2 / S.stateRadius) ^ j
  have hr0 : 0 ≤ r := by
    unfold r
    exact mul_nonneg hw (div_nonneg (by norm_num) S.profileRadius_positive.le)
  have hr1 : r < 1 := by
    simpa [r] using hrw
  have hcoeff : 0 ≤ coeff := by
    unfold coeff
    exact mul_nonneg S.field.bound_positive.le
      (pow_nonneg (div_nonneg (by norm_num) S.stateRadius_positive.le) _)
  have hpow : ∀ μ : Fin n → Fin (D + 1),
      r ^ additiveFastDegree (fun i => (μ i).val) = ∏ i, r ^ (μ i).val := by
    intro μ
    rw [show additiveFastDegree (fun i => (μ i).val) = ∑ i, (μ i).val by
      unfold additiveFastDegree; rfl]
    exact (Finset.prod_pow_eq_pow_sum Finset.univ (fun i => (μ i).val) r).symm
  have hterm : ∀ μ : Fin n → Fin (D + 1),
      ‖fastTaylor S η (fun i => (μ i).val) j‖ *
          w ^ additiveFastDegree (fun i => (μ i).val) ≤
        coeff * ∏ i, r ^ (μ i).val := by
    intro μ
    rw [← hpow μ]
    simpa [coeff, r] using fastTaylor_weighted_le S h hη (fun i => (μ i).val) j hw
  refine le_trans (Finset.sum_le_sum fun μ _ => hterm μ) ?_
  have hmul :=
    (Finset.mul_sum (Finset.univ : Finset (Fin n → Fin (D + 1)))
      (fun μ => ∏ i, r ^ (μ i).val) coeff).symm
  refine le_trans (le_of_eq hmul) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (geom_coord_sum_le hr0 hr1) hcoeff) ?_
  unfold coeff r n
  rfl

/-- The reduced field vanishes at the zero fast index. -/
private theorem fastTaylor_zero_index (S : MixedSpec) (η : ComplexSpace S.ordinaryDimension)
    (j : ℕ) : fastTaylor S η (0 : MixedFastIndex S) j = 0 := by
  have hz : fastField S η (0 : MixedFastIndex S) = fun _ => 0 := by simp [fastField]
  rw [fastTaylor, hz]
  cases j with
  | zero => simp
  | succ j => simp [iteratedDeriv_const]

/-- The box sum of one state degree, with the zero multi-index removed from the geometric product.
The reduced field vanishes there, so the constant `1` in `(1 - r)⁻¹ ^ n` drops out. -/
private theorem fastTaylor_boxSum_sub_le (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) (j D : ℕ) {w : ℝ}
    (hw : 0 ≤ w) (hrw : w * (2 / S.profileRadius) < 1) :
    ∑ μ : Fin (S.left.count + S.right.count) → Fin (D + 1),
        ‖fastTaylor S η (fun i => (μ i).val) j‖ *
          w ^ additiveFastDegree (fun i => (μ i).val) ≤
      S.field.bound * (2 / S.stateRadius) ^ j *
        ((1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count) - 1) := by
  classical
  let n := S.left.count + S.right.count
  let r : ℝ := w * (2 / S.profileRadius)
  let coeff : ℝ := S.field.bound * (2 / S.stateRadius) ^ j
  let zeroμ : Fin n → Fin (D + 1) := fun _ => 0
  have hr0 : 0 ≤ r := by
    unfold r
    exact mul_nonneg hw (div_nonneg (by norm_num) S.profileRadius_positive.le)
  have hr1 : r < 1 := by
    simpa [r] using hrw
  have hcoeff : 0 ≤ coeff := by
    unfold coeff
    exact mul_nonneg S.field.bound_positive.le
      (pow_nonneg (div_nonneg (by norm_num) S.stateRadius_positive.le) _)
  have hpow : ∀ μ : Fin n → Fin (D + 1),
      r ^ additiveFastDegree (fun i => (μ i).val) = ∏ i, r ^ (μ i).val := by
    intro μ
    rw [show additiveFastDegree (fun i => (μ i).val) = ∑ i, (μ i).val by
      unfold additiveFastDegree; rfl]
    exact (Finset.prod_pow_eq_pow_sum Finset.univ (fun i => (μ i).val) r).symm
  have hterm : ∀ μ : Fin n → Fin (D + 1),
      ‖fastTaylor S η (fun i => (μ i).val) j‖ *
          w ^ additiveFastDegree (fun i => (μ i).val) ≤
        coeff * ∏ i, r ^ (μ i).val := by
    intro μ
    rw [← hpow μ]
    simpa [coeff, r] using fastTaylor_weighted_le S h hη (fun i => (μ i).val) j hw
  have hTz : fastTaylor S η (fun i => (zeroμ i).val) j = 0 := by
    have hκ : (fun i => (zeroμ i).val) = (0 : MixedFastIndex S) := by
      funext i
      simp [zeroμ]
    rw [hκ]
    exact fastTaylor_zero_index S η j
  have hprod0 : ∏ i, r ^ (zeroμ i).val = (1 : ℝ) := by
    apply Finset.prod_eq_one
    intro i _
    simp [zeroμ, pow_zero]
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Fin n → Fin (D + 1)))
    (fun μ => ∏ i, r ^ (μ i).val) (Finset.mem_univ zeroμ)
  rw [hprod0] at hsplit
  have hsum_all : ∑ μ : Fin n → Fin (D + 1), ∏ i, r ^ (μ i).val ≤ (1 - r)⁻¹ ^ n :=
    geom_coord_sum_le hr0 hr1
  have htail : ∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (D + 1))).erase zeroμ,
      ∏ i, r ^ (μ i).val ≤ (1 - r)⁻¹ ^ n - 1 := by
    linarith [hsplit, hsum_all]
  let term : (Fin n → Fin (D + 1)) → ℝ := fun μ =>
    ‖fastTaylor S η (fun i => (μ i).val) j‖ *
      w ^ additiveFastDegree (fun i => (μ i).val)
  have hterm0 : term zeroμ = 0 := by
    unfold term
    rw [hTz, norm_zero, zero_mul]
  have herase :=
    (Finset.sum_erase (Finset.univ : Finset (Fin n → Fin (D + 1)))
      (f := term) (a := zeroμ) hterm0).symm
  refine le_trans (le_of_eq herase) ?_
  refine le_trans (Finset.sum_le_sum fun μ _ => hterm μ) ?_
  have hmul :=
    (Finset.mul_sum ((Finset.univ : Finset (Fin n → Fin (D + 1))).erase zeroμ)
      (fun μ => ∏ i, r ^ (μ i).val) coeff).symm
  refine le_trans (le_of_eq hmul) ?_
  refine le_trans (mul_le_mul_of_nonneg_left htail hcoeff) ?_
  unfold coeff r n
  rfl

/-- A real finite total-degree polynomial with the given coefficients. -/
private def stageClose_realFastPolynomial {n : ℕ} (N : ℕ) (c : (Fin n → ℕ) → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N),
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
      (c (fun i => (μ i).val))

private theorem coeff_nonneg_of_majorant {σ : Type*} {p : MvPolynomial σ ℂ} {q : MvPolynomial σ ℝ}
    (h : ∀ a, ‖p.coeff a‖ ≤ q.coeff a) (a : σ →₀ ℕ) : 0 ≤ q.coeff a :=
  (norm_nonneg _).trans (h a)

private theorem coeff_nonneg_mul {σ : Type*} [DecidableEq σ] {p r : MvPolynomial σ ℝ}
    (hp : ∀ a, 0 ≤ p.coeff a) (hr : ∀ a, 0 ≤ r.coeff a) (a : σ →₀ ℕ) :
    0 ≤ (p * r).coeff a := by
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hr _)

private theorem coeff_nonneg_pow {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℝ}
    (hp : ∀ a, 0 ≤ p.coeff a) : ∀ (k : ℕ) (a : σ →₀ ℕ), 0 ≤ (p ^ k).coeff a := by
  intro k
  induction k with
  | zero =>
    intro a
    simp only [pow_zero, MvPolynomial.coeff_one]
    split <;> simp
  | succ k ih =>
    intro a
    simp only [pow_succ]
    exact coeff_nonneg_mul ih hp a

private theorem coeff_nonneg_prod {σ ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ ℝ)
    (hp : ∀ i ∈ s, ∀ a, 0 ≤ (p i).coeff a) : ∀ a, 0 ≤ (∏ i ∈ s, p i).coeff a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a
    simp only [Finset.prod_empty, MvPolynomial.coeff_one]
    split <;> simp
  | insert i s hi ih =>
    intro a
    simp only [Finset.prod_insert hi]
    exact coeff_nonneg_mul (hp i (Finset.mem_insert_self i s))
      (ih fun j hj => hp j (Finset.mem_insert_of_mem hj)) a

private theorem norm_coeff_mul_le {σ : Type*} [DecidableEq σ] {p r : MvPolynomial σ ℂ}
    {p' r' : MvPolynomial σ ℝ} (hp : ∀ a, ‖p.coeff a‖ ≤ p'.coeff a)
    (hr : ∀ a, ‖r.coeff a‖ ≤ r'.coeff a) (a : σ →₀ ℕ) :
    ‖(p * r).coeff a‖ ≤ (p' * r').coeff a := by
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine (norm_sum_le (Finset.HasAntidiagonal.antidiagonal a)
    (fun x => p.coeff x.1 * r.coeff x.2)).trans ?_
  refine Finset.sum_le_sum fun x _ => ?_
  calc ‖p.coeff x.1 * r.coeff x.2‖ = ‖p.coeff x.1‖ * ‖r.coeff x.2‖ := norm_mul _ _
    _ ≤ p'.coeff x.1 * ‖r.coeff x.2‖ :=
        mul_le_mul_of_nonneg_right (hp _) (norm_nonneg _)
    _ ≤ p'.coeff x.1 * r'.coeff x.2 :=
        mul_le_mul_of_nonneg_left (hr _) (coeff_nonneg_of_majorant hp _)

private theorem norm_coeff_pow_le {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℂ}
    {p' : MvPolynomial σ ℝ} (hp : ∀ a, ‖p.coeff a‖ ≤ p'.coeff a) :
    ∀ (k : ℕ) (a : σ →₀ ℕ), ‖(p ^ k).coeff a‖ ≤ (p' ^ k).coeff a := by
  intro k
  induction k with
  | zero =>
    intro a
    simp only [pow_zero, MvPolynomial.coeff_one]
    split <;> simp
  | succ k ih =>
    intro a
    simp only [pow_succ]
    exact norm_coeff_mul_le ih hp a

private theorem norm_coeff_prod_le {σ ι : Type*} [DecidableEq σ] (s : Finset ι)
    (p : ι → MvPolynomial σ ℂ) (p' : ι → MvPolynomial σ ℝ)
    (hp : ∀ i ∈ s, ∀ a, ‖(p i).coeff a‖ ≤ (p' i).coeff a) :
    ∀ a, ‖(∏ i ∈ s, p i).coeff a‖ ≤ (∏ i ∈ s, p' i).coeff a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a
    simp only [Finset.prod_empty, MvPolynomial.coeff_one]
    split <;> simp
  | insert i s hi ih =>
    intro a
    simp only [Finset.prod_insert hi]
    exact norm_coeff_mul_le (hp i (Finset.mem_insert_self i s))
      (ih fun j hj => hp j (Finset.mem_insert_of_mem hj)) a

private theorem coeff_eval₂Hom_eq_sum {σ τ R : Type*} [CommSemiring R] (G : σ → MvPolynomial τ R)
    (f : MvPolynomial σ R) (b : τ →₀ ℕ) :
    (MvPolynomial.eval₂Hom MvPolynomial.C G f).coeff b =
      ∑ u ∈ f.support, f.coeff u * (∏ i ∈ u.support, G i ^ u i).coeff b := by
  have h : MvPolynomial.eval₂Hom MvPolynomial.C G f
      = ∑ u ∈ f.support,
          MvPolynomial.eval₂Hom MvPolynomial.C G (MvPolynomial.monomial u (f.coeff u)) := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    exact map_sum _ _ _
  rw [h, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [MvPolynomial.eval₂Hom_monomial, MvPolynomial.coeff_C_mul, Finsupp.prod]

/-- A polynomial coefficient is at most the same coefficient of a coefficientwise majorant. -/
private theorem norm_coeff_eval₂Hom_le {σ τ : Type*} [DecidableEq τ] (G : σ → MvPolynomial τ ℂ)
    (G' : σ → MvPolynomial τ ℝ) (hG : ∀ i b, ‖(G i).coeff b‖ ≤ (G' i).coeff b)
    (f : MvPolynomial σ ℂ) (f' : MvPolynomial σ ℝ) (hf : ∀ u, ‖f.coeff u‖ ≤ f'.coeff u)
    (b : τ →₀ ℕ) :
    ‖(MvPolynomial.eval₂Hom MvPolynomial.C G f).coeff b‖ ≤
      (MvPolynomial.eval₂Hom MvPolynomial.C G' f').coeff b := by
  have hfnn : ∀ u, 0 ≤ f'.coeff u := fun u => coeff_nonneg_of_majorant hf u
  rw [coeff_eval₂Hom_eq_sum, coeff_eval₂Hom_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ u ∈ f.support, ‖f.coeff u * (∏ i ∈ u.support, G i ^ u i).coeff b‖
      = ∑ u ∈ f.support, ‖f.coeff u‖ * ‖(∏ i ∈ u.support, G i ^ u i).coeff b‖ :=
        Finset.sum_congr rfl fun u _ => norm_mul _ _
    _ ≤ ∑ u ∈ f.support, f'.coeff u * (∏ i ∈ u.support, G' i ^ u i).coeff b := by
        refine Finset.sum_le_sum fun u _ => ?_
        exact (mul_le_mul_of_nonneg_right (hf u) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (norm_coeff_prod_le u.support (fun i => G i ^ u i)
            (fun i => G' i ^ u i) (fun i _ => norm_coeff_pow_le (hG i) (u i)) b) (hfnn u))
    _ ≤ ∑ v ∈ f'.support, f'.coeff v * (∏ i ∈ v.support, G' i ^ v i).coeff b := by
        classical
        have hsub : f.support ⊆ f'.support := by
          intro u hu
          by_contra h'u
          have h1 : f.coeff u ≠ 0 := by
            simpa [MvPolynomial.mem_support_iff] using hu
          have h2 : f'.coeff u = 0 := by
            simpa [MvPolynomial.mem_support_iff] using h'u
          have h3 : 0 < f'.coeff u := (norm_pos_iff.2 h1).trans_le (hf u)
          rw [h2] at h3
          exact lt_irrefl 0 h3
        have hnn : ∀ v ∈ f'.support \ f.support,
            0 ≤ f'.coeff v * (∏ i ∈ v.support, G' i ^ v i).coeff b := by
          intro v _
          exact mul_nonneg (hfnn v)
            (coeff_nonneg_prod v.support (fun i => G' i ^ v i)
              (fun i _ => coeff_nonneg_pow (fun b => coeff_nonneg_of_majorant (hG i) b) (v i)) b)
        calc
          ∑ u ∈ f.support, f'.coeff u * (∏ i ∈ u.support, G' i ^ u i).coeff b ≤
              ∑ u ∈ f.support, f'.coeff u * (∏ i ∈ u.support, G' i ^ u i).coeff b +
                ∑ v ∈ f'.support \ f.support,
                  f'.coeff v * (∏ i ∈ v.support, G' i ^ v i).coeff b :=
            le_add_of_nonneg_right (Finset.sum_nonneg hnn)
          _ = ∑ v ∈ f.support ∪ f'.support \ f.support,
                f'.coeff v * (∏ i ∈ v.support, G' i ^ v i).coeff b := by
            exact (Finset.sum_union Finset.disjoint_sdiff).symm
          _ = ∑ v ∈ f'.support, f'.coeff v * (∏ i ∈ v.support, G' i ^ v i).coeff b := by
            rw [Finset.union_sdiff_of_subset hsub]

/-- Substituting the state polynomial preserves a coefficientwise majorant. -/
private theorem norm_coeff_eval₂_le_of_majorant' {n : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ)
    (F' : MvPolynomial (Fin (n + 1)) ℝ) (T : MvPolynomial (Fin n) ℂ)
    (T' : MvPolynomial (Fin n) ℝ) (hF : ∀ a, ‖F.coeff a‖ ≤ F'.coeff a)
    (hT : ∀ a, ‖T.coeff a‖ ≤ T'.coeff a) (a : Fin n →₀ ℕ) :
    ‖((MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (n + 1) =>
        if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T)) F).coeff a‖ ≤
      ((MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (n + 1) =>
        if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T')) F').coeff a := by
  have hG : ∀ (i : Fin (n + 1)) (b : Fin n →₀ ℕ),
      ‖(if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T).coeff b‖ ≤
        (if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T').coeff b := by
    intro i b
    by_cases h : i.val < n
    · simp only [dite_eq_left h, MvPolynomial.coeff_X]
      split <;> simp
    · simp only [dite_eq_right h]
      exact hT b
  exact norm_coeff_eval₂Hom_le _ _ hG F F' hF a

private theorem norm_finiteFastPolynomial_coeff_le {n : ℕ} (N : ℕ)
    (c : (Fin n → ℕ) → ℂ) (C : (Fin n → ℕ) → ℝ)
    (h : ∀ ν, ‖c ν‖ ≤ C ν) (a : Fin n →₀ ℕ) :
    ‖(finiteFastPolynomial N c).coeff a‖ ≤ (stageClose_realFastPolynomial N C).coeff a := by
  dsimp [finiteFastPolynomial, stageClose_realFastPolynomial]
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs
  · exact h _
  · simp

/-- Real state Taylor polynomial of a coefficientwise bound `B`. -/
private def realStateTaylorPolynomial (S : MixedSpec) (B : MixedFastIndex S → ℕ → ℝ) (N : ℕ) :
    MvPolynomial (Fin (S.left.count + S.right.count + 1)) ℝ :=
  stageClose_realFastPolynomial N (fun ν =>
    B (fun i => ν (Fin.castAdd 1 i)) (ν (Fin.last (S.left.count + S.right.count))))

/-- The state substitution of a real majorant, copied from `mixedStateComposition`. -/
private def realStateComposition (S : MixedSpec) (B : MixedFastIndex S → ℕ → ℝ)
    (φ : MixedFastIndex S → ℝ) (μ : MixedFastIndex S) : ℝ :=
  let N := additiveFastDegree μ
  let P := stageClose_realFastPolynomial N φ
  ((MvPolynomial.eval₂Hom MvPolynomial.C (fun i =>
    if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩ else P))
      (realStateTaylorPolynomial S B N)).coeff (Finsupp.equivFunOnFinite.symm μ)

/-- One state-composition coefficient is at most the same coefficient of the majorant composition. -/
private theorem norm_mixedStateComposition_le (S : MixedSpec)
    (F : MixedFastIndex S → ℂ → ℂ) (B : MixedFastIndex S → ℕ → ℝ)
    (φ : MixedFastIndex S → ℂ) (φB : MixedFastIndex S → ℝ)
    (hB : ∀ μ j, ‖iteratedDeriv j (F μ) 0 / (j.factorial : ℂ)‖ ≤ B μ j)
    (hφ : ∀ ν, ‖φ ν‖ ≤ φB ν) (μ : MixedFastIndex S) :
    ‖mixedStateComposition S F φ μ‖ ≤ realStateComposition S B φB μ := by
  let N := additiveFastDegree μ
  have hP : ∀ a, ‖(finiteFastPolynomial N φ).coeff a‖ ≤ (stageClose_realFastPolynomial N φB).coeff a :=
    fun a => norm_finiteFastPolynomial_coeff_le N φ φB hφ a
  have hF : ∀ a, ‖(mixedStateTaylorPolynomial S F N).coeff a‖ ≤
      (realStateTaylorPolynomial S B N).coeff a := fun a => by
    simpa [mixedStateTaylorPolynomial, realStateTaylorPolynomial, N] using
      norm_finiteFastPolynomial_coeff_le N
        (fun ν =>
          iteratedDeriv (ν (Fin.last (S.left.count + S.right.count)))
            (F (fun i => ν (Fin.castAdd 1 i))) 0 /
            ((ν (Fin.last (S.left.count + S.right.count))).factorial : ℂ))
        (fun ν =>
          B (fun i => ν (Fin.castAdd 1 i))
            (ν (Fin.last (S.left.count + S.right.count))))
        (fun ν => hB (fun i => ν (Fin.castAdd 1 i))
          (ν (Fin.last (S.left.count + S.right.count)))) a
  unfold mixedStateComposition realStateComposition
  simpa [N] using
    norm_coeff_eval₂_le_of_majorant'
      (mixedStateTaylorPolynomial S F N) (realStateTaylorPolynomial S B N)
      (finiteFastPolynomial N φ) (stageClose_realFastPolynomial N φB) hF hP
      (Finsupp.equivFunOnFinite.symm μ)

/-- Coefficients of a real finite fast polynomial are the given array below the
total-degree cutoff and zero above it. -/
private theorem realFastPolynomial_coeff {n N : ℕ} (c : (Fin n → ℕ) → ℝ) (m : Fin n →₀ ℕ) :
    (stageClose_realFastPolynomial N c).coeff m = if ∑ i, m i ≤ N then c (fun i => m i) else 0 := by
  classical
  let S : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let e (μ : Fin n → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  change (∑ μ ∈ S, MvPolynomial.monomial (e μ) (c (fun i => (μ i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hN : (∑ i, m i) ≤ N
  · rw [if_pos hN]
    have hmcoord (i : Fin n) : m i ≤ N := by
      calc
        m i ≤ ∑ j : Fin n, m j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        _ ≤ N := hN
    let μm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmcoord i)⟩
    have hmem : μm ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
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
    · intro μ _hμ hne
      have hnot : e μ ≠ m := fun he => hne (huniq he)
      simp [hnot]
    · intro hnot
      exact (hnot hmem).elim
  · rw [if_neg hN]
    apply Finset.sum_eq_zero
    intro μ hμ
    have hμN : (∑ i, (μ i).val) ≤ N := by
      simpa [S] using hμ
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

/-- Nonnegative array values stay nonnegative as coefficients. -/
private theorem realFastPolynomial_coeff_nonneg {n N : ℕ} {c : (Fin n → ℕ) → ℝ}
    (hc : ∀ ν, 0 ≤ c ν) (a : Fin n →₀ ℕ) : 0 ≤ (stageClose_realFastPolynomial N c).coeff a := by
  rw [realFastPolynomial_coeff]
  split_ifs
  · exact hc _
  · exact le_rfl

/-- Putting the same weight on every variable turns the support sum into a degree weight. -/
private theorem support_weight_sum_eq_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (w : ℝ) :
    ∑ d ∈ p.support, p.coeff d * w ^ (∑ i, d i) =
      MvPolynomial.eval (fun _ : Fin n => w) p := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  have hprod :
      ∏ i, (fun _ : Fin n => w) i ^ d i = w ^ ∑ i, d i :=
    Finset.prod_pow_eq_pow_sum (Finset.univ : Finset (Fin n)) (fun i => d i) w
  rw [hprod]

/-- The evaluation of a real finite fast polynomial is the weighted sum of its array
over the total-degree box. -/
private theorem realFastPolynomial_eval_eq_weight {n N : ℕ} (c : (Fin n → ℕ) → ℝ) (w : ℝ) :
    MvPolynomial.eval (fun _ : Fin n => w) (stageClose_realFastPolynomial N c) =
      ∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
          (fun μ => (∑ i, (μ i).val) ≤ N),
        c (fun i => (μ i).val) * w ^ (∑ i, (μ i).val) := by
  classical
  let p := stageClose_realFastPolynomial N c
  let s : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let ι : (Fin n → Fin (N + 1)) → (Fin n →₀ ℕ) :=
    fun μ => Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  let f : (Fin n →₀ ℕ) → ℝ := fun d => p.coeff d * w ^ (∑ i, d i)
  rw [← support_weight_sum_eq_eval p w]
  have hι : Set.InjOn ι s := by
    intro a _ b _ hab
    funext i
    apply Fin.ext
    have hi := congrFun (congrArg Finsupp.equivFunOnFinite hab) i
    simpa [ι, Finsupp.equivFunOnFinite] using hi
  have hsupp : p.support ⊆ s.image ι := by
    intro d hd
    have hd0 : p.coeff d ≠ 0 := by
      simpa [MvPolynomial.mem_support_iff] using hd
    have hcoeff : p.coeff d =
        if ∑ i, d i ≤ N then c (fun i => d i) else 0 :=
      realFastPolynomial_coeff c d
    have hle : (∑ i, d i) ≤ N := by
      by_contra hgt
      have hzero : p.coeff d = 0 := by
        rw [hcoeff, ite_eq_right hgt]
      exact hd0 hzero
    have hcoord (i : Fin n) : d i ≤ N := by
      calc
        d i ≤ ∑ j : Fin n, d j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
        _ ≤ N := hle
    let μ : Fin n → Fin (N + 1) := fun i => ⟨d i, Nat.lt_succ_of_le (hcoord i)⟩
    have hmem : μ ∈ s := by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [μ] using hle
    have hιμ : ι μ = d := by
      ext i
      simp [ι, μ, Finsupp.equivFunOnFinite]
    exact Finset.mem_image.mpr ⟨μ, hmem, hιμ⟩
  have hzero : ∀ d ∈ s.image ι, d ∉ p.support → f d = 0 := by
    intro d _ hd
    have hd0 : p.coeff d = 0 := by
      simpa [MvPolynomial.mem_support_iff] using hd
    unfold f
    rw [hd0, zero_mul]
  have hsubeq : ∑ d ∈ p.support, f d = ∑ d ∈ s.image ι, f d :=
    Finset.sum_subset hsupp hzero
  have himg : ∑ d ∈ s.image ι, f d = ∑ μ ∈ s, f (ι μ) :=
    Finset.sum_image hι
  have hterm : ∀ μ ∈ s,
      f (ι μ) = c (fun i => (μ i).val) * w ^ (∑ i, (μ i).val) := by
    intro μ hμ
    have hdeg : (∑ i, (μ i).val) ≤ N := (Finset.mem_filter.mp hμ).2
    have hcoord : ∀ i, (ι μ) i = (μ i).val := by
      intro i
      simp [ι]
    have hsumι : (∑ i, (ι μ) i) = ∑ i, (μ i).val :=
      Finset.sum_congr rfl fun i _ => hcoord i
    have hcoeff : p.coeff (ι μ) = c (fun i => (μ i).val) := by
      rw [realFastPolynomial_coeff, hsumι, ite_eq_left hdeg]
      exact congrArg c (funext hcoord)
    unfold f
    rw [hcoeff, hsumι]
  have hbox : ∑ μ ∈ s, f (ι μ) =
      ∑ μ ∈ s, c (fun i => (μ i).val) * w ^ (∑ i, (μ i).val) :=
    Finset.sum_congr rfl fun μ hμ => hterm μ hμ
  have hL : ∑ d ∈ p.support, f d =
      ∑ d ∈ (stageClose_realFastPolynomial N c).support,
        (stageClose_realFastPolynomial N c).coeff d * w ^ (∑ i, d i) := rfl
  have hR : ∑ μ ∈ s, c (fun i => (μ i).val) * w ^ (∑ i, (μ i).val) =
      ∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
          (fun μ => (∑ i, (μ i).val) ≤ N),
        c (fun i => (μ i).val) * w ^ (∑ i, (μ i).val) := rfl
  rw [← hL, ← hR]
  exact (hsubeq.trans himg).trans hbox

/-- A weighted degree box of a polynomial with nonnegative coefficients is at most
the evaluation at that common weight. Coefficients outside the box stay nonnegative. -/
private theorem box_weight_sum_le_eval {n N : ℕ} (p : MvPolynomial (Fin n) ℝ) {w : ℝ}
    (hw : 0 ≤ w) (hp : ∀ a, 0 ≤ p.coeff a) :
    ∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
        (fun μ => (∑ i, (μ i).val) ≤ N),
      p.coeff (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)) *
        w ^ (∑ i, (μ i).val) ≤
      MvPolynomial.eval (fun _ : Fin n => w) p := by
  classical
  let s : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let ι : (Fin n → Fin (N + 1)) → (Fin n →₀ ℕ) :=
    fun μ => Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  let f : (Fin n →₀ ℕ) → ℝ := fun d => p.coeff d * w ^ (∑ i, d i)
  rw [← support_weight_sum_eq_eval p w]
  have hι : Set.InjOn ι s := by
    intro a _ b _ hab
    funext i
    apply Fin.ext
    have hi := congrFun (congrArg Finsupp.equivFunOnFinite hab) i
    simpa [ι, Finsupp.equivFunOnFinite] using hi
  have hcoord : ∀ μ i, (ι μ) i = (μ i).val := by
    intro μ i
    simp [ι]
  have hterm : ∀ μ, f (ι μ) =
      p.coeff (ι μ) * w ^ (∑ i, (μ i).val) := by
    intro μ
    have hsumι : (∑ i, (ι μ) i) = ∑ i, (μ i).val :=
      Finset.sum_congr rfl fun i _ => hcoord μ i
    unfold f
    rw [hsumι]
  have himg : ∑ d ∈ s.image ι, f d = ∑ μ ∈ s, f (ι μ) :=
    Finset.sum_image hι
  have hzero : ∀ d ∈ s.image ι, d ∉ s.image ι ∩ p.support → f d = 0 := by
    intro d hd hnot
    have hdsup : d ∉ p.support := by
      intro hmem
      exact hnot (Finset.mem_inter.mpr ⟨hd, hmem⟩)
    have hd0 : p.coeff d = 0 := by
      simpa [MvPolynomial.mem_support_iff] using hdsup
    unfold f
    rw [hd0, zero_mul]
  have hinter : ∑ d ∈ s.image ι ∩ p.support, f d = ∑ d ∈ s.image ι, f d :=
    Finset.sum_subset Finset.inter_subset_left hzero
  have hnn : ∀ d, 0 ≤ f d := fun d => mul_nonneg (hp d) (pow_nonneg hw _)
  have hextra : 0 ≤ ∑ d ∈ p.support \ (s.image ι ∩ p.support), f d :=
    Finset.sum_nonneg fun _ _ => hnn _
  have hunion :=
    (Finset.sum_union (s₁ := s.image ι ∩ p.support)
      (s₂ := p.support \ (s.image ι ∩ p.support)) (f := f)
      (Finset.disjoint_sdiff (s := s.image ι ∩ p.support) (t := p.support))).symm
  rw [Finset.union_sdiff_of_subset (Finset.inter_subset_right (s₁ := s.image ι)
    (s₂ := p.support))] at hunion
  have hle : ∑ d ∈ s.image ι ∩ p.support, f d ≤ ∑ d ∈ p.support, f d :=
    le_trans (le_add_of_nonneg_right hextra) (le_of_eq hunion)
  have hL : ∑ μ ∈ s, p.coeff (ι μ) * w ^ (∑ i, (μ i).val) =
      ∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
          (fun μ => (∑ i, (μ i).val) ≤ N),
        p.coeff (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)) *
          w ^ (∑ i, (μ i).val) := rfl
  have hR : ∑ d ∈ p.support, f d =
      ∑ d ∈ p.support, p.coeff d * w ^ (∑ i, d i) := rfl
  rw [← hL]
  refine le_trans ?_ (le_of_eq hR)
  refine le_trans ?_ hle
  rw [hinter, himg]
  exact le_of_eq (Finset.sum_congr rfl fun μ _ => (hterm μ).symm)

/-- Evaluate a real finite polynomial with one distinguished last coordinate. -/
private theorem realFastPolynomial_eval_last {n N : ℕ}
    (c : (Fin (n + 1) → ℕ) → ℝ) (w E : ℝ) :
    MvPolynomial.eval (fun i : Fin (n + 1) => if i.val < n then w else E)
        (stageClose_realFastPolynomial N c) =
      ∑ μ ∈ (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
          (fun μ => (∑ i, (μ i).val) ≤ N),
        c (fun i => (μ i).val) *
          w ^ (∑ i : Fin n, (μ (Fin.castSucc i)).val) *
            E ^ (μ (Fin.last n)).val := by
  classical
  unfold stageClose_realFastPolynomial
  rw [MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  have hcoe (i : Fin (n + 1)) :
      (Finsupp.equivFunOnFinite.symm (fun j => (μ j).val)) i = (μ i).val := by
    simp [Finsupp.coe_equivFunOnFinite_symm]
  have hfast : ∀ i : Fin n,
      (if (Fin.castSucc i).val < n then w else E) ^
          ((Finsupp.equivFunOnFinite.symm (fun j => (μ j).val)) (Fin.castSucc i)) =
        w ^ (μ (Fin.castSucc i)).val := by
    intro i
    have hlt : (Fin.castSucc i).val < n := by
      rw [Fin.val_castSucc]
      exact Fin.is_lt i
    rw [ite_eq_left hlt, hcoe]
  have hlast :
      (if (Fin.last n).val < n then w else E) ^
          ((Finsupp.equivFunOnFinite.symm (fun j => (μ j).val)) (Fin.last n)) =
        E ^ (μ (Fin.last n)).val := by
    have hnot : ¬ (Fin.last n).val < n := by
      simp [Fin.val_last]
    rw [ite_eq_right hnot, hcoe]
  rw [Fin.prod_univ_castSucc, Finset.prod_congr rfl fun i _ => hfast i, hlast,
    Finset.prod_pow_eq_pow_sum]
  exact (mul_assoc _ _ _).symm

/-- Substituting the last variable and then evaluating is evaluation at that value. -/
private theorem eval_state_subst {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (F : MvPolynomial (Fin (n + 1)) ℝ) (w : ℝ) :
    MvPolynomial.eval (fun _ : Fin n => w)
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (n + 1) =>
            if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P) F) =
      MvPolynomial.eval
        (fun i : Fin (n + 1) =>
          if i.val < n then w else MvPolynomial.eval (fun _ : Fin n => w) P) F := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_eval₂]
  have hhom : ((MvPolynomial.eval (fun _ : Fin n => w)).comp MvPolynomial.C) = RingHom.id ℝ := by
    ext r
    simp
  have hval : ∀ i : Fin (n + 1),
      MvPolynomial.eval (fun _ : Fin n => w)
          (if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P) =
        if i.val < n then w else MvPolynomial.eval (fun _ : Fin n => w) P := by
    intro i
    by_cases h : i.val < n
    · simp [h, MvPolynomial.eval_X]
    · simp [h]
  rw [hhom]
  have hfun :
      (fun i : Fin (n + 1) =>
        MvPolynomial.eval (fun _ : Fin n => w)
          (if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P)) =
        fun i : Fin (n + 1) =>
          if i.val < n then w else MvPolynomial.eval (fun _ : Fin n => w) P :=
    funext hval
  rw [hfun, MvPolynomial.eval₂_id]

/-- The substituted state Taylor polynomial evaluates as a weighted degree box. -/
private theorem realStateTaylor_subst_eval (S : MixedSpec)
    (B : MixedFastIndex S → ℕ → ℝ) (φ : MixedFastIndex S → ℝ) (D : ℕ) (w : ℝ) :
    MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (S.left.count + S.right.count + 1) =>
            if h : i.val < S.left.count + S.right.count then
              MvPolynomial.X ⟨i.val, h⟩
            else stageClose_realFastPolynomial D φ)
          (realStateTaylorPolynomial S B D)) =
      ∑ μ ∈ (Finset.univ : Finset (Fin (S.left.count + S.right.count + 1) → Fin (D + 1))).filter
          (fun μ => (∑ i, (μ i).val) ≤ D),
        B (fun i => (μ (Fin.castSucc i)).val) (μ (Fin.last (S.left.count + S.right.count))).val *
          w ^ (∑ i : Fin (S.left.count + S.right.count), (μ (Fin.castSucc i)).val) *
            (MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
              (stageClose_realFastPolynomial D φ)) ^
              (μ (Fin.last (S.left.count + S.right.count))).val := by
  let n := S.left.count + S.right.count
  let P := stageClose_realFastPolynomial D φ
  let E := MvPolynomial.eval (fun _ : Fin n => w) P
  have hc :
      (fun ν : Fin (n + 1) → ℕ =>
        B (fun i => ν (Fin.castAdd 1 i)) (ν (Fin.last n))) =
        fun ν => B (fun i => ν (Fin.castSucc i)) (ν (Fin.last n)) := by
    funext ν
    congr 1
  have hpoly : realStateTaylorPolynomial S B D =
      stageClose_realFastPolynomial D (fun ν =>
        B (fun i => ν (Fin.castSucc i)) (ν (Fin.last n))) := by
    unfold realStateTaylorPolynomial
    rw [hc]
  have hsub := eval_state_subst P (realStateTaylorPolynomial S B D) w
  rw [hsub, hpoly]
  exact realFastPolynomial_eval_last
    (fun ν => B (fun i => ν (Fin.castSucc i)) (ν (Fin.last n))) w E

/-- A nonnegative degree box is at most the product of a fast box and a state power. -/
private theorem degreeBox_le_stateFactor {n N : ℕ} (B : (Fin n → ℕ) → ℕ → ℝ) {w E : ℝ}
    (hw : 0 ≤ w) (hE : 0 ≤ E) (hB : ∀ κ j, 0 ≤ B κ j) :
    ∑ μ ∈ (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
        (fun μ => (∑ i, (μ i).val) ≤ N),
      B (fun i => (μ (Fin.castSucc i)).val) (μ (Fin.last n)).val *
        w ^ (∑ i : Fin n, (μ (Fin.castSucc i)).val) *
          E ^ (μ (Fin.last n)).val ≤
      ∑ j : Fin (N + 1),
        (∑ κ : Fin n → Fin (N + 1),
          B (fun i => (κ i).val) j.val * w ^ (∑ i, (κ i).val)) *
          E ^ j.val := by
  classical
  let pred : (Fin (n + 1) → Fin (N + 1)) → Prop := fun μ => (∑ i, (μ i).val) ≤ N
  let term : (Fin (n + 1) → Fin (N + 1)) → ℝ := fun μ =>
    B (fun i => (μ (Fin.castSucc i)).val) (μ (Fin.last n)).val *
      w ^ (∑ i : Fin n, (μ (Fin.castSucc i)).val) *
        E ^ (μ (Fin.last n)).val
  let e := Fin.snocEquiv (fun _ : Fin (n + 1) => Fin (N + 1))
  have hterm0 (μ) : 0 ≤ term μ := by
    unfold term
    exact mul_nonneg (mul_nonneg (hB _ _) (pow_nonneg hw _)) (pow_nonneg hE _)
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))) pred term
  have hnn : 0 ≤ ∑ μ ∈ (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun μ => ¬ pred μ), term μ :=
    Finset.sum_nonneg fun _ _ => hterm0 _
  have hleμ : ∑ μ ∈ Finset.univ.filter pred, term μ ≤ ∑ μ, term μ :=
    le_trans (le_add_of_nonneg_right hnn) (le_of_eq hsplit)
  have hL : ∑ μ ∈ Finset.univ.filter pred, term μ =
      ∑ μ ∈ (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
          (fun μ => (∑ i, (μ i).val) ≤ N),
        B (fun i => (μ (Fin.castSucc i)).val) (μ (Fin.last n)).val *
          w ^ (∑ i : Fin n, (μ (Fin.castSucc i)).val) *
            E ^ (μ (Fin.last n)).val := rfl
  have hre : ∑ μ, term μ = ∑ p, term (e p) := (Equiv.sum_comp e term).symm
  have hfac :=
    (Finset.sum_product'
      (Finset.univ : Finset (Fin (N + 1)))
      (Finset.univ : Finset (Fin n → Fin (N + 1)))
      (fun j κ => term (e (j, κ)))).symm
  rw [Finset.univ_product_univ] at hfac
  have hpoint : ∀ (j : Fin (N + 1)) (κ : Fin n → Fin (N + 1)),
      term (e (j, κ)) =
        B (fun i => (κ i).val) j.val * w ^ (∑ i, (κ i).val) * E ^ j.val := by
    intro j κ
    unfold term e
    simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last]
  have hinner : ∀ j : Fin (N + 1),
      ∑ κ : Fin n → Fin (N + 1), term (e (j, κ)) =
        (∑ κ : Fin n → Fin (N + 1),
          B (fun i => (κ i).val) j.val * w ^ (∑ i, (κ i).val)) * E ^ j.val := by
    intro j
    rw [Finset.sum_congr rfl fun κ _ => hpoint j κ]
    exact (Finset.sum_mul (Finset.univ : Finset (Fin n → Fin (N + 1)))
      (fun κ => B (fun i => (κ i).val) j.val * w ^ (∑ i, (κ i).val)) (E ^ j.val)).symm
  have hsumj : ∑ j : Fin (N + 1), ∑ κ, term (e (j, κ)) =
      ∑ j : Fin (N + 1),
        (∑ κ : Fin n → Fin (N + 1),
          B (fun i => (κ i).val) j.val * w ^ (∑ i, (κ i).val)) * E ^ j.val :=
    Finset.sum_congr rfl fun j _ => hinner j
  have hpair :
      (∑ p : Fin (N + 1) × (Fin n → Fin (N + 1)), term (e p)) =
        ∑ p : Fin (N + 1) × (Fin n → Fin (N + 1)), term (e (p.1, p.2)) :=
    Finset.sum_congr rfl fun _ _ => rfl
  rw [← hL]
  refine le_trans hleμ ?_
  refine le_trans (le_of_eq hre) ?_
  refine le_trans (le_of_eq (hpair.trans hfac.symm)) ?_
  exact le_of_eq hsumj

/-- The substituted state majorant is at most a sum of fast boxes times state powers. -/
private theorem realStateTaylor_subst_eval_le (S : MixedSpec)
    (B : MixedFastIndex S → ℕ → ℝ) (φ : MixedFastIndex S → ℝ) (D : ℕ) {w : ℝ}
    (hB : ∀ μ j, 0 ≤ B μ j) (hw : 0 ≤ w) (hφ : ∀ ν, 0 ≤ φ ν) :
    MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (S.left.count + S.right.count + 1) =>
            if h : i.val < S.left.count + S.right.count then
              MvPolynomial.X ⟨i.val, h⟩
            else stageClose_realFastPolynomial D φ)
          (realStateTaylorPolynomial S B D)) ≤
      ∑ j : Fin (D + 1),
        (∑ κ : Fin (S.left.count + S.right.count) → Fin (D + 1),
          B (fun i => (κ i).val) j.val *
            w ^ (∑ i, (κ i).val)) *
          (MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
            (stageClose_realFastPolynomial D φ)) ^ j.val := by
  have hE : 0 ≤ MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
      (stageClose_realFastPolynomial D φ) := by
    rw [realFastPolynomial_eval_eq_weight]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (hφ _) (pow_nonneg hw _)
  refine le_trans (le_of_eq (realStateTaylor_subst_eval S B φ D w)) ?_
  exact degreeBox_le_stateFactor B hw hE hB

/-- A field Taylor majorant, after substitution, is at most a geometric state sum. -/
private theorem realFieldTaylor_subst_eval_le (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    (φ : MixedFastIndex S → ℝ) (D : ℕ) {w : ℝ}
    (hw : 0 ≤ w) (hrw : w * (2 / S.profileRadius) < 1) (hφ : ∀ ν, 0 ≤ φ ν) :
    MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (S.left.count + S.right.count + 1) =>
            if h : i.val < S.left.count + S.right.count then
              MvPolynomial.X ⟨i.val, h⟩
            else stageClose_realFastPolynomial D φ)
          (realStateTaylorPolynomial S (fun μ j => ‖fastTaylor S η μ j‖) D)) ≤
      ∑ j : Fin (D + 1),
        (S.field.bound * (2 / S.stateRadius) ^ j.val *
            (1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count)) *
          (MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
            (stageClose_realFastPolynomial D φ)) ^ j.val := by
  have hB : ∀ μ j, 0 ≤ ‖fastTaylor S η μ j‖ := fun _ _ => norm_nonneg _
  refine le_trans
    (realStateTaylor_subst_eval_le S (fun μ j => ‖fastTaylor S η μ j‖) φ D hB hw hφ) ?_
  have hE : 0 ≤ MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
      (stageClose_realFastPolynomial D φ) := by
    rw [realFastPolynomial_eval_eq_weight]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (hφ _) (pow_nonneg hw _)
  refine Finset.sum_le_sum fun j _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hE _)
  have hbox := fastTaylor_boxSum_le S h hη j.val D hw hrw
  refine le_trans (le_of_eq ?_) hbox
  refine Finset.sum_congr rfl fun κ _ => ?_
  unfold additiveFastDegree
  rfl

/-- Summing the state degrees turns the substituted field majorant into a geometric series. -/
private theorem realFieldTaylor_subst_eval_geom (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    (φ : MixedFastIndex S → ℝ) (D : ℕ) {w : ℝ}
    (hw : 0 ≤ w) (hrw : w * (2 / S.profileRadius) < 1) (hφ : ∀ ν, 0 ≤ φ ν)
    (hσ : (2 / S.stateRadius) *
        MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
          (stageClose_realFastPolynomial D φ) < 1) :
    MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (S.left.count + S.right.count + 1) =>
            if h : i.val < S.left.count + S.right.count then
              MvPolynomial.X ⟨i.val, h⟩
            else stageClose_realFastPolynomial D φ)
          (realStateTaylorPolynomial S (fun μ j => ‖fastTaylor S η μ j‖) D)) ≤
      S.field.bound *
        (1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count) *
        (1 - (2 / S.stateRadius) *
            MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
              (stageClose_realFastPolynomial D φ))⁻¹ := by
  refine le_trans (realFieldTaylor_subst_eval_le S h hη φ D hw hrw hφ) ?_
  let σ : ℝ := 2 / S.stateRadius
  let G : ℝ :=
    (1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count)
  let E : ℝ :=
    MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
      (stageClose_realFastPolynomial D φ)
  have hE0 : 0 ≤ E := by
    unfold E
    rw [realFastPolynomial_eval_eq_weight]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (hφ _) (pow_nonneg hw _)
  have hσ0 : 0 ≤ σ := div_nonneg (by norm_num) S.stateRadius_positive.le
  have hden : 0 < 1 - w * (2 / S.profileRadius) := sub_pos.mpr hrw
  have hG0 : 0 ≤ G := by
    unfold G
    exact pow_nonneg (inv_nonneg.mpr hden.le) _
  have hC0 : 0 ≤ S.field.bound * G := mul_nonneg S.field.bound_positive.le hG0
  have hr0 : 0 ≤ σ * E := mul_nonneg hσ0 hE0
  have hr1 : σ * E < 1 := by
    simpa [σ, E] using hσ
  have hterm : ∀ j : Fin (D + 1),
      (S.field.bound * σ ^ j.val * G) * E ^ j.val =
        (S.field.bound * G) * (σ * E) ^ j.val := by
    intro j
    ring
  have hrewrite :
      ∑ j : Fin (D + 1), (S.field.bound * σ ^ j.val * G) * E ^ j.val =
        ∑ j : Fin (D + 1), (S.field.bound * G) * (σ * E) ^ j.val :=
    Finset.sum_congr rfl fun j _ => hterm j
  have hfactor :=
    (Finset.mul_sum (Finset.univ : Finset (Fin (D + 1)))
      (fun j : Fin (D + 1) => (σ * E) ^ j.val) (S.field.bound * G)).symm
  have hsum := hrewrite.trans hfactor
  have hgeom : ∑ j : Fin (D + 1), (σ * E) ^ j.val ≤ (1 - σ * E)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range]
    exact partial_geom_sum_le hr0 hr1 (D + 1)
  have hmid :
      ∑ j : Fin (D + 1),
          (S.field.bound * (2 / S.stateRadius) ^ j.val *
              (1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count)) *
            (MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
              (stageClose_realFastPolynomial D φ)) ^ j.val =
        ∑ j : Fin (D + 1), (S.field.bound * σ ^ j.val * G) * E ^ j.val := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold σ G E
    rfl
  refine le_trans (le_of_eq hmid) ?_
  rw [hsum]
  refine le_trans (mul_le_mul_of_nonneg_left hgeom hC0) ?_
  unfold σ G E
  rfl

/-- The same substituted majorant, with the zero fast index removed from each field box. -/
private theorem realFieldTaylor_subst_eval_sub_le (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    (φ : MixedFastIndex S → ℝ) (D : ℕ) {w : ℝ}
    (hw : 0 ≤ w) (hrw : w * (2 / S.profileRadius) < 1) (hφ : ∀ ν, 0 ≤ φ ν) :
    MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (S.left.count + S.right.count + 1) =>
            if h : i.val < S.left.count + S.right.count then
              MvPolynomial.X ⟨i.val, h⟩
            else stageClose_realFastPolynomial D φ)
          (realStateTaylorPolynomial S (fun μ j => ‖fastTaylor S η μ j‖) D)) ≤
      ∑ j : Fin (D + 1),
        (S.field.bound * (2 / S.stateRadius) ^ j.val *
            ((1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count) - 1)) *
          (MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
            (stageClose_realFastPolynomial D φ)) ^ j.val := by
  have hB : ∀ μ j, 0 ≤ ‖fastTaylor S η μ j‖ := fun _ _ => norm_nonneg _
  refine le_trans
    (realStateTaylor_subst_eval_le S (fun μ j => ‖fastTaylor S η μ j‖) φ D hB hw hφ) ?_
  have hE : 0 ≤ MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
      (stageClose_realFastPolynomial D φ) := by
    rw [realFastPolynomial_eval_eq_weight]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (hφ _) (pow_nonneg hw _)
  refine Finset.sum_le_sum fun j _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hE _)
  have hbox := fastTaylor_boxSum_sub_le S h hη j.val D hw hrw
  refine le_trans (le_of_eq ?_) hbox
  refine Finset.sum_congr rfl fun κ _ => ?_
  unfold additiveFastDegree
  rfl

/-- The zero-index field factor sums to a geometric series in the state weight. -/
private theorem realFieldTaylor_subst_eval_sub_geom (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    (φ : MixedFastIndex S → ℝ) (D : ℕ) {w : ℝ}
    (hw : 0 ≤ w) (hrw : w * (2 / S.profileRadius) < 1) (hφ : ∀ ν, 0 ≤ φ ν)
    (hσ : (2 / S.stateRadius) *
        MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
          (stageClose_realFastPolynomial D φ) < 1) :
    MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (S.left.count + S.right.count + 1) =>
            if h : i.val < S.left.count + S.right.count then
              MvPolynomial.X ⟨i.val, h⟩
            else stageClose_realFastPolynomial D φ)
          (realStateTaylorPolynomial S (fun μ j => ‖fastTaylor S η μ j‖) D)) ≤
      S.field.bound *
        ((1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count) - 1) *
        (1 - (2 / S.stateRadius) *
            MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
              (stageClose_realFastPolynomial D φ))⁻¹ := by
  refine le_trans (realFieldTaylor_subst_eval_sub_le S h hη φ D hw hrw hφ) ?_
  let σ : ℝ := 2 / S.stateRadius
  let G : ℝ :=
    (1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count)
  let E : ℝ :=
    MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
      (stageClose_realFastPolynomial D φ)
  have hE0 : 0 ≤ E := by
    unfold E
    rw [realFastPolynomial_eval_eq_weight]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (hφ _) (pow_nonneg hw _)
  have hσ0 : 0 ≤ σ := div_nonneg (by norm_num) S.stateRadius_positive.le
  have hrnonneg : 0 ≤ w * (2 / S.profileRadius) :=
    mul_nonneg hw (div_nonneg (by norm_num) S.profileRadius_positive.le)
  have hden : 0 < 1 - w * (2 / S.profileRadius) := sub_pos.mpr hrw
  have hinv : 1 ≤ (1 - w * (2 / S.profileRadius))⁻¹ :=
    (one_le_inv₀ hden).mpr (by linarith)
  have hG1 : 1 ≤ G := by
    unfold G
    exact one_le_pow₀ hinv
  have hδ0 : 0 ≤ G - 1 := sub_nonneg.mpr hG1
  have hC0 : 0 ≤ S.field.bound * (G - 1) := mul_nonneg S.field.bound_positive.le hδ0
  have hr0 : 0 ≤ σ * E := mul_nonneg hσ0 hE0
  have hr1 : σ * E < 1 := by
    simpa [σ, E] using hσ
  have hterm : ∀ j : Fin (D + 1),
      (S.field.bound * σ ^ j.val * (G - 1)) * E ^ j.val =
        (S.field.bound * (G - 1)) * (σ * E) ^ j.val := by
    intro j
    ring
  have hrewrite :
      ∑ j : Fin (D + 1), (S.field.bound * σ ^ j.val * (G - 1)) * E ^ j.val =
        ∑ j : Fin (D + 1), (S.field.bound * (G - 1)) * (σ * E) ^ j.val :=
    Finset.sum_congr rfl fun j _ => hterm j
  have hfactor :=
    (Finset.mul_sum (Finset.univ : Finset (Fin (D + 1)))
      (fun j : Fin (D + 1) => (σ * E) ^ j.val) (S.field.bound * (G - 1))).symm
  have hsum := hrewrite.trans hfactor
  have hgeom : ∑ j : Fin (D + 1), (σ * E) ^ j.val ≤ (1 - σ * E)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range]
    exact partial_geom_sum_le hr0 hr1 (D + 1)
  have hmid :
      ∑ j : Fin (D + 1),
          (S.field.bound * (2 / S.stateRadius) ^ j.val *
              ((1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count) - 1)) *
            (MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
              (stageClose_realFastPolynomial D φ)) ^ j.val =
        ∑ j : Fin (D + 1), (S.field.bound * σ ^ j.val * (G - 1)) * E ^ j.val := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold σ G E
    rfl
  refine le_trans (le_of_eq hmid) ?_
  rw [hsum]
  refine le_trans (mul_le_mul_of_nonneg_left hgeom hC0) ?_
  unfold σ G E
  rfl

/-- One coefficient of a polynomial with nonnegative coefficients is at most the
evaluation at a common nonnegative weight. -/
private theorem coeff_weight_le_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) {w : ℝ}
    (hw : 0 ≤ w) (hp : ∀ a, 0 ≤ p.coeff a) (b : Fin n →₀ ℕ) :
    p.coeff b * w ^ (∑ i, b i) ≤ MvPolynomial.eval (fun _ : Fin n => w) p := by
  rw [← support_weight_sum_eq_eval]
  by_cases hb : b ∈ p.support
  · exact Finset.single_le_sum (f := fun d => p.coeff d * w ^ (∑ i, d i))
      (fun d _ => mul_nonneg (hp d) (pow_nonneg hw _)) hb
  · have hb0 : p.coeff b = 0 := by
      simpa [MvPolynomial.mem_support_iff] using hb
    rw [hb0, zero_mul]
    exact Finset.sum_nonneg fun d _ => mul_nonneg (hp d) (pow_nonneg hw _)

/-- Coefficients of a substituted nonnegative state majorant stay nonnegative. -/
private theorem substState_coeff_nonneg (S : MixedSpec)
    (B : MixedFastIndex S → ℕ → ℝ) (φ : MixedFastIndex S → ℝ) (N : ℕ)
    (hB : ∀ μ j, 0 ≤ B μ j) (hφ : ∀ ν, 0 ≤ φ ν) (a : Fin (S.left.count + S.right.count) →₀ ℕ) :
    0 ≤ ((MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (S.left.count + S.right.count + 1) =>
          if h : i.val < S.left.count + S.right.count then
            MvPolynomial.X ⟨i.val, h⟩
          else stageClose_realFastPolynomial N φ)
        (realStateTaylorPolynomial S B N))).coeff a := by
  classical
  rw [coeff_eval₂Hom_eq_sum]
  refine Finset.sum_nonneg fun u _ => ?_
  refine mul_nonneg ?_ ?_
  · simpa [realStateTaylorPolynomial] using
      realFastPolynomial_coeff_nonneg
        (fun ν => hB (fun i => ν (Fin.castAdd 1 i))
          (ν (Fin.last (S.left.count + S.right.count)))) u
  · refine coeff_nonneg_prod u.support
      (fun i =>
        (if h : i.val < S.left.count + S.right.count then
          MvPolynomial.X ⟨i.val, h⟩
        else stageClose_realFastPolynomial N φ) ^ u i)
      ?_ a
    intro i _
    refine coeff_nonneg_pow ?_ (u i)
    intro b
    by_cases h : i.val < S.left.count + S.right.count
    · simp only [dite_eq_left h, MvPolynomial.coeff_X]
      split_ifs <;> norm_num
    · simp only [dite_eq_right h]
      exact realFastPolynomial_coeff_nonneg hφ b

/-- A state-composition coefficient, weighted by its fast degree, is at most the
evaluation of the substituted majorant of that same cutoff. -/
private theorem realStateComposition_weight_le_eval (S : MixedSpec)
    (B : MixedFastIndex S → ℕ → ℝ) (φ : MixedFastIndex S → ℝ)
    (μ : MixedFastIndex S) {w : ℝ}
    (hB : ∀ ν j, 0 ≤ B ν j) (hw : 0 ≤ w) (hφ : ∀ ν, 0 ≤ φ ν) :
    realStateComposition S B φ μ * w ^ additiveFastDegree μ ≤
      MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin (S.left.count + S.right.count + 1) =>
            if h : i.val < S.left.count + S.right.count then
              MvPolynomial.X ⟨i.val, h⟩
            else stageClose_realFastPolynomial (additiveFastDegree μ) φ)
          (realStateTaylorPolynomial S B (additiveFastDegree μ))) := by
  let N := additiveFastDegree μ
  let b : Fin (S.left.count + S.right.count) →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let p :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin (S.left.count + S.right.count + 1) =>
        if h : i.val < S.left.count + S.right.count then
          MvPolynomial.X ⟨i.val, h⟩
        else stageClose_realFastPolynomial N φ)
      (realStateTaylorPolynomial S B N)
  have hsum : (∑ i, b i) = additiveFastDegree μ := by
    unfold additiveFastDegree
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [b]
  have hnn : ∀ a, 0 ≤ p.coeff a := by
    intro a
    simpa [p] using substState_coeff_nonneg S B φ N hB hφ a
  conv_lhs => rw [← hsum]
  refine le_trans ?_ (coeff_weight_le_eval p hw hnn b)
  refine le_of_eq ?_
  unfold realStateComposition p b N
  rfl

/-- A fast-Taylor state coefficient, weighted by its degree, is at most the zero-index
geometric majorant. -/
private theorem realStateComposition_fastTaylor_le (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    (φ : MixedFastIndex S → ℝ) (μ : MixedFastIndex S) {w : ℝ}
    (hw : 0 ≤ w) (hrw : w * (2 / S.profileRadius) < 1) (hφ : ∀ ν, 0 ≤ φ ν)
    (hσ : (2 / S.stateRadius) *
        MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
          (stageClose_realFastPolynomial (additiveFastDegree μ) φ) < 1) :
    realStateComposition S (fun ν j => ‖fastTaylor S η ν j‖) φ μ *
        w ^ additiveFastDegree μ ≤
      S.field.bound *
        ((1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count) - 1) *
        (1 - (2 / S.stateRadius) *
            MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
              (stageClose_realFastPolynomial (additiveFastDegree μ) φ))⁻¹ := by
  have hB : ∀ ν j, 0 ≤ ‖fastTaylor S η ν j‖ := fun _ _ => norm_nonneg _
  refine le_trans
    (realStateComposition_weight_le_eval S (fun ν j => ‖fastTaylor S η ν j‖) φ μ hB hw hφ) ?_
  exact realFieldTaylor_subst_eval_sub_geom S h hη φ (additiveFastDegree μ) hw hrw hφ hσ

/-- The state composition of the reduced field obeys the same geometric majorant. -/
private theorem norm_stateComposition_fastTaylor_le (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    (φ : MixedFastIndex S → ℂ) (μ : MixedFastIndex S) {w : ℝ}
    (hw : 0 ≤ w) (hrw : w * (2 / S.profileRadius) < 1)
    (hσ : (2 / S.stateRadius) *
        MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
          (stageClose_realFastPolynomial (additiveFastDegree μ) (fun ν => ‖φ ν‖)) < 1) :
    ‖mixedStateComposition S (fastField S η) φ μ‖ * w ^ additiveFastDegree μ ≤
      S.field.bound *
        ((1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count) - 1) *
        (1 - (2 / S.stateRadius) *
            MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
              (stageClose_realFastPolynomial (additiveFastDegree μ) (fun ν => ‖φ ν‖)))⁻¹ := by
  have hB : ∀ ν j,
      ‖iteratedDeriv j (fastField S η ν) 0 / (j.factorial : ℂ)‖ ≤ ‖fastTaylor S η ν j‖ := by
    intro ν j
    unfold fastTaylor
    exact le_rfl
  have hφ : ∀ ν, ‖φ ν‖ ≤ ‖φ ν‖ := fun _ => le_rfl
  have hcomp :=
    norm_mixedStateComposition_le S (fastField S η) (fun ν j => ‖fastTaylor S η ν j‖)
      φ (fun ν => ‖φ ν‖) hB hφ μ
  refine le_trans (mul_le_mul_of_nonneg_right hcomp (pow_nonneg hw _)) ?_
  exact realStateComposition_fastTaylor_le S h hη (fun ν => ‖φ ν‖) μ hw hrw
    (fun ν => norm_nonneg _) hσ

/-- Below the cutoff, the restricted graph is at most the state-composition majorant
divided by half the scalar rate. -/
private theorem norm_leftTrunc_graph_le_majorant (S : MixedSpec) (h : S.damped = true)
    {N : ℕ} {ρ : ℝ} (hρ : ρ ≤ S.parameterRadius) (μ : MixedFastIndex S)
    (x : MixedChartParameter S) (hx : x ∈ fastBaseDomain S N ρ)
    (hA : mixedChartLeftCharge S μ < N) {w : ℝ}
    (hw : 0 ≤ w) (hrw : w * (2 / S.profileRadius) < 1)
    (hσ : (2 / S.stateRadius) *
        MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
          (stageClose_realFastPolynomial (additiveFastDegree μ)
            (fun ν => ‖leftTrunc S N (fastGraph S) ν x‖)) < 1) :
    ‖leftTrunc S N (fastGraph S) μ x‖ * w ^ additiveFastDegree μ ≤
      (2 / ‖x.1‖) *
        (S.field.bound *
          ((1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count) - 1) *
          (1 - (2 / S.stateRadius) *
              MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
                (stageClose_realFastPolynomial (additiveFastDegree μ)
                  (fun ν => ‖leftTrunc S N (fastGraph S) ν x‖)))⁻¹) := by
  have hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hx.2.2.2 hρ
  have hfield :
      mixedStateComposition S (mixedChartField S x.2.2)
          (fun ν => leftTrunc S N (fastGraph S) ν x) μ =
        mixedStateComposition S (fastField S x.2.2)
          (fun ν => leftTrunc S N (fastGraph S) ν x) μ := by
    apply stageClose_mixedStateComposition_congr
    · intro κ _ j
      by_cases hκ0 : κ = 0
      · subst κ
        rw [stageClose_mixedChartField_zero_row S h hη j]
        simp [fastField]
      · simp [fastField, hκ0]
    · intro _ _
      rfl
  have heq := stageClose_fastGraph_equation S h hρ μ x hx hA
  have hdiv := stageClose_fastGraph_divisor S h hx hA
  have hpos : 0 < ‖x.1‖ := by linarith [hx.1]
  have hhalf : 0 < ‖x.1‖ / 2 := div_pos hpos (by norm_num)
  have hdivpos : 0 < ‖(mixedChartImbalance S μ : ℂ) + x.1‖ := lt_of_lt_of_le hhalf hdiv
  set graph : ℂ := leftTrunc S N (fastGraph S) μ x
  set comp : ℂ :=
    mixedStateComposition S (fastField S x.2.2)
      (fun ν => leftTrunc S N (fastGraph S) ν x) μ
  set delta : ℂ := (mixedChartImbalance S μ : ℂ) + x.1
  have hmul : ‖comp‖ = ‖delta‖ * ‖graph‖ := by
    rw [← hfield, ← heq, norm_mul]
  have hquot : ‖graph‖ = ‖comp‖ / ‖delta‖ :=
    (eq_div_iff hdivpos.ne').mpr (by rw [mul_comm]; exact hmul.symm)
  have hscaled : ‖graph‖ * w ^ additiveFastDegree μ =
      ‖comp‖ * w ^ additiveFastDegree μ / ‖delta‖ := by
    rw [hquot]
    ring
  have hden : ‖comp‖ * w ^ additiveFastDegree μ / ‖delta‖ ≤
      ‖comp‖ * w ^ additiveFastDegree μ / (‖x.1‖ / 2) :=
    div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (pow_nonneg hw _)) hhalf hdiv
  have htwo : ‖comp‖ * w ^ additiveFastDegree μ / (‖x.1‖ / 2) =
      (2 / ‖x.1‖) * (‖comp‖ * w ^ additiveFastDegree μ) := by
    rw [div_eq_mul_inv, inv_div, mul_comm]
  refine le_trans (le_of_eq hscaled) ?_
  refine le_trans hden ?_
  rw [htwo]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) hpos.le)
  exact norm_stateComposition_fastTaylor_le S h hη
    (fun ν => leftTrunc S N (fastGraph S) ν x) μ hw hrw hσ

/-- Once the scalar rate is at least 64 and the fast box of the graph is at most half
the state radius, each restricted graph coefficient sits in the ball of radius `ε`. -/
private theorem norm_leftTrunc_graph_weighted_le (S : MixedSpec) (h : S.damped = true)
    {N : ℕ} {ρ : ℝ} (hρ : ρ ≤ S.parameterRadius) (μ : MixedFastIndex S)
    (x : MixedChartParameter S) (hx : x ∈ fastBaseDomain S N ρ)
    (hA : mixedChartLeftCharge S μ < N) {w ε : ℝ}
    (hw : 0 ≤ w) (hrw : w * (2 / S.profileRadius) < 1) (hε : 0 ≤ ε)
    (hsmall : 2 * S.field.bound *
        ((1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count) - 1) ≤ 32 * ε)
    (hσ : (2 / S.stateRadius) *
        MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
          (stageClose_realFastPolynomial (additiveFastDegree μ)
            (fun ν => ‖leftTrunc S N (fastGraph S) ν x‖)) ≤ 1 / 2) :
    ‖leftTrunc S N (fastGraph S) μ x‖ * w ^ additiveFastDegree μ ≤ ε := by
  have hpos : 0 < ‖x.1‖ := by linarith [hx.1]
  have h64 : (64 : ℝ) < ‖x.1‖ := by
    have hN : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
    have hmul : (64 : ℝ) ≤ 64 * ((N : ℝ) + 1) := by nlinarith
    exact lt_of_le_of_lt hmul hx.1
  have hrate : 2 / ‖x.1‖ ≤ 1 / 32 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith
  let E : ℝ :=
    MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
      (stageClose_realFastPolynomial (additiveFastDegree μ)
        (fun ν => ‖leftTrunc S N (fastGraph S) ν x‖))
  have hσ1 : (2 / S.stateRadius) * E < 1 := by
    unfold E
    linarith
  have hinv : (1 - (2 / S.stateRadius) * E)⁻¹ ≤ 2 := by
    have hden : 1 / 2 ≤ 1 - (2 / S.stateRadius) * E := by linarith
    calc
      (1 - (2 / S.stateRadius) * E)⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) hden
      _ = 2 := by norm_num
  have hbound := norm_leftTrunc_graph_le_majorant S h hρ μ x hx hA hw hrw hσ1
  have hδ : 0 ≤ (1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count) - 1 := by
    have hden : 0 < 1 - w * (2 / S.profileRadius) := sub_pos.mpr hrw
    have hr0 : 0 ≤ w * (2 / S.profileRadius) :=
      mul_nonneg hw (div_nonneg (by norm_num) S.profileRadius_positive.le)
    have hinv1 : 1 ≤ (1 - w * (2 / S.profileRadius))⁻¹ :=
      (one_le_inv₀ hden).mpr (by linarith)
    have hG : 1 ≤ (1 - w * (2 / S.profileRadius))⁻¹ ^
        (S.left.count + S.right.count) := one_le_pow₀ hinv1
    linarith
  refine le_trans hbound ?_
  calc
    (2 / ‖x.1‖) * (S.field.bound *
        ((1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count) - 1) *
        (1 - (2 / S.stateRadius) * E)⁻¹)
      ≤ (1 / 32) * (S.field.bound *
          ((1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count) - 1) *
          (1 - (2 / S.stateRadius) * E)⁻¹) := by
        refine mul_le_mul_of_nonneg_right hrate ?_
        exact mul_nonneg (mul_nonneg S.field.bound_positive.le hδ)
          (inv_nonneg.mpr (by linarith))
    _ ≤ (1 / 32) * (S.field.bound *
          ((1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count) - 1) * 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine mul_le_mul_of_nonneg_left hinv ?_
        exact mul_nonneg S.field.bound_positive.le hδ
    _ = (2 * S.field.bound *
          ((1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count) - 1)) / 32 := by
        ring
    _ ≤ (32 * ε) / 32 := by
        exact div_le_div_of_nonneg_right hsmall (by norm_num)
    _ = ε := by ring

/-- Every coefficient in one substituted fast-Taylor majorant, weighted by its
fast degree, adds up to at most the zero-index geometric bound. -/
private theorem substFastTaylor_box_le (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    (φ : MixedFastIndex S → ℝ) (D : ℕ) {w : ℝ}
    (hw : 0 ≤ w) (hrw : w * (2 / S.profileRadius) < 1) (hφ : ∀ ν, 0 ≤ φ ν)
    (hσ : (2 / S.stateRadius) *
        MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
          (stageClose_realFastPolynomial D φ) < 1) :
    ∑ μ ∈ (Finset.univ : Finset (Fin (S.left.count + S.right.count) → Fin (D + 1))).filter
        (fun μ => (∑ i, (μ i).val) ≤ D),
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (S.left.count + S.right.count + 1) =>
          if h : i.val < S.left.count + S.right.count then
            MvPolynomial.X ⟨i.val, h⟩
          else stageClose_realFastPolynomial D φ)
        (realStateTaylorPolynomial S (fun ν j => ‖fastTaylor S η ν j‖) D)).coeff
          (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)) *
        w ^ (∑ i, (μ i).val) ≤
      S.field.bound *
        ((1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count) - 1) *
        (1 - (2 / S.stateRadius) *
            MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
              (stageClose_realFastPolynomial D φ))⁻¹ := by
  refine le_trans
    (box_weight_sum_le_eval
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin (S.left.count + S.right.count + 1) =>
          if h : i.val < S.left.count + S.right.count then
            MvPolynomial.X ⟨i.val, h⟩
          else stageClose_realFastPolynomial D φ)
        (realStateTaylorPolynomial S (fun ν j => ‖fastTaylor S η ν j‖) D))
      hw ?_) ?_
  · intro a
    exact substState_coeff_nonneg S (fun ν j => ‖fastTaylor S η ν j‖) φ D
      (fun _ _ => norm_nonneg _) hφ a
  · exact realFieldTaylor_subst_eval_sub_geom S h hη φ D hw hrw hφ hσ

/-- Coefficients of one exact fast degree are a piece of the substituted majorant,
so their weighted sum obeys the same geometric bound. -/
private theorem realStateComposition_exactDegree_le (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    (φ : MixedFastIndex S → ℝ) (D : ℕ) {w : ℝ}
    (hw : 0 ≤ w) (hrw : w * (2 / S.profileRadius) < 1) (hφ : ∀ ν, 0 ≤ φ ν)
    (hσ : (2 / S.stateRadius) *
        MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
          (stageClose_realFastPolynomial D φ) < 1) :
    ∑ μ ∈ (Finset.univ : Finset (Fin (S.left.count + S.right.count) → Fin (D + 1))).filter
        (fun μ => (∑ i, (μ i).val) = D),
      realStateComposition S (fun ν j => ‖fastTaylor S η ν j‖) φ (fun i => (μ i).val) *
        w ^ D ≤
      S.field.bound *
        ((1 - w * (2 / S.profileRadius))⁻¹ ^ (S.left.count + S.right.count) - 1) *
        (1 - (2 / S.stateRadius) *
            MvPolynomial.eval (fun _ : Fin (S.left.count + S.right.count) => w)
              (stageClose_realFastPolynomial D φ))⁻¹ := by
  classical
  let p :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin (S.left.count + S.right.count + 1) =>
        if h : i.val < S.left.count + S.right.count then
          MvPolynomial.X ⟨i.val, h⟩
        else stageClose_realFastPolynomial D φ)
      (realStateTaylorPolynomial S (fun ν j => ‖fastTaylor S η ν j‖) D)
  let exact : Finset (Fin (S.left.count + S.right.count) → Fin (D + 1)) :=
    (Finset.univ : Finset (Fin (S.left.count + S.right.count) → Fin (D + 1))).filter
      (fun μ => (∑ i, (μ i).val) = D)
  let wide : Finset (Fin (S.left.count + S.right.count) → Fin (D + 1)) :=
    (Finset.univ : Finset (Fin (S.left.count + S.right.count) → Fin (D + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ D)
  let f : (Fin (S.left.count + S.right.count) → Fin (D + 1)) → ℝ := fun μ =>
    p.coeff (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)) * w ^ (∑ i, (μ i).val)
  have hpoint : ∀ μ ∈ exact,
      realStateComposition S (fun ν j => ‖fastTaylor S η ν j‖) φ (fun i => (μ i).val) *
        w ^ D = f μ := by
    intro μ hμ
    have hdeg : (∑ i, (μ i).val) = D := (Finset.mem_filter.mp hμ).2
    have hN : additiveFastDegree (fun i => (μ i).val) = D := by
      simpa [additiveFastDegree] using hdeg
    have hcoeff : realStateComposition S (fun ν j => ‖fastTaylor S η ν j‖) φ
        (fun i => (μ i).val) =
        p.coeff (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)) := by
      unfold realStateComposition
      rw [hN]
    unfold f
    rw [hcoeff, hdeg]
  have hsumeq := Finset.sum_congr (s₁ := exact) rfl hpoint
  have hsub : exact ⊆ wide := by
    intro μ hμ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ μ, le_of_eq (Finset.mem_filter.mp hμ).2⟩
  have hnn : ∀ μ, 0 ≤ f μ := by
    intro μ
    unfold f
    refine mul_nonneg ?_ (pow_nonneg hw _)
    simpa [p] using
      substState_coeff_nonneg S (fun ν j => ‖fastTaylor S η ν j‖) φ D
        (fun _ _ => norm_nonneg _) hφ
        (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val))
  have hextra : 0 ≤ ∑ μ ∈ wide \ exact, f μ := Finset.sum_nonneg fun _ _ => hnn _
  have hunion : ∑ μ ∈ exact, f μ + ∑ μ ∈ wide \ exact, f μ = ∑ μ ∈ wide, f μ := by
    rw [← Finset.sum_union (s₁ := exact) (s₂ := wide \ exact) (f := f)
        (Finset.disjoint_sdiff (s := exact) (t := wide)),
      Finset.union_sdiff_of_subset hsub]
  have hle : ∑ μ ∈ exact, f μ ≤ ∑ μ ∈ wide, f μ :=
    le_trans (le_add_of_nonneg_right hextra) (le_of_eq hunion)
  refine le_trans (le_of_eq hsumeq) ?_
  refine le_trans hle ?_
  exact substFastTaylor_box_le S h hη φ D hw hrw hφ hσ

/-- At one exact fast degree the restricted graph reads only lower degrees, and the
scalar divisor contributes the factor `2 / ‖c‖`. -/
private theorem norm_leftTrunc_graph_degree_le (S : MixedSpec) (h : S.damped = true)
    {N : ℕ} {ρ : ℝ} (hρ : ρ ≤ S.parameterRadius) {D : ℕ} (μ : MixedFastIndex S)
    (hdeg : additiveFastDegree μ = D) (x : MixedChartParameter S)
    (hx : x ∈ fastBaseDomain S N ρ) (hA : mixedChartLeftCharge S μ < N) {w : ℝ}
    (hw : 0 ≤ w) :
    ‖leftTrunc S N (fastGraph S) μ x‖ * w ^ D ≤
      (2 / ‖x.1‖) *
        (realStateComposition S (fun ν j => ‖fastTaylor S x.2.2 ν j‖)
          (fun ν => if additiveFastDegree ν < D then ‖leftTrunc S N (fastGraph S) ν x‖ else 0)
          μ *
        w ^ D) := by
  have hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hx.2.2.2 hρ
  let φC : MixedFastIndex S → ℂ := fun ν =>
    if additiveFastDegree ν < D then leftTrunc S N (fastGraph S) ν x else 0
  let φ : MixedFastIndex S → ℝ := fun ν =>
    if additiveFastDegree ν < D then ‖leftTrunc S N (fastGraph S) ν x‖ else 0
  have hstrict :
      mixedStateComposition S (mixedChartField S x.2.2)
          (fun ν => leftTrunc S N (fastGraph S) ν x) μ =
        mixedStateComposition S (mixedChartField S x.2.2) φC μ := by
    apply stageClose_mixedStateComposition_congr_strict
    · intro j
      exact stageClose_mixedChartField_zero_row S h hη j
    · intro ν hν hne
      have hltD : additiveFastDegree ν < D := by
        simpa [hdeg] using fastIndex_degree_lt_of_le_ne hν hne
      unfold φC
      rw [ite_eq_left hltD]
  have hfield :
      mixedStateComposition S (mixedChartField S x.2.2) φC μ =
        mixedStateComposition S (fastField S x.2.2) φC μ := by
    apply stageClose_mixedStateComposition_congr
    · intro κ _ j
      by_cases hκ0 : κ = 0
      · subst κ
        rw [stageClose_mixedChartField_zero_row S h hη j]
        simp [fastField]
      · simp [fastField, hκ0]
    · intro _ _
      rfl
  have hB : ∀ ν j,
      ‖iteratedDeriv j (fastField S x.2.2 ν) 0 / (j.factorial : ℂ)‖ ≤
        ‖fastTaylor S x.2.2 ν j‖ := by
    intro ν j
    unfold fastTaylor
    exact le_rfl
  have hφB : ∀ ν, ‖φC ν‖ ≤ φ ν := by
    intro ν
    unfold φC φ
    split_ifs with hν
    · exact le_rfl
    · simp
  have hcomp_le :=
    norm_mixedStateComposition_le S (fastField S x.2.2)
      (fun ν j => ‖fastTaylor S x.2.2 ν j‖) φC φ hB hφB μ
  have heq := stageClose_fastGraph_equation S h hρ μ x hx hA
  have hdiv := stageClose_fastGraph_divisor S h hx hA
  have hpos : 0 < ‖x.1‖ := by linarith [hx.1]
  have hhalf : 0 < ‖x.1‖ / 2 := div_pos hpos (by norm_num)
  have hdivpos : 0 < ‖(mixedChartImbalance S μ : ℂ) + x.1‖ := lt_of_lt_of_le hhalf hdiv
  set graph : ℂ := leftTrunc S N (fastGraph S) μ x
  set comp : ℂ := mixedStateComposition S (fastField S x.2.2) φC μ
  set delta : ℂ := (mixedChartImbalance S μ : ℂ) + x.1
  have hmul : ‖comp‖ = ‖delta‖ * ‖graph‖ := by
    rw [← hfield, ← hstrict, ← heq, norm_mul]
  have hquot : ‖graph‖ = ‖comp‖ / ‖delta‖ :=
    (eq_div_iff hdivpos.ne').mpr (by rw [mul_comm]; exact hmul.symm)
  have hscaled : ‖graph‖ * w ^ D = ‖comp‖ * w ^ D / ‖delta‖ := by
    rw [hquot]
    ring
  have hden : ‖comp‖ * w ^ D / ‖delta‖ ≤ ‖comp‖ * w ^ D / (‖x.1‖ / 2) :=
    div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (pow_nonneg hw _)) hhalf hdiv
  have htwo : ‖comp‖ * w ^ D / (‖x.1‖ / 2) = (2 / ‖x.1‖) * (‖comp‖ * w ^ D) := by
    rw [div_eq_mul_inv, inv_div, mul_comm]
  refine le_trans (le_of_eq hscaled) ?_
  refine le_trans hden ?_
  rw [htwo]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) hpos.le)
  refine mul_le_mul_of_nonneg_right hcomp_le (pow_nonneg hw _)

/-- A left charge at least `N` contributes at least `⌊N / ω⌋` damping steps. -/
private theorem fastDampingSteps_ge_of_leftCharge (S : MixedSpec) {μ : MixedFastIndex S} {N : ℕ}
    (hμ : (N : ℚ) ≤ mixedChartLeftCharge S μ) :
    ⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊ ≤ fastDampingSteps S false μ := by
  unfold fastDampingSteps
  rw [ite_eq_right (by decide : ¬ ((false : Bool) = true))]
  have hcast : ⌊((mixedChartLeftCharge S μ / fastOmega S : ℚ) : ℝ)⌋₊ =
      ⌊mixedChartLeftCharge S μ / fastOmega S⌋₊ := by
    rw [← Int.floor_toNat, Rat.floor_cast, Int.floor_toNat]
  rw [← hcast, Rat.cast_div]
  apply Nat.floor_le_floor
  exact div_le_div_of_nonneg_right (by exact_mod_cast hμ) (fastOmega_pos S).le

/-- Indices of left charge at least `N` contribute a damping power `‖Dv‖ ^ ⌊N / ω⌋` to the
truncated inverse-slope series of the output graph. The constant depends only on the fast data. -/
private theorem fastGraphTaylor_highCharge_tail_bound
    {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) :
    ∃ Sm : ℝ, 0 ≤ Sm ∧
      ∀ (Q : ℕ) (hh v : ℂ) (η : ComplexSpace S.ordinaryDimension)
        (amp : ComplexSpace (S.left.count + S.right.count)) (Dv : ℂ) (N : ℕ),
        ‖v‖ < 2 * κ.state →
        ‖η - complexify S.parameterCenter‖ < 2 * κ.parameter →
        ‖amp‖ ≤ 2 * κ.amplitude →
        ‖Dv‖ ≤ 1 →
        (Q : ℝ) * κ.gevreyRate * ‖hh‖ ≤ 1 / 2 →
        ‖∑' μ : MixedFastIndex S,
            if (N : ℚ) ≤ mixedChartLeftCharge S μ then
              (∑ i ∈ Finset.range Q, hh ^ i *
                (iteratedDeriv i
                  (fastInfinityExtension (fun c => fastGraph S μ (c, 0, η))) 0 /
                    (i.factorial : ℂ))) *
                fastMonomial amp μ * Dv ^ fastDampingSteps S false μ
            else 0‖ ≤
          2 * ‖Dv‖ ^ ⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊ * Sm := by
  classical
  obtain ⟨maj, hmaj0, hsum, hbd⟩ := κ.endpoint_gevrey 0 (1 : ℝ) le_rfl
  let M : (MixedFastIndex S × MixedFastIndex S) × ℕ → ℝ := fun z =>
    maj z.1 z.2 * (2 * κ.amplitude) ^ (additiveFastDegree z.1.1 + additiveFastDegree z.1.2) *
      (1 : ℝ) ^ z.2
  have hM : Summable M := by
    simpa [M] using hsum
  have hM0 : ∀ z, 0 ≤ M z := by
    intro z
    have := hmaj0 z.1 z.2
    have := κ.amplitude_pos
    simp only [M]
    positivity
  let ι : MixedFastIndex S → (MixedFastIndex S × MixedFastIndex S) × ℕ :=
    fun μ => ((μ, 0), 0)
  have hι : Function.Injective ι := fun a b h => by
    simpa [ι] using congrArg (fun z : (MixedFastIndex S × MixedFastIndex S) × ℕ => z.1.1) h
  set Sm : ℝ := ∑' z, M z with hSm
  have hSm0 : 0 ≤ Sm := tsum_nonneg hM0
  refine ⟨Sm, hSm0, ?_⟩
  intro Q hh v η amp Dv N hv hη ha hDv hgeo
  set s0 : ℕ := ⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊
  have hgeoSum : ∑ i ∈ Finset.range Q, (1 / 2 : ℝ) ^ i ≤ 2 := by
    have hle := partial_geom_sum_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) Q
    have hinv : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    linarith
  have hconst : 0 ≤ 2 * ‖Dv‖ ^ s0 := by positivity
  have hpt : ∀ μ : MixedFastIndex S,
      ‖(if (N : ℚ) ≤ mixedChartLeftCharge S μ then
          (∑ i ∈ Finset.range Q, hh ^ i *
            (iteratedDeriv i
              (fastInfinityExtension (fun c => fastGraph S μ (c, 0, η))) 0 /
                (i.factorial : ℂ))) *
            fastMonomial amp μ * Dv ^ fastDampingSteps S false μ
        else 0)‖ ≤
        2 * ‖Dv‖ ^ s0 * (M ∘ ι) μ := by
    intro μ
    have h0 : additiveFastDegree (0 : MixedFastIndex S) = 0 := by simp [additiveFastDegree]
    have hMιμ : (M ∘ ι) μ =
        maj (μ, 0) 0 * (2 * κ.amplitude) ^ additiveFastDegree μ := by
      simp [M, ι, h0, pow_zero, mul_one, add_zero]
    have hmaj : 0 ≤ maj (μ, 0) 0 := hmaj0 (μ, 0) 0
    have hbase : 0 ≤ (2 * κ.amplitude) ^ additiveFastDegree μ := by
      have := κ.amplitude_pos
      positivity
    by_cases hcharge : (N : ℚ) ≤ mixedChartLeftCharge S μ
    · rw [if_pos hcharge]
      have hpoly : ‖∑ i ∈ Finset.range Q, hh ^ i *
            (iteratedDeriv i
              (fastInfinityExtension (fun c => fastGraph S μ (c, 0, η))) 0 /
                (i.factorial : ℂ))‖ ≤
          2 * maj (μ, 0) 0 := by
        have hterm : ∀ i ∈ Finset.range Q,
            ‖hh ^ i * (iteratedDeriv i
              (fastInfinityExtension (fun c => fastGraph S μ (c, 0, η))) 0 /
                (i.factorial : ℂ))‖ ≤
              (1 / 2 : ℝ) ^ i * maj (μ, 0) 0 := by
          intro i hi
          have hiQ : i < Q := Finset.mem_range.mp hi
          have hfac : (i.factorial : ℝ) ≤ (Q : ℝ) ^ i := by
            have h1 : i.factorial ≤ i ^ i := Nat.factorial_le_pow i
            have h2 : i ^ i ≤ Q ^ i := Nat.pow_le_pow_left hiQ.le i
            exact_mod_cast h1.trans h2
          have hcoeff : ‖iteratedDeriv i
                (fastInfinityExtension (fun c => fastGraph S μ (c, 0, η))) 0 /
                  (i.factorial : ℂ)‖ ≤
              κ.gevreyRate ^ i * (i.factorial : ℝ) * maj (μ, 0) 0 := by
            rw [← fastGraphTaylor_coeff_eq_endpoint S i μ η v]
            exact hbd 0 i (μ, 0) v η hv hη
          have hhalf : ‖hh‖ * κ.gevreyRate * (Q : ℝ) ≤ 1 / 2 := by
            calc ‖hh‖ * κ.gevreyRate * (Q : ℝ) = (Q : ℝ) * κ.gevreyRate * ‖hh‖ := by ring
              _ ≤ 1 / 2 := hgeo
          rw [norm_mul, norm_pow]
          calc
            ‖hh‖ ^ i * ‖iteratedDeriv i
                (fastInfinityExtension (fun c => fastGraph S μ (c, 0, η))) 0 /
                  (i.factorial : ℂ)‖ ≤
                ‖hh‖ ^ i * (κ.gevreyRate ^ i * (i.factorial : ℝ) * maj (μ, 0) 0) := by
                  gcongr
            _ ≤ ‖hh‖ ^ i * (κ.gevreyRate ^ i * (Q : ℝ) ^ i * maj (μ, 0) 0) := by
                  apply mul_le_mul_of_nonneg_left
                  · apply mul_le_mul_of_nonneg_right
                    · exact mul_le_mul_of_nonneg_left hfac (pow_nonneg κ.gevreyRate_pos.le _)
                    · exact hmaj
                  · exact pow_nonneg (norm_nonneg _) _
            _ = (‖hh‖ * κ.gevreyRate * (Q : ℝ)) ^ i * maj (μ, 0) 0 := by ring
            _ ≤ (1 / 2 : ℝ) ^ i * maj (μ, 0) 0 := by
                  apply mul_le_mul_of_nonneg_right
                  · exact pow_le_pow_left₀
                      (mul_nonneg (mul_nonneg (norm_nonneg _) κ.gevreyRate_pos.le)
                        (Nat.cast_nonneg _)) hhalf _
                  · exact hmaj
        calc
          ‖∑ i ∈ Finset.range Q, hh ^ i *
              (iteratedDeriv i
                (fastInfinityExtension (fun c => fastGraph S μ (c, 0, η))) 0 /
                  (i.factorial : ℂ))‖ ≤
              ∑ i ∈ Finset.range Q, ‖hh ^ i *
                (iteratedDeriv i
                  (fastInfinityExtension (fun c => fastGraph S μ (c, 0, η))) 0 /
                    (i.factorial : ℂ))‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range Q, (1 / 2 : ℝ) ^ i * maj (μ, 0) 0 :=
              Finset.sum_le_sum hterm
          _ = (∑ i ∈ Finset.range Q, (1 / 2 : ℝ) ^ i) * maj (μ, 0) 0 := by
              rw [Finset.sum_mul]
          _ ≤ 2 * maj (μ, 0) 0 :=
              mul_le_mul_of_nonneg_right hgeoSum hmaj
      have hmono : ‖fastMonomial amp μ‖ ≤ (2 * κ.amplitude) ^ additiveFastDegree μ :=
        norm_fastMonomial_le_of_le amp μ (fun j => (norm_le_pi_norm amp j).trans ha)
      have hstep : s0 ≤ fastDampingSteps S false μ :=
        fastDampingSteps_ge_of_leftCharge S hcharge
      have hpow : ‖Dv‖ ^ fastDampingSteps S false μ ≤ ‖Dv‖ ^ s0 :=
        pow_le_pow_of_le_one (norm_nonneg _) hDv hstep
      calc
        ‖(∑ i ∈ Finset.range Q, hh ^ i *
              (iteratedDeriv i
                (fastInfinityExtension (fun c => fastGraph S μ (c, 0, η))) 0 /
                  (i.factorial : ℂ))) *
            fastMonomial amp μ * Dv ^ fastDampingSteps S false μ‖ =
            ‖∑ i ∈ Finset.range Q, hh ^ i *
              (iteratedDeriv i
                (fastInfinityExtension (fun c => fastGraph S μ (c, 0, η))) 0 /
                  (i.factorial : ℂ))‖ *
              ‖fastMonomial amp μ‖ * ‖Dv ^ fastDampingSteps S false μ‖ := by
                rw [norm_mul, norm_mul]
        _ ≤ (2 * maj (μ, 0) 0) * ((2 * κ.amplitude) ^ additiveFastDegree μ) *
              ‖Dv‖ ^ fastDampingSteps S false μ := by
              rw [norm_pow]
              gcongr
        _ ≤ (2 * maj (μ, 0) 0) * ((2 * κ.amplitude) ^ additiveFastDegree μ) * ‖Dv‖ ^ s0 := by
              gcongr
        _ = 2 * ‖Dv‖ ^ s0 * (maj (μ, 0) 0 * (2 * κ.amplitude) ^ additiveFastDegree μ) := by
              ring
        _ = 2 * ‖Dv‖ ^ s0 * (M ∘ ι) μ := by rw [hMιμ]
    · rw [if_neg hcharge, norm_zero]
      have : 0 ≤ 2 * ‖Dv‖ ^ s0 * (M ∘ ι) μ := by
        have := hM0 (ι μ)
        positivity
      exact this
  have hbound : Summable fun μ : MixedFastIndex S => 2 * ‖Dv‖ ^ s0 * (M ∘ ι) μ :=
    (hM.comp_injective hι).mul_left _
  calc
    ‖∑' μ : MixedFastIndex S,
        if (N : ℚ) ≤ mixedChartLeftCharge S μ then
          (∑ i ∈ Finset.range Q, hh ^ i *
            (iteratedDeriv i
              (fastInfinityExtension (fun c => fastGraph S μ (c, 0, η))) 0 /
                (i.factorial : ℂ))) *
            fastMonomial amp μ * Dv ^ fastDampingSteps S false μ
        else 0‖ ≤
        ∑' μ, 2 * ‖Dv‖ ^ s0 * (M ∘ ι) μ :=
          tsum_of_norm_bounded hbound.hasSum hpt
    _ = 2 * ‖Dv‖ ^ s0 * ∑' μ, (M ∘ ι) μ := by
          exact Summable.tsum_mul_left (2 * ‖Dv‖ ^ s0) (hM.comp_injective hι)
    _ ≤ 2 * ‖Dv‖ ^ s0 * ∑' z, M z := by
          exact mul_le_mul_of_nonneg_left
            ((hM.comp_injective hι).tsum_le_tsum_of_inj ι hι
              (fun c _ => hM0 c) (fun _ => le_rfl) hM) hconst
    _ = 2 * ‖Dv‖ ^ s0 * Sm := by rw [hSm]

/-- On the room at the band after the ratio node, the ratio-unit floor and the bin put the retained
ratio strictly above `128 · cutoff · 2 ^ p`. -/
private theorem fastRetainedRatio_gt_cutoff_bin {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) (x : ComplexSpace (n + k))
    (hslot : ∀ t, ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt
      (g.ratioNode.val + 1) x).1 t‖ ≤ 2 * κ.slot)
    (hunit : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖)
    (hbin : binModulus (fastExtension D) g.ratioNode x ∈ binRange p) :
    (128 : ℝ) * κ.cutoff * (2 : ℝ) ^ p <
      ‖(fastPoleRatio g (fastExtension D)).value
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt
          (g.ratioNode.val + 1) x)‖ := by
  obtain ⟨-, hge, -⟩ := fastRatio_norm_bounds_next g Φ κ ν hν x hslot
  have hZ : (2 : ℝ) ^ (p - 2) ≤ ‖flagScales (fastExtension D) x g.ratioNode‖ := by
    rw [binRange, Set.mem_Icc] at hbin
    simpa [binModulus] using hbin.1
  set Z := ‖flagScales (fastExtension D) x g.ratioNode‖
  set U := ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖
  have hZpos : 0 < Z := lt_of_lt_of_le (zpow_pos (by norm_num) (p - 2)) hZ
  have hU : (3 / 5) * (2048 * κ.cutoff) * Z < (3 / 5) * U * Z := by
    have hpos : 0 < (3 : ℝ) / 5 * Z := by positivity
    calc
      (3 / 5) * (2048 * κ.cutoff) * Z = (2048 * κ.cutoff) * ((3 / 5) * Z) := by ring
      _ < U * ((3 / 5) * Z) := mul_lt_mul_of_pos_right hunit hpos
      _ = (3 / 5) * U * Z := by ring
  have hZle : (3 / 5) * (2048 * κ.cutoff) * (2 : ℝ) ^ (p - 2) ≤
      (3 / 5) * (2048 * κ.cutoff) * Z :=
    mul_le_mul_of_nonneg_left hZ
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) κ.cutoff_pos.le))
  have hp2 : (2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ p / 4 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have h128 : (128 : ℝ) * κ.cutoff * (2 : ℝ) ^ p ≤
      (3 / 5) * (2048 * κ.cutoff) * (2 : ℝ) ^ (p - 2) := by
    rw [hp2]
    have hpp : 0 ≤ (2 : ℝ) ^ p := (zpow_pos (by norm_num) p).le
    have hc : 0 ≤ κ.cutoff := κ.cutoff_pos.le
    have hconst : (128 : ℝ) * 4 ≤ (3 / 5) * 2048 := by norm_num
    nlinarith [mul_nonneg hc hpp]
  have hlt : (128 : ℝ) * κ.cutoff * (2 : ℝ) ^ p < (3 / 5) * U * Z :=
    lt_of_le_of_lt h128 (lt_of_le_of_lt hZle hU)
  exact lt_of_lt_of_le hlt hge

/-- The room's slot bounds and ratio-unit floor, together with the bin, dominate the inverse-ratio
truncation by a geometric ratio `1 / 2`. -/
private theorem fastGevrey_dominated_of_room {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (ν : ℝ) (hν : 0 ≤ ν) (stage : Bool) (p : ℤ) (x : ComplexSpace (n + k))
    (hroom : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt
        (g.ratioNode.val + 1) x ∈
      fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν stage p)
    (hbin : binModulus (fastExtension D) g.ratioNode x ∈ binRange p) :
    (fastGevreyDegree κ.gevrey p : ℝ) * κ.gevreyRate *
        ‖((fastPoleRatio g (fastExtension D)).value
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt
            (g.ratioNode.val + 1) x))⁻¹‖ ≤
      1 / 2 := by
  set B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  set y := B.pointAt (g.ratioNode.val + 1) x
  have hy2 : y.2 = complexOrdinaryPart x := by
    simp only [y, B, FlagPresentation.pointAt]
  have hmem := hroom
  simp only [fastPresRoom, Set.mem_setOf_eq] at hmem
  rcases hmem with ⟨-, -, -, -, hSlots, -, -, hEps⟩
  have hslot : ∀ t, ‖y.1 t‖ ≤ 2 * κ.slot := by
    intro t
    have hlt : ‖y.1 t‖ < κ.slot := hSlots t
    have htwo : κ.slot ≤ 2 * κ.slot := by linarith [κ.slot_pos]
    have hsle : κ.slot ≤ (1 : ℝ) / 16 := κ.slot_le
    nlinarith
  have hunit : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ := by
    simpa only [hy2] using hEps
  have hfloor := fastRetainedRatio_gt_cutoff_bin g Φ κ ν hν p x hslot hunit hbin
  set c := (fastPoleRatio g (fastExtension D)).value y
  have hcpos : 0 < ‖c‖ :=
    lt_trans (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 128) κ.cutoff_pos)
      (zpow_pos (by norm_num) p)) hfloor
  have hQ : (fastGevreyDegree κ.gevrey p : ℝ) ≤ κ.gevrey * (2 : ℝ) ^ p := by
    unfold fastGevreyDegree
    exact Nat.floor_le (mul_nonneg κ.gevrey_pos.le (zpow_nonneg (by norm_num) p))
  have hprod : (fastGevreyDegree κ.gevrey p : ℝ) * κ.gevreyRate ≤
      64 * κ.cutoff * (2 : ℝ) ^ p := by
    have hrate : 0 ≤ κ.gevreyRate := κ.gevreyRate_pos.le
    have hpow : 0 ≤ (2 : ℝ) ^ p := zpow_nonneg (by norm_num) p
    calc
      (fastGevreyDegree κ.gevrey p : ℝ) * κ.gevreyRate ≤
          (κ.gevrey * (2 : ℝ) ^ p) * κ.gevreyRate :=
        mul_le_mul_of_nonneg_right hQ hrate
      _ = (κ.gevrey * κ.gevreyRate) * (2 : ℝ) ^ p := by ring
      _ ≤ (64 * κ.cutoff) * (2 : ℝ) ^ p := mul_le_mul_of_nonneg_right κ.gevrey_small hpow
      _ = 64 * κ.cutoff * (2 : ℝ) ^ p := by ring
  have hhalf : (64 * κ.cutoff * (2 : ℝ) ^ p) / ‖c‖ < 1 / 2 := by
    rw [div_lt_iff₀ hcpos]
    nlinarith [hfloor]
  have hinv : ‖c⁻¹‖ = ‖c‖⁻¹ := norm_inv c
  calc
    (fastGevreyDegree κ.gevrey p : ℝ) * κ.gevreyRate * ‖c⁻¹‖ ≤
        (64 * κ.cutoff * (2 : ℝ) ^ p) * ‖c‖⁻¹ := by
      rw [hinv]
      exact mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr (norm_nonneg _))
    _ = (64 * κ.cutoff * (2 : ℝ) ^ p) / ‖c‖ := by ring
    _ ≤ 1 / 2 := le_of_lt hhalf

/-- Stage true at a natural or non-natural charge is bounded on the room independently of the bin,
once the bin and the ratio-unit floor dominate the inverse-ratio truncation. -/
private theorem fastBaseValueAt_true_bounded_of_room {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (stage : Bool) (p : ℤ) (x : ComplexSpace (n + k)),
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x ∈
          fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
            stage p →
        binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
          ‖fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt
                (g.ratioNode.val + 1) x)
              (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x))‖ ≤
            M₀ := by
  obtain ⟨M₀, hM₀, hbd⟩ := fastBaseValueAt_true_uniform_bound g Φ κ ν
  refine ⟨M₀, hM₀, ?_⟩
  intro stage p x hroom hbin
  set B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  set y := B.pointAt (g.ratioNode.val + 1) x
  have hy2 : y.2 = complexOrdinaryPart x := by
    simp only [y, B, FlagPresentation.pointAt]
  have hmem := hroom
  simp only [fastPresRoom, Set.mem_setOf_eq] at hmem
  rcases hmem with ⟨-, hAmp, hState, hParam, hSlots, -, -, -⟩
  have hgev := fastGevrey_dominated_of_room g Φ κ ν hν stage p x hroom hbin
  have hslot : ∀ t, ‖y.1 t‖ ≤ 2 * κ.slot := by
    intro t
    have hlt : ‖y.1 t‖ < κ.slot := hSlots t
    have htwo : κ.slot ≤ 2 * κ.slot := by linarith [κ.slot_pos]
    nlinarith [htwo, κ.slot_le]
  have hamp : ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x))‖ ≤
      2 * κ.amplitude := by
    rw [← hy2]
    nlinarith [hAmp, κ.amplitude_pos]
  have hstate : ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).2.2.1‖ <
      2 * κ.state := by
    rw [← hy2]
    nlinarith [hState, κ.state_pos]
  have hparam : ‖(fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)).2.2.2 -
      complexify S.parameterCenter‖ < 2 * κ.parameter := by
    rw [← hy2]
    nlinarith [hParam, κ.parameter_pos]
  exact hbd p y (fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x)) hamp hstate hparam
    (fun t _ => hslot t) hgev

/-- The unit direction of one real or imaginary coordinate. -/
private def stageClose_slotDirection {d : ℕ} (slot : ComplexDerivativeSlot d) : ComplexSpace d :=
  Pi.single slot.1 (if slot.2 then Complex.I else 1)

private theorem deriv_affine_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {G : E → ℂ} {y v : E} (hG : DifferentiableAt ℂ G y) :
    deriv (fun t : ℂ => G (y + t • v)) 0 = fderiv ℂ G y v := by
  let L : ℂ → E := fun t => y + t • v
  have hL : HasDerivAt L v 0 := by
    dsimp [L]
    simpa [add_comm] using ((hasDerivAt_id (0 : ℂ)).smul_const v).add_const y
  have hG' : HasFDerivAt G (fderiv ℂ G y) (L 0) := by
    simpa [L] using hG.hasFDerivAt
  have hcomp := HasFDerivAt.comp (x := (0 : ℂ)) hG' hL.hasFDerivAt
  calc
    deriv (fun t : ℂ => G (y + t • v)) 0 = deriv (G ∘ L) 0 := rfl
    _ = fderiv ℂ G y v := by
      rw [hcomp.hasDerivAt.deriv]
      simp

private theorem stageClose_fderiv_real_eq_complex_apply {d : ℕ} {g : ComplexSpace d → ℂ} {y v : ComplexSpace d}
    (hg : DifferentiableAt ℂ g y) : (fderiv ℝ g y) v = (fderiv ℂ g y) v := by
  have hrr : fderiv ℝ g y = (fderiv ℂ g y).restrictScalars ℝ := hg.fderiv_restrictScalars ℝ
  rw [hrr]
  exact congrFun (ContinuousLinearMap.coe_restrictScalars' (fderiv ℂ g y)) v

private theorem stageClose_norm_slot_direction {d : ℕ} (slot : ComplexDerivativeSlot d) :
    ‖stageClose_slotDirection slot‖ = 1 := by
  obtain ⟨j, im⟩ := slot
  simp only [stageClose_slotDirection, Pi.norm_single]
  by_cases h : im <;> simp [h, Complex.norm_I]

private theorem stageClose_complexIndependentJet_cons_slice {d : ℕ} {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {slot : ComplexDerivativeSlot d}
    {word : List (ComplexDerivativeSlot d)}
    (hf : DifferentiableAt ℂ (complexIndependentJet word f) x) :
    complexIndependentJet (slot :: word) f x =
      deriv (fun w : ℂ => complexIndependentJet word f (x + w • stageClose_slotDirection slot)) 0 := by
  obtain ⟨j, im⟩ := slot
  simp only [complexIndependentJet, stageClose_slotDirection]
  rw [stageClose_fderiv_real_eq_complex_apply hf]
  exact (deriv_affine_apply hf).symm

private theorem stageClose_analyticOnNhd_complexIndependentJet {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (word : List (ComplexDerivativeSlot d)) :
    AnalyticOnNhd ℂ (complexIndependentJet word f) U := by
  induction word with
  | nil => simpa only [complexIndependentJet] using hf
  | cons slot word ih =>
    obtain ⟨j, im⟩ := slot
    have hdiff : ∀ y ∈ U, DifferentiableAt ℂ (complexIndependentJet word f) y :=
      fun y hy => (ih y hy).differentiableAt
    have hCval : ∀ y ∈ U, (fderiv ℂ (complexIndependentJet word f) y) (stageClose_slotDirection (j, im)) =
        complexIndependentJet ((j, im) :: word) f y := by
      intro y hy
      simp only [complexIndependentJet, stageClose_slotDirection]
      exact (stageClose_fderiv_real_eq_complex_apply (hdiff y hy)).symm
    have hfull : AnalyticOnNhd ℂ (fderiv ℂ (complexIndependentJet word f)) U := ih.fderiv
    have happ : AnalyticOnNhd ℂ
        (fun y => (fderiv ℂ (complexIndependentJet word f) y) (stageClose_slotDirection (j, im))) U :=
      (ContinuousLinearMap.apply ℂ ℂ (stageClose_slotDirection (j, im))).comp_analyticOnNhd hfull
    have heq : Set.EqOn
        (fun y => (fderiv ℂ (complexIndependentJet word f) y) (stageClose_slotDirection (j, im)))
        (complexIndependentJet ((j, im) :: word) f) U :=
      fun y hy => hCval y hy
    exact AnalyticOnNhd.congr' happ (Filter.eventuallyEq_of_mem hU.mem_nhdsSet_self heq)

/-- An independent jet on a ball costs one radius share per derivative order. -/
private theorem stageClose_complexIndependentJet_bound_of_ball {d : ℕ} {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {R M : ℝ} (hana : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbnd : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M) (word : List (ComplexDerivativeSlot d))
    {δ : ℝ} (hδ : 0 < δ) {y : ComplexSpace d}
    (hy : y ∈ Metric.ball x (R - word.length * δ)) :
    ‖complexIndependentJet word f y‖ ≤ M / δ ^ word.length := by
  induction word generalizing y with
  | nil =>
    simp only [complexIndependentJet, List.length_nil, Nat.cast_zero, zero_mul, sub_zero,
      pow_zero, div_one] at hy ⊢
    exact hbnd y hy
  | cons slot word ih =>
    obtain ⟨j, im⟩ := slot
    have hlen : ((((j, im) :: word).length : ℕ) : ℝ) = (word.length : ℝ) + 1 := by
      rw [List.length_cons]; push_cast; ring
    rw [hlen] at hy
    have hvn : ‖stageClose_slotDirection (j, im)‖ = 1 := stageClose_norm_slot_direction (j, im)
    have hjetana : AnalyticOnNhd ℂ (complexIndependentJet word f) (Metric.ball x R) :=
      stageClose_analyticOnNhd_complexIndependentJet Metric.isOpen_ball hana word
    have hmem0 : dist y x < R - ((word.length : ℝ) + 1) * δ := Metric.mem_ball.mp hy
    have hUmem : y ∈ Metric.ball x R := by
      refine Metric.mem_ball.mpr ?_
      have hnonneg : 0 ≤ ((word.length : ℝ) + 1) * δ :=
        mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hδ.le
      exact lt_of_lt_of_le hmem0 (sub_le_self R hnonneg)
    have hdiffAt : DifferentiableAt ℂ (complexIndependentJet word f) y :=
      (hjetana.differentiableOn).differentiableAt (Metric.isOpen_ball.mem_nhds hUmem)
    have hstep : complexIndependentJet ((j, im) :: word) f y =
        deriv (fun w : ℂ => complexIndependentJet word f
          (y + w • stageClose_slotDirection (j, im))) 0 :=
      stageClose_complexIndependentJet_cons_slice hdiffAt
    rw [hstep]
    have hSana : AnalyticOnNhd ℂ
        (fun t : ℂ => complexIndependentJet word f (y + t • stageClose_slotDirection (j, im)))
        ((fun t : ℂ => y + t • stageClose_slotDirection (j, im)) ⁻¹' Metric.ball x R) := by
      intro t ht
      have hline : AnalyticAt ℂ (fun u : ℂ => y + u • stageClose_slotDirection (j, im)) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      exact AnalyticAt.comp_of_eq (hjetana (y + t • stageClose_slotDirection (j, im)) ht) hline rfl
    have hsub : Metric.closedBall (0 : ℂ) δ ⊆
        (fun t : ℂ => y + t • stageClose_slotDirection (j, im)) ⁻¹' Metric.ball x R := by
      intro t ht
      have htnorm : ‖t‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
      have htri : dist (y + t • stageClose_slotDirection (j, im)) x ≤
          dist y x + ‖t‖ * ‖stageClose_slotDirection (j, im)‖ := by
        have e2 : (y + t • stageClose_slotDirection (j, im)) - x =
            (y - x) + t • stageClose_slotDirection (j, im) := by abel
        calc
          dist (y + t • stageClose_slotDirection (j, im)) x
              = ‖(y + t • stageClose_slotDirection (j, im)) - x‖ := dist_eq_norm _ _
          _ = ‖(y - x) + t • stageClose_slotDirection (j, im)‖ := by rw [e2]
          _ ≤ ‖y - x‖ + ‖t • stageClose_slotDirection (j, im)‖ := norm_add_le _ _
          _ = dist y x + ‖t‖ * ‖stageClose_slotDirection (j, im)‖ := by rw [dist_eq_norm, norm_smul]
      rw [hvn] at htri
      have hdist : dist (y + t • stageClose_slotDirection (j, im)) x < R := by
        have hle : dist (y + t • stageClose_slotDirection (j, im)) x ≤ dist y x + δ := by
          calc
            dist (y + t • stageClose_slotDirection (j, im)) x ≤ dist y x + ‖t‖ := by simpa using htri
            _ ≤ dist y x + δ := add_le_add_right htnorm (dist y x)
        have hnonneg : 0 ≤ (word.length : ℝ) * δ :=
          mul_nonneg (Nat.cast_nonneg _) hδ.le
        have hlt : dist y x + δ < R := by
          calc
            dist y x + δ < R - ((word.length : ℝ) + 1) * δ + δ := add_lt_add_left hmem0 δ
            _ = R - (word.length : ℝ) * δ := by ring
            _ ≤ R := sub_le_self _ hnonneg
        exact lt_of_le_of_lt hle hlt
      exact Metric.mem_ball.mpr hdist
    have hdiffCl : DiffContOnCl ℂ
        (fun t : ℂ => complexIndependentJet word f (y + t • stageClose_slotDirection (j, im)))
        (Metric.ball (0 : ℂ) δ) :=
      (hSana.differentiableOn).diffContOnCl_ball hsub
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) δ,
        ‖complexIndependentJet word f (y + z • stageClose_slotDirection (j, im))‖ ≤
          M / δ ^ word.length := by
      intro z hz
      have hznorm : ‖z‖ = δ := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hz
      have hzmem : y + z • stageClose_slotDirection (j, im) ∈ Metric.ball x (R - word.length * δ) := by
        apply Metric.mem_ball.mpr
        have htri : dist (y + z • stageClose_slotDirection (j, im)) x ≤
            dist y x + ‖z‖ * ‖stageClose_slotDirection (j, im)‖ := by
          have e2 : (y + z • stageClose_slotDirection (j, im)) - x =
              (y - x) + z • stageClose_slotDirection (j, im) := by abel
          calc
            dist (y + z • stageClose_slotDirection (j, im)) x
                = ‖(y + z • stageClose_slotDirection (j, im)) - x‖ := dist_eq_norm _ _
            _ = ‖(y - x) + z • stageClose_slotDirection (j, im)‖ := by rw [e2]
            _ ≤ ‖y - x‖ + ‖z • stageClose_slotDirection (j, im)‖ := norm_add_le _ _
            _ = dist y x + ‖z‖ * ‖stageClose_slotDirection (j, im)‖ := by rw [dist_eq_norm, norm_smul]
        rw [hvn, hznorm] at htri
        calc
          dist (y + z • stageClose_slotDirection (j, im)) x ≤ dist y x + δ := by simpa using htri
          _ < R - ((word.length : ℝ) + 1) * δ + δ := add_lt_add_left hmem0 δ
          _ = R - (word.length : ℝ) * δ := by ring
      exact ih hzmem
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdiffCl hsphere
    have hpow : (M / δ ^ word.length) / δ = M / δ ^ (word.length + 1) := by
      rw [pow_succ, div_div]
    rw [hpow] at hcauchy
    rw [List.length_cons]
    exact hcauchy

private theorem mixedOutputJet_zero_fun (C : MixedCertificate K S) (word : List (Fin a)) :
    mixedOutputJet C (fun _ => (0 : ℂ)) word = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons j rest ih =>
      simp [mixedOutputJet, ih]

private theorem fastValue_zero_of_not_natural {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (aword : List (Fin a)) (ν : ℝ)
    (hν : ¬ ∃ r : ℕ, (r : ℝ) = ν) (stage : Bool) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν stage p y = 0 := by
  unfold fastValue
  have hshift : fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν stage p y = fun _ => 0 := by
    funext v
    simp [fastValueShift, fastBaseValueAt, hν]
  rw [hshift]
  exact congrFun (mixedOutputJet_zero_fun C aword) 0

private theorem smallTaylorCoeff_zero {p n : ℕ}
    (y : (Fin p → ℂ) × ComplexSpace n) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun _ : (Fin p → ℂ) × ComplexSpace n => (0 : ℂ)) y β = 0 := by
  simp [smallTaylorCoeff]

private theorem flagPresentation_extract_zero_of_value_zero
    {E : FlagChartExtension D} (P : FlagPresentation E)
    (hP : P.value = fun _ => (0 : ℂ)) (j : ℕ) (hj : j ≤ m) (α : Space j) :
    P.extract j hj α = fun _ => 0 := by
  classical
  funext x
  simp [FlagPresentation.extract, hP, smallTaylorCoeff_zero]

private theorem complexIndependentJet_zero_fun {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
      funext x
      simp [Hilbert16.Blueprint.complexIndependentJet, ih]

/-- A power of `t` against `exp (-(a t))` is at most a factorial constant times `exp (-(a/2) t)`. -/
private theorem fastStage_pow_mul_exp_le (L : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    t ^ L * Real.exp (-(a * t)) ≤ (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (-(a / 2 * t)) := by
  have hx : 0 ≤ a / 2 * t := by positivity
  have hfac : (0 : ℝ) < (Nat.factorial L : ℝ) := by exact_mod_cast Nat.factorial_pos L
  have h1 : (a / 2 * t) ^ L / (Nat.factorial L : ℝ) ≤ Real.exp (a / 2 * t) :=
    Real.pow_div_factorial_le_exp (a / 2 * t) hx L
  have h2 : (a / 2 * t) ^ L ≤ (Nat.factorial L : ℝ) * Real.exp (a / 2 * t) := by
    rw [div_le_iff₀ hfac] at h1
    linarith
  have hsc : t = (a / 2 * t) * (2 / a) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
  have h3 : t ^ L = (a / 2 * t) ^ L * (2 / a) ^ L := by
    rw [← mul_pow, ← hsc]
  have hpos : (0 : ℝ) ≤ (2 / a) ^ L := by positivity
  have h4 : t ^ L ≤ (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (a / 2 * t) := by
    rw [h3]
    calc (a / 2 * t) ^ L * (2 / a) ^ L ≤ ((Nat.factorial L : ℝ) * Real.exp (a / 2 * t)) * (2 / a) ^ L :=
          mul_le_mul_of_nonneg_right h2 hpos
      _ = (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (a / 2 * t) := by ring
  have h5 : t ^ L * Real.exp (-(a * t)) ≤
      (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (a / 2 * t) * Real.exp (-(a * t)) :=
    mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
  have h6 : Real.exp (a / 2 * t) * Real.exp (-(a * t)) = Real.exp (-(a / 2 * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc t ^ L * Real.exp (-(a * t))
      ≤ (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (a / 2 * t) * Real.exp (-(a * t)) := h5
    _ = (Nat.factorial L : ℝ) * (2 / a) ^ L * (Real.exp (a / 2 * t) * Real.exp (-(a * t))) := by ring
    _ = (Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (-(a / 2 * t)) := by rw [h6]

/-- Constant bookkeeping of the natural-charge bound: the Cauchy radius `c₀ δ / (W t)` and the ball bound
`K exp (-(a t))` give the claimed bound with `N = L`, `ac = a / 2`, `Kc = K (L+1)^L c₀^{-L} L! (2/a)^L`. -/
private theorem fastPreChart_natural_bound_arith (K a c₀ δ W t : ℝ) (L : ℕ) (hK : 0 ≤ K) (ha : 0 < a)
    (hc : 0 < c₀) (hδ : 0 < δ) (hW : 1 ≤ W) (ht : 0 < t) :
    K * Real.exp (-(a * t)) / ((c₀ * δ / (W * t)) / ((L : ℝ) + 1)) ^ L ≤
      K * ((L : ℝ) + 1) ^ L * c₀⁻¹ ^ L * ((Nat.factorial L : ℝ) * (2 / a) ^ L) * δ⁻¹ ^ L * W ^ L *
        Real.exp (-(a / 2 * t)) := by
  have hW0 : 0 < W := by linarith
  have hL : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hpow := fastStage_pow_mul_exp_le L ha ht.le
  have hc' : c₀ ≠ 0 := hc.ne'
  have hδ' : δ ≠ 0 := hδ.ne'
  have hW' : W ≠ 0 := hW0.ne'
  have ht' : t ≠ 0 := ht.ne'
  have hL' : (L : ℝ) + 1 ≠ 0 := hL.ne'
  have heq : K * Real.exp (-(a * t)) / ((c₀ * δ / (W * t)) / ((L : ℝ) + 1)) ^ L =
      K * ((L : ℝ) + 1) ^ L * c₀⁻¹ ^ L * δ⁻¹ ^ L * W ^ L * (t ^ L * Real.exp (-(a * t))) := by
    simp only [div_div, div_pow, mul_pow, inv_pow, div_div_eq_mul_div]
    first
      | (field_simp; ring1)
      | (field_simp; done)
  rw [heq]
  have hK' : 0 ≤ K * ((L : ℝ) + 1) ^ L * c₀⁻¹ ^ L * δ⁻¹ ^ L * W ^ L := by positivity
  have hmul := mul_le_mul_of_nonneg_left hpow hK'
  calc K * ((L : ℝ) + 1) ^ L * c₀⁻¹ ^ L * δ⁻¹ ^ L * W ^ L * (t ^ L * Real.exp (-(a * t)))
      ≤ K * ((L : ℝ) + 1) ^ L * c₀⁻¹ ^ L * δ⁻¹ ^ L * W ^ L *
          ((Nat.factorial L : ℝ) * (2 / a) ^ L * Real.exp (-(a / 2 * t))) := hmul
    _ = K * ((L : ℝ) + 1) ^ L * c₀⁻¹ ^ L * ((Nat.factorial L : ℝ) * (2 / a) ^ L) * δ⁻¹ ^ L * W ^ L *
          Real.exp (-(a / 2 * t)) := by ring


/-- The two stages agree at band `k + 1` up to `e^{-a 2^p}` on bin `p` (Gevrey/full replacement at the ratio's fringe, `lem:mixed-small-formal`, `lem:mixed-fast-gevrey`), with the finite pole-preserving loss `delta⁻¹ ^ N` of a separation margin `delta` of the ratio at the extraction point `pointAt (ratioNode + 1) x` (the stage-false value is meromorphic in the retained ratio `C`, `|C| ≍ 2^p` on the bin, so the Cauchy radius in the early-slot directions is `c₀ δ / (W^{m+1} 2^p)` at points whose scales from band `k + 1` on are at most `W` (`fastPreChart_natural_ball_bound`); the loss `(W^{m+1} 2^p/δ)^N` is absorbed by `exp (-(a - ac) 2^p)` and `W^N`, `δ^{-N}`; transversality at the fringe, `08-mixed.tex:1057–1061`). Source: `08-mixed.tex:664–670,707–768,1056–1137`. -/
theorem fastPreChart_stage_close (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (aword : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (α : Space (g.ratioNode.val + 1))
      (word : List (ComplexDerivativeSlot (n + k))),
      ∃ (Kc : ℝ) (ac : ℝ) (N : ℕ),
        0 < ac ∧
          ∀ (p : ℤ) (W delta : ℝ) (x : ComplexSpace (n + k)),
            1 ≤ W →
            0 < delta →
            delta ≤ 1 →
            ((fastPoleRatio g (fastExtension D)).Regular ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x) ∧
              poleRatioSector (1 / 256)
                ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x)) ∧
              (fastPoleLattices S ν).Separated
                ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x)) delta) →
              poleRatioTransverse
                ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x)) →
              complexOrdinaryPart x ∈ κ.box →
              x ∈
                  ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
                        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
                        (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
                        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
                          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false
                            p))).extractDomain
                    (g.ratioNode.val + 1) →
                x ∈
                    ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                          (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
                          (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
                          (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p)
                          (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν true p)
                            (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true
                              p))).extractDomain
                      (g.ratioNode.val + 1) →
                  binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
                  (∀ l : Fin m, g.ratioNode.val + 1 ≤ l.val → ‖flagScales (fastExtension D) x l‖ ≤ W) →
                    (∀ (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count),
                        ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).shifted (g.ratioNode.val + 1)
                              t x‖ ≤
                          W) →
                      ‖complexIndependentJet word
                            (fun (y : ComplexSpace (n + k)) =>
                              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                                      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
                                        false p)
                                      (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                                        ν false p)
                                      (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
                                      (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
                                        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                          κ.parameter ν false p))).extract
                                  (g.ratioNode.val + 1) g.ratioNode.isLt α y -
                                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                                      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true
                                        p)
                                      (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                                        ν true p)
                                      (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p)
                                      (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν true p)
                                        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                          κ.parameter ν true p))).extract
                                  (g.ratioNode.val + 1) g.ratioNode.isLt α y)
                            x‖ ≤
                        Kc * delta⁻¹ ^ N * W ^ N * Real.exp (-(ac * 2 ^ p)) := by
  intro ν hν α word
  by_cases hnat : ∃ r : ℕ, (r : ℝ) = ν
  · obtain ⟨K, a', c₀, N₁, hK, ha', hc₀, hball⟩ :=
      fastPreChart_natural_ball_bound h g Φ κ aword ν hν hnat α
    refine ⟨K * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length *
        ((Nat.factorial word.length : ℝ) * (2 / a') ^ word.length), a' / 2, N₁ + (m + 1) * word.length,
        half_pos ha', ?_⟩
    intro p W delta x hW hdelta hdelta1 hpole htrans hbox hx hx' hbin hscale hshift
    obtain ⟨hana, hbnd⟩ := hball p W delta x hW hdelta hdelta1 hpole htrans hbox hx hx' hbin hscale hshift
    have hWpos : 0 < W := lt_of_lt_of_le one_pos hW
    have ht : (0 : ℝ) < 2 ^ p := by positivity
    have hRpos : 0 < c₀ * delta / (W ^ (m + 1) * 2 ^ p) :=
      div_pos (mul_pos hc₀ hdelta) (mul_pos (pow_pos hWpos _) ht)
    have hL1 : (0 : ℝ) < (word.length : ℝ) + 1 := by positivity
    have hL1' : (word.length : ℝ) + 1 ≠ 0 := hL1.ne'
    have hδ' : 0 < c₀ * delta / (W ^ (m + 1) * 2 ^ p) / ((word.length : ℝ) + 1) := div_pos hRpos hL1
    have hWne : W ≠ 0 := hWpos.ne'
    have hWmne : W ^ (m + 1) ≠ 0 := pow_ne_zero _ hWne
    have htne : (2 : ℝ) ^ p ≠ 0 := ht.ne'
    have hcne : c₀ ≠ 0 := hc₀.ne'
    have hdne : delta ≠ 0 := hdelta.ne'
    have hsub : c₀ * delta / (W ^ (m + 1) * 2 ^ p) - (word.length : ℝ) *
        (c₀ * delta / (W ^ (m + 1) * 2 ^ p) / ((word.length : ℝ) + 1)) =
          c₀ * delta / (W ^ (m + 1) * 2 ^ p) / ((word.length : ℝ) + 1) := by
      first
        | (field_simp; done)
        | (field_simp; ring1)
    have hy : x ∈ Metric.ball x (c₀ * delta / (W ^ (m + 1) * 2 ^ p) - (word.length : ℝ) *
        (c₀ * delta / (W ^ (m + 1) * 2 ^ p) / ((word.length : ℝ) + 1))) := by
      rw [Metric.mem_ball, dist_self, hsub]
      exact hδ'
    have hjet := stageClose_complexIndependentJet_bound_of_ball hana hbnd word hδ' hy
    have hK' : 0 ≤ K * delta⁻¹ ^ N₁ * W ^ N₁ :=
      mul_nonneg (mul_nonneg hK (pow_nonneg (inv_nonneg.mpr hdelta.le) _)) (pow_nonneg hWpos.le _)
    have harith := fastPreChart_natural_bound_arith (K * delta⁻¹ ^ N₁ * W ^ N₁) a' c₀ delta (W ^ (m + 1))
      (2 ^ p) word.length hK' ha' hc₀ hdelta (one_le_pow₀ hW) ht
    have hd1 : 1 ≤ delta⁻¹ := (one_le_inv₀ hdelta).mpr hdelta1
    have hdpow : delta⁻¹ ^ (N₁ + word.length) ≤ delta⁻¹ ^ (N₁ + (m + 1) * word.length) :=
      pow_le_pow_right₀ hd1 (by first | nlinarith | exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)) _)
    have hKc : 0 ≤ K * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length *
        ((Nat.factorial word.length : ℝ) * (2 / a') ^ word.length) := by positivity
    refine hjet.trans (le_trans harith ?_)
    calc _ = (K * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length *
            ((Nat.factorial word.length : ℝ) * (2 / a') ^ word.length)) *
            delta⁻¹ ^ (N₁ + word.length) * W ^ (N₁ + (m + 1) * word.length) *
            Real.exp (-(a' / 2 * 2 ^ p)) := by ring
      _ ≤ (K * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length *
            ((Nat.factorial word.length : ℝ) * (2 / a') ^ word.length)) *
            delta⁻¹ ^ (N₁ + (m + 1) * word.length) * W ^ (N₁ + (m + 1) * word.length) *
            Real.exp (-(a' / 2 * 2 ^ p)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdpow hKc)
              (pow_nonneg hWpos.le _)) (Real.exp_pos _).le
  · refine ⟨0, 1, 0, by norm_num, ?_⟩
    intro p W delta x hW hdelta hdelta1 hpole _htrans _hbox hx hx' hbin _hscale hshift
    let B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
    let P₀ := B.withRoomValue
      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
      (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
      (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
      (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p))
    let P₁ := B.withRoomValue
      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
      (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
      (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p)
      (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν true p)
        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p))
    have hP₀ : P₀.value = fun _ => (0 : ℂ) := by
      funext y
      dsimp [P₀, B, FlagPresentation.withRoomValue]
      exact fastValue_zero_of_not_natural g Φ κ aword ν hnat false p y
    have hP₁ : P₁.value = fun _ => (0 : ℂ) := by
      funext y
      dsimp [P₁, B, FlagPresentation.withRoomValue]
      exact fastValue_zero_of_not_natural g Φ κ aword ν hnat true p y
    have hE₀ := flagPresentation_extract_zero_of_value_zero P₀ hP₀ (g.ratioNode.val + 1)
      g.ratioNode.isLt α
    have hE₁ := flagPresentation_extract_zero_of_value_zero P₁ hP₁ (g.ratioNode.val + 1)
      g.ratioNode.isLt α
    have hdiff : (fun y => P₀.extract (g.ratioNode.val + 1) g.ratioNode.isLt α y -
        P₁.extract (g.ratioNode.val + 1) g.ratioNode.isLt α y) = fun _ => (0 : ℂ) := by
      funext y
      simp [hE₀, hE₁]
    change ‖complexIndependentJet word
      (fun y => P₀.extract (g.ratioNode.val + 1) g.ratioNode.isLt α y -
        P₁.extract (g.ratioNode.val + 1) g.ratioNode.isLt α y) x‖ ≤ _
    rw [hdiff, complexIndependentJet_zero_fun]
    simp

end Hilbert16.MixedLayers
