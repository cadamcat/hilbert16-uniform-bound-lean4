import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastBetaOutput
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastInputEquation
import Hilbert16.MixedLayers.FastJointDefs
import Hilbert16.MixedLayers.FastJointRing
import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastLinearNormalization
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.FastSubstitution
import Hilbert16.MixedLayers.Pending.AgreeMul
import Hilbert16.MixedLayers.Pending.ChargeSetsLower
import Hilbert16.MixedLayers.Pending.CompositionSeries
import Hilbert16.MixedLayers.Pending.FastFiberAnalytic
import Hilbert16.MixedLayers.Pending.FastFiberFactor
import Hilbert16.MixedLayers.Pending.FastFiberOneZero
import Hilbert16.MixedLayers.Pending.FastGraphSeries
import Hilbert16.MixedLayers.Pending.FiberCompositionAnalytic
import Hilbert16.MixedLayers.Pending.FiberCompositionSeries
import Hilbert16.MixedLayers.Pending.FieldRowVanish
import Hilbert16.MixedLayers.Pending.ImbalanceAdditive
import Hilbert16.MixedLayers.Pending.OperationSeries
import Hilbert16.MixedLayers.Pending.PowAddMonomial
import Hilbert16.MixedLayers.Pending.ProductAnalytic
import Hilbert16.MixedLayers.Pending.ReducedFiberFormula
import Hilbert16.MixedLayers.Pending.ScompInverse
import Hilbert16.MixedLayers.Pending.SliceLiftMul
import Hilbert16.MixedLayers.Pending.SliceVcomp
import Hilbert16.MixedLayers.Pending.TaylorProduct
import Hilbert16.MixedLayers.Pending.VcompAdd
import Hilbert16.MixedLayers.Pending.VcompC
import Hilbert16.MixedLayers.Pending.VcompCongr
import Hilbert16.MixedLayers.Pending.VcompMul
import Hilbert16.MixedLayers.Pending.VcompX
import Hilbert16.MixedLayers.Pending.WderivMul
/-!
# The output conjugacy of the substituted fibers

Fiber degree by fiber degree, `ΔT + (β - c) u T_u + c T - g(T) = 0` in the joint
ring through order `M`: the graph equation in degree zero, the linear fiber
equation in degree one, and in degree `m ≥ 2` the reduced fiber equation with the
balanced detuning substituted for the external scalar.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : MixedSpec}

theorem ser_zero' {n : ℕ} : ser (fun _ : Fin n → ℕ => (0 : ℂ)) = 0 :=
  ser_ext fun κ => by rw [cf_ser, cf_zero]

/-- Splitting off the top fiber coefficient: `[f(T)]_k = f'(φ) t_k + [f(T_{<k})]_k`. -/
theorem slice_vcomp_fiberSer_decomp {n : ℕ} {φ : (Fin n → ℕ) → ℂ} (hφ : φ 0 = 0)
    (t : ℕ → (Fin n → ℕ) → ℂ) (f : StateSeries n) {k : ℕ} (hk : 1 ≤ k) :
    slice k (vcomp (liftS f) (fiberSer φ t)) =
      vcomp (PowerSeries.derivative f) (ser φ) * ser (t k) +
        slice k (vcomp (liftS f) (fiberSer φ (fun l => if l < k then t l else 0))) := by
  have hT := constantCoeff_fiberSer hφ t
  have hT' := constantCoeff_fiberSer hφ (fun l => if l < k then t l else 0)
  have hs0 : slice 0 (fiberSer φ (fun l => if l < k then t l else 0)) = slice 0 (fiberSer φ t) := by
    rw [slice_fiberSer, slice_fiberSer, if_pos rfl, if_pos rfl]
  have hk0 : k ≠ 0 := by omega
  have hP : fiberPoly (fiberSer φ t) k =
      fiberPoly (fiberSer φ (fun l => if l < k then t l else 0)) k +
        Polynomial.monomial k (slice k (fiberSer φ t)) := by
    have hmem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hk, le_rfl⟩
    unfold fiberPoly
    rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem]
    have htop : slice k (fiberSer φ (fun l => if l < k then t l else 0)) = 0 := by
      rw [slice_fiberSer, if_neg hk0]
      simp only [lt_irrefl, if_false]
      exact ser_zero'
    rw [htop, map_zero, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_erase.mp hl
    have h1 := (Finset.mem_Icc.mp hl'.2).1
    have hlk : l < k := lt_of_le_of_ne (Finset.mem_Icc.mp hl'.2).2 hl'.1
    rw [slice_fiberSer, slice_fiberSer, if_neg (by omega), if_neg (by omega), if_pos hlk]
  rw [slice_vcomp_liftS hT, slice_vcomp_liftS hT', hs0, hP]
  simp only [coeff_pow_add_monomial (fiberPoly_coeff_zero _ k) hk, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [Finset.sum_eq_single 1]
  · rw [if_pos rfl, taylorShift_one]
    simp only [slice_fiberSer, if_neg hk0, if_true]
  · intro i _ hi
    rw [if_neg hi, mul_zero]
  · intro h1
    exact absurd (Finset.mem_range.mpr (by omega)) h1

theorem scalarPoint_mem {N M : ℕ} {ρ : ℝ} {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M ρ) :
    ((x.1, (0 : ℂ), x.2.2) : MixedChartParameter S) ∈ mixedFastChartDomain S N M ρ :=
  ⟨hx.1, hx.2.1, by simp, hx.2.2.2.1, hx.2.2.2.2.2, hx.2.2.2.2.2⟩

theorem analyticAt_scalarPath (x : MixedChartParameter S) :
    AnalyticAt ℂ (fun z : ℂ => ((x.1, z, x.2.2) : MixedChartParameter S)) 0 :=
  analyticAt_const.prod (analyticAt_id.prod analyticAt_const)

/-- The output fibers are analytic in the external scalar at zero. -/
theorem fiber_scalar_analytic (h : S.damped = true) (R : FastChartRoom S) {N M l : ℕ}
    (hl : 1 ≤ l) (hlM : l ≤ M) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius)) (κ : MixedFastIndex S) :
    AnalyticAt ℂ (fun z => leftTrunc S N (fastFiber S l) κ (x.1, z, x.2.2)) 0 := by
  by_cases hA : mixedChartLeftCharge S κ < N
  · rw [leftTrunc_of_lt hA]
    exact AnalyticAt.comp (g := fastFiber S l κ)
      (f := fun z : ℂ => ((x.1, z, x.2.2) : MixedChartParameter S))
      (fastFiber_analytic S h R hl hlM κ hA _ (scalarPoint_mem hx)) (analyticAt_scalarPath x)
  · rw [leftTrunc_of_not_lt hA]
    exact analyticAt_const

theorem fastFiber_zero' : fastFiber S 0 = 0 := by
  funext μ x
  simp [fastFiber, fastFiberStage]

/-- The fibers of order below `k`, as functions of the scalar. -/
def scalarFibers (N k : ℕ) (x : MixedChartParameter S) : ℕ → MixedFastIndex S → ℂ → ℂ :=
  fun l κ z => if l < k then leftTrunc S N (fastFiber S l) κ (x.1, z, x.2.2) else 0

theorem scalarFibers_analytic (h : S.damped = true) (R : FastChartRoom S) {N M k : ℕ}
    (hkM : k ≤ M) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius)) (l : ℕ) (κ : MixedFastIndex S) :
    AnalyticAt ℂ (scalarFibers N k x l κ) 0 := by
  unfold scalarFibers
  by_cases hl : l < k
  · simp only [hl, if_true]
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · subst h0
      simp only [fastFiber_zero', leftTrunc]
      simp only [Pi.zero_apply, ite_self]
      exact analyticAt_const
    · exact fiber_scalar_analytic h R h0 (by omega) hx κ
  · simp only [hl, if_false]
    exact analyticAt_const

/-- The fiber composition with lower fibers is analytic in the scalar at zero. -/
theorem scalarComposition_analytic (h : S.damped = true) (R : FastChartRoom S) {N M k : ℕ}
    (hkM : k ≤ M) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius)) (ν : MixedFastIndex S) :
    AnalyticAt ℂ (fun z => mixedFiberComposition S (mixedChartField S x.2.2) (jointGraph S N x)
      (fun l κ => scalarFibers N k x l κ z) k ν) 0 := by
  have := analyticOnNhd_mixedFiberComposition S (U := ({0} : Set ℂ)) (μ := ν) (m := k)
    (F := fun _ => mixedChartField S x.2.2) (φ := fun _ => jointGraph S N x)
    (t := fun z l κ => scalarFibers N k x l κ z)
    (fun κ _ j => analyticOnNhd_const) (fun κ _ => analyticOnNhd_const)
    (fun l _ _ κ _ z hz => by rw [hz]; exact scalarFibers_analytic h R hkM hx l κ)
  exact this 0 rfl

theorem taylorSeries_mixedChartField (h : S.damped = true) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) :
    taylorSeries (mixedChartField S η) = fieldSer S η := by
  ext k : 1
  apply ser_ext
  intro κ
  rw [fieldSer, cf_coeff_taylorSeries, cf_coeff_taylorSeries]
  by_cases hκ : κ = 0
  · subst hκ
    simp only [fastField, if_true]
    rw [mixedChartField_zero_row S h hη k]
    simp
  · simp [fastField, hκ]

/-- Evaluating the coefficients of a power of a polynomial with variable coefficients. -/
theorem eval_coeff_pow_sum_monomial {R : Type*} [CommRing R] (f : ℕ → R) (s : Finset ℕ)
    (i k : ℕ) :
    MvPolynomial.eval f (((∑ l ∈ s, Polynomial.monomial l (MvPolynomial.X l : MvPolynomial ℕ R)) ^ i).coeff k) =
      ((∑ l ∈ s, Polynomial.monomial l (f l)) ^ i).coeff k := by
  rw [← Polynomial.coeff_map, Polynomial.map_pow, Polynomial.map_sum]
  simp [Polynomial.map_monomial]

/-- The fiber-degree `k` slice of `f(T)` as a polynomial in the fibers `T_1, …, T_k`. -/
def fiberCompPoly {n : ℕ} (f : StateSeries n) (φ : (Fin n → ℕ) → ℂ) (k : ℕ) :
    MvPolynomial ℕ (FastSeries n) :=
  ∑ i ∈ Finset.range (k + 1), MvPolynomial.C (vcomp (taylorShift i f) (ser φ)) *
    ((∑ l ∈ Finset.Icc 1 k, Polynomial.monomial l (MvPolynomial.X l : MvPolynomial ℕ (FastSeries n))) ^ i).coeff k

theorem fiberPoly_fiberSer {n : ℕ} (φ : (Fin n → ℕ) → ℂ) (t : ℕ → (Fin n → ℕ) → ℂ) (k : ℕ) :
    fiberPoly (fiberSer φ t) k = ∑ l ∈ Finset.Icc 1 k, Polynomial.monomial l (ser (t l)) := by
  unfold fiberPoly
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [slice_fiberSer, if_neg (by have := (Finset.mem_Icc.mp hl).1; omega)]

theorem slice_vcomp_fiberSer_eval {n : ℕ} {φ : (Fin n → ℕ) → ℂ} (hφ : φ 0 = 0)
    (t : ℕ → (Fin n → ℕ) → ℂ) (f : StateSeries n) (k : ℕ) :
    slice k (vcomp (liftS f) (fiberSer φ t)) =
      MvPolynomial.eval (fun l => ser (t l)) (fiberCompPoly f φ k) := by
  rw [slice_vcomp_liftS (constantCoeff_fiberSer hφ t), fiberPoly_fiberSer, fiberCompPoly, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, MvPolynomial.eval_C, eval_coeff_pow_sum_monomial, slice_fiberSer, if_pos rfl]

theorem scalarFibers_subst (h : S.damped = true) {N k : ℕ} (x : MixedChartParameter S) (l : ℕ) :
    vcomp (taylorSeries (scalarFibers N k x l)) (ser (jointBeta S N x)) =
      ser (if l < k then jointFiber S N x l else 0) := by
  by_cases hl : l < k
  · rw [if_pos hl]
    apply ser_ext
    intro ν
    rw [cf_ser, jointFiber, mixedDetuningSubstitution, mixedStateComposition_eq_cf S _
      (φ := fun ν => leftTrunc S N (fastBeta S) ν x) (jointBeta_zero N x)]
    congr 3
    funext κ z
    simp [scalarFibers, hl]
  · rw [if_neg hl]
    have e : scalarFibers N k x l = fun (_ : MixedFastIndex S) (_ : ℂ) => (0 : ℂ) := by
      funext κ z
      simp [scalarFibers, hl]
    rw [e, taylorSeries_const, vcomp_C]
    rfl

/-- Substituting the balanced detuning commutes with the fiber composition.
Source: `08-mixed.tex:888–898,906`. -/
theorem scalarComposition_subst (h : S.damped = true) (R : FastChartRoom S) {N M k : ℕ}
    (hkM : k ≤ M) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius)) :
    vcomp (taylorSeries fun ν z => mixedFiberComposition S (mixedChartField S x.2.2)
        (jointGraph S N x) (fun l κ => scalarFibers N k x l κ z) k ν) (ser (jointBeta S N x)) =
      slice k (vcomp (liftS (fieldSer S x.2.2))
        (fiberSer (jointGraph S N x) (fun l => if l < k then jointFiber S N x l else 0))) := by
  have hxb : x ∈ fastBaseDomain S N (4 * R.parameterRadius) :=
    mixedFastChartDomain_subset_base S N M _ hx
  have hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hxb.2.2.2 R.four_parameter_le
  have hφ0 : jointGraph S N x 0 = 0 := by simp [jointGraph, leftTrunc, fastGraph_zero]
  have hfam : (fun ν z => mixedFiberComposition S (mixedChartField S x.2.2) (jointGraph S N x)
      (fun l κ => scalarFibers N k x l κ z) k ν) = fun ν z =>
      cf (MvPolynomial.eval (fun l => ser fun κ' => scalarFibers N k x l κ' z)
        (fiberCompPoly (fieldSer S x.2.2) (jointGraph S N x) k)) ν := by
    funext ν z
    rw [mixedFiberComposition_eq_cf S _ hφ0, ← cf_slice, taylorSeries_mixedChartField h hη,
      slice_vcomp_fiberSer_eval hφ0]
  rw [hfam, (vcomp_taylorSeries_eval _ (scalarFibers_analytic h R hkM hx)
    (constantCoeff_jointBeta N x)).2, slice_vcomp_fiberSer_eval hφ0,
    show (fun l => vcomp (taylorSeries (scalarFibers N k x l)) (ser (jointBeta S N x))) =
      fun l => ser (if l < k then jointFiber S N x l else 0) from
      funext fun l => scalarFibers_subst h x l]

/-- The inverse of the linear fiber, coefficientwise. -/
def fiberOneInv (N : ℕ) (x : MixedChartParameter S) : MixedFastIndex S → ℂ :=
  fun ν => mixedCoefficientAnalytic (fun z => z⁻¹) (fun κ => leftTrunc S N (fastFiber S 1) κ x) ν

/-- The reduced fiber of order `k` as a function of the scalar. -/
def scalarReduced (N k : ℕ) (x : MixedChartParameter S) : MixedFastIndex S → ℂ → ℂ :=
  fun ν z => leftTrunc S N (fastReducedFiber S k) ν (x.1, z, x.2.2)

/-- The numerator of the reduced fiber of order `k` as a function of the scalar. -/
def scalarComposition (N k : ℕ) (x : MixedChartParameter S) : MixedFastIndex S → ℂ → ℂ :=
  fun ν z => mixedFiberComposition S (mixedChartField S x.2.2) (jointGraph S N x)
    (fun l κ => scalarFibers N k x l κ z) k ν

theorem scalarReduced_formula (h : S.damped = true) {N k : ℕ} (hk : 2 ≤ k)
    (x : MixedChartParameter S) {ν : MixedFastIndex S} (hA : mixedChartLeftCharge S ν < N)
    (z : ℂ) :
    scalarReduced N k x ν z =
      mixedCoefficientProduct (fiberOneInv N x) (fun ν' => scalarComposition N k x ν' z) ν /
        ((mixedChartImbalance S ν : ℂ) - ((k : ℂ) - 1) * (x.1 - z)) := by
  rw [scalarReduced, fastReducedFiber_eq_div S h hk ν _ hA]
  rfl

theorem scalarReduced_analytic (h : S.damped = true) (R : FastChartRoom S) {N M k : ℕ}
    (hk : 2 ≤ k) (hkM : k ≤ M) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius)) (ν : MixedFastIndex S) :
    AnalyticAt ℂ (scalarReduced N k x ν) 0 := by
  by_cases hA : mixedChartLeftCharge S ν < N
  · have e : scalarReduced N k x ν = fun z =>
        mixedCoefficientProduct (fiberOneInv N x) (fun ν' => scalarComposition N k x ν' z) ν /
          ((mixedChartImbalance S ν : ℂ) - ((k : ℂ) - 1) * (x.1 - z)) :=
      funext (scalarReduced_formula h hk x hA)
    rw [e]
    have hD : (mixedChartImbalance S ν : ℂ) - ((k : ℂ) - 1) * (x.1 - 0) ≠ 0 := by
      have := hx.2.2.2.2.2 ν (-((k : ℤ) - 1)) (by omega) (by omega)
      rw [sub_zero]
      intro h0
      apply this
      push_cast
      linear_combination h0
    have hnum := analyticOnNhd_mixedCoefficientProduct (U := ({0} : Set ℂ)) (μ := ν)
      (a := fun ν' (_ : ℂ) => fiberOneInv N x ν') (b := fun ν' z => scalarComposition N k x ν' z)
      (fun ν' _ => analyticOnNhd_const)
      (fun ν' _ z hz => by rw [hz]; exact scalarComposition_analytic h R hkM hx ν')
    exact (hnum 0 rfl).div (analyticAt_const.sub (analyticAt_const.mul
      (analyticAt_const.sub analyticAt_id))) hD
  · have e : scalarReduced N k x ν = fun _ => 0 := by
      funext z
      simp [scalarReduced, leftTrunc, hA]
    rw [e]
    exact analyticAt_const

/-- The substituted reduced fiber. -/
def reducedSub (N k : ℕ) (x : MixedChartParameter S) : FastSeries (S.left.count + S.right.count) :=
  vcomp (taylorSeries (scalarReduced N k x)) (ser (jointBeta S N x))

/-- The factorization `t_k = t₁ s_k` survives the substitution.
Source: `08-mixed.tex:888`. -/
theorem jointFiber_factorization (h : S.damped = true) (R : FastChartRoom S) {N M k : ℕ}
    (hk : 2 ≤ k) (hkM : k ≤ M) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius)) :
    AgreeOn (leftSet S N) (ser (jointFiber S N x k))
      (ser (jointFiber S N x 1) * reducedSub N k x) := by
  obtain ⟨hO, -⟩ := chargeSets_isLowerSet S h N
  have hjf : ser (jointFiber S N x k) = vcomp (taylorSeries fun ν z =>
      leftTrunc S N (fastFiber S k) ν (x.1, z, x.2.2)) (ser (jointBeta S N x)) := by
    apply ser_ext
    intro ν
    rw [cf_ser, jointFiber, mixedDetuningSubstitution, mixedStateComposition_eq_cf S _
      (φ := fun ν => leftTrunc S N (fastBeta S) ν x) (jointBeta_zero N x)]
    rfl
  have hprod := taylorSeries_product (A := fun ν (_ : ℂ) => leftTrunc S N (fastFiber S 1) ν x)
    (B := scalarReduced N k x) (fun _ => analyticAt_const)
    (scalarReduced_analytic h R hk hkM hx)
  rw [taylorSeries_const] at hprod
  rw [hjf, reducedSub, jointFiber_one]
  refine (AgreeOn.vcomp hO (f' := PowerSeries.C (ser fun ν => leftTrunc S N (fastFiber S 1) ν x) *
      taylorSeries (scalarReduced N k x)) (fun j ν hν => ?_) (AgreeOn.refl _ _)).trans
    (AgreeOn.of_eq (by rw [vcomp_mul (constantCoeff_jointBeta N x), vcomp_C]))
  rw [← hprod, cf_coeff_taylorSeries, cf_coeff_taylorSeries]
  congr 2
  funext z
  rw [fastFiber_factorization S h hk ν _ hν]
  rfl

/-- The substituted reduced fiber equation
`(Δ - (k - 1)(c - β)) s_k = t₁⁻¹ [g(T_{<k})]_k`.
Source: `08-mixed.tex:888–898`. -/
theorem reducedSub_equation (h : S.damped = true) (R : FastChartRoom S) {N M k : ℕ}
    (hk : 2 ≤ k) (hkM : k ≤ M) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius)) :
    AgreeOn (leftSet S N)
      (wderiv (imbW S) (reducedSub N k x) +
        MvPowerSeries.C (-(((k : ℂ) - 1) * x.1)) * reducedSub N k x +
        MvPowerSeries.C ((k : ℂ) - 1) * ser (jointBeta S N x) * reducedSub N k x)
      (ser (fiberOneInv N x) *
        vcomp (taylorSeries (scalarComposition N k x)) (ser (jointBeta S N x))) := by
  obtain ⟨hO, -⟩ := chargeSets_isLowerSet S h N
  have hβ0 := constantCoeff_jointBeta (S := S) N x
  have key := taylorSeries_affine_mul (scalarReduced_analytic h R hk hkM hx) (imbW S)
    (-(((k : ℂ) - 1) * x.1)) ((k : ℂ) - 1)
  have hprod := taylorSeries_product (A := fun ν (_ : ℂ) => fiberOneInv N x ν)
    (B := scalarComposition N k x) (fun _ => analyticAt_const)
    (scalarComposition_analytic h R hkM hx)
  rw [taylorSeries_const] at hprod
  have hloc : ∀ j, AgreeOn (leftSet S N)
      (PowerSeries.coeff j (vwderiv (imbW S) (taylorSeries (scalarReduced N k x)) +
        PowerSeries.C (MvPowerSeries.C (-(((k : ℂ) - 1) * x.1))) *
          taylorSeries (scalarReduced N k x) +
        PowerSeries.C (MvPowerSeries.C ((k : ℂ) - 1)) * PowerSeries.X *
          taylorSeries (scalarReduced N k x)))
      (PowerSeries.coeff j (PowerSeries.C (ser (fiberOneInv N x)) *
        taylorSeries (scalarComposition N k x))) := by
    intro j ν hν
    rw [← key, ← hprod, cf_coeff_taylorSeries, cf_coeff_taylorSeries]
    congr 1
    apply Filter.EventuallyEq.iteratedDeriv_eq
    have hD0 : (mixedChartImbalance S ν : ℂ) - ((k : ℂ) - 1) * (x.1 - 0) ≠ 0 := by
      have := hx.2.2.2.2.2 ν (-((k : ℤ) - 1)) (by omega) (by omega)
      rw [sub_zero]
      intro h0
      apply this
      push_cast
      linear_combination h0
    have hne : ∀ᶠ z in nhds (0 : ℂ),
        (mixedChartImbalance S ν : ℂ) - ((k : ℂ) - 1) * (x.1 - z) ≠ 0 :=
      ((continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))).continuousAt
        (x := (0 : ℂ))).eventually_ne hD0
    filter_upwards [hne] with z hz
    rw [scalarReduced_formula h hk x hν z]
    simp only [imbW]
    field_simp
    ring
  have hsub := AgreeOn.vcomp hO hloc (AgreeOn.refl _ (ser (jointBeta S N x)))
  rw [vcomp_mul hβ0, vcomp_C, vcomp_add, vcomp_add, vcomp_mul hβ0, vcomp_mul hβ0, vcomp_mul hβ0,
    vcomp_C, vcomp_C, vcomp_X hβ0, ← wderiv_vcomp_balanced (w := imbW S)
    (mixedChartImbalance_isAddWeight S) hβ0 (wderiv_jointBeta N x)] at hsub
  exact hsub

/-- The linear fiber is a unit with the coefficientwise inverse. -/
theorem jointFiber_one_mul_inv (h : S.damped = true) {N : ℕ} (hN : 1 ≤ N)
    (x : MixedChartParameter S) :
    ser (jointFiber S N x 1) * ser (fiberOneInv N x) = 1 := by
  set a : MixedFastIndex S → ℂ := fun κ => leftTrunc S N (fastFiber S 1) κ x with ha
  have hc : MvPowerSeries.constantCoeff (ser a) = a 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [ser, MvPowerSeries.coeff_apply]
  have ha0 : a 0 = 1 := by
    have hA : mixedChartLeftCharge S (0 : MixedFastIndex S) < N := by
      have : mixedChartLeftCharge S (0 : MixedFastIndex S) = 0 := by
        simp [mixedChartLeftCharge, mixedLeftCost]
      rw [this]
      exact_mod_cast hN
    simp only [ha, leftTrunc_of_lt hA, fastFiber_one, fastFiberOne_zero]
  have hinv : ser (fiberOneInv N x) = scomp (fun j => iteratedDeriv j (fun z : ℂ => z⁻¹)
      (MvPowerSeries.constantCoeff (ser a)) / (j.factorial : ℂ))
      (ser a - MvPowerSeries.C (MvPowerSeries.constantCoeff (ser a))) := by
    apply ser_ext
    intro ν
    rw [cf_ser, fiberOneInv, mixedCoefficientAnalytic_eq_cf, hc]
  rw [jointFiber_one, hinv]
  exact mul_scomp_inv (by rw [hc, ha0]; exact one_ne_zero)

/-- The linear fiber equation `Δ t₁ = (b - β) t₁` for the substituted linear fiber.
Source: `08-mixed.tex:815–822`. -/
theorem jointFiber_one_equation (h : S.damped = true) (R : FastChartRoom S) {N M : ℕ}
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius)) :
    AgreeOn (leftSet S N ∩ rightSet S N) (wderiv (imbW S) (ser (jointFiber S N x 1)))
      ((vcomp (PowerSeries.derivative (fieldSer S x.2.2)) (ser (jointGraph S N x)) -
        ser (jointBeta S N x)) * ser (jointFiber S N x 1)) := by
  obtain ⟨hO, hI⟩ := chargeSets_isLowerSet S h N
  have hJ := hO.inter hI
  have hxb : x ∈ fastBaseDomain S N (4 * R.parameterRadius) :=
    mixedFastChartDomain_subset_base S N M _ hx
  have hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hxb.2.2.2 R.four_parameter_le
  have ht : AgreeOn (leftSet S N) (ser (jointFiber S N x 1)) (ser fun μ => fastFiberOne S μ x) := by
    intro ν hν
    rw [jointFiber_one, cf_ser, cf_ser, leftTrunc_of_lt hν, fastFiber_one]
  have hG : AgreeOn (leftSet S N) (ser (jointGraph S N x)) (graphSer S x) := by
    intro ν hν
    rw [cf_ser, graphSer, cf_ser, jointGraph, leftTrunc_of_lt hν]
  have hb : AgreeOn (leftSet S N)
      (vcomp (PowerSeries.derivative (fieldSer S x.2.2)) (ser (jointGraph S N x)))
      (ser (fastDerivComposition S x)) := by
    refine (AgreeOn.vcomp hO (fun j => AgreeOn.refl _ _) hG).trans (fun ν _ => ?_)
    rw [cf_ser, fastDerivComposition_series S h x hη ν]
  have h1 := (fastFiberOne_wderiv S h R.four_parameter_le x hxb).mono
    (Set.inter_subset_left (s := leftSet S N) (t := rightSet S N))
  have hβ := (jointBeta_agree h N x).mono
    (Set.inter_subset_right (s := leftSet S N) (t := rightSet S N))
  refine ((ht.mono Set.inter_subset_left).wderiv (imbW S)).trans (h1.trans ?_)
  exact ((hb.mono Set.inter_subset_left).symm.sub hβ.symm).mul hJ
    (ht.mono Set.inter_subset_left).symm

/-- The substituted reduced fiber equation in fiber degree `k ≥ 2`, written for the fiber
`t_k = t₁ s_k`: `Δ t_k + (β - c) k t_k + c t_k = b t_k + [g(T_{<k})]_k`.
Source: `08-mixed.tex:888–898,906–908`. -/
theorem jointFiber_relation (h : S.damped = true) (R : FastChartRoom S) {N M k : ℕ} (hk : 2 ≤ k)
    (hkM : k ≤ M) {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius)) :
    AgreeOn (leftSet S N ∩ rightSet S N)
      (wderiv (imbW S) (ser (jointFiber S N x k)) +
        (ser (jointBeta S N x) - MvPowerSeries.C x.1) *
          (MvPowerSeries.C (k : ℂ) * ser (jointFiber S N x k)) +
        MvPowerSeries.C x.1 * ser (jointFiber S N x k) -
        (vcomp (PowerSeries.derivative (fieldSer S x.2.2)) (ser (jointGraph S N x)) *
            ser (jointFiber S N x k) +
          slice k (vcomp (liftS (fieldSer S x.2.2))
            (fiberSer (jointGraph S N x) (fun l => if l < k then jointFiber S N x l else 0))))) 0 := by
  obtain ⟨hO, hI⟩ := chargeSets_isLowerSet S h N
  have hJ := hO.inter hI
  rcases Nat.eq_zero_or_pos N with hN | hN
  · intro μ hμ
    exfalso
    have := (mixedChartCharge_nonneg h μ).1
    have h1 : mixedChartLeftCharge S μ < N := hμ.1
    rw [hN] at h1
    push_cast at h1
    linarith
  have hw : IsAddWeight (imbW S) := mixedChartImbalance_isAddWeight S
  have hG : slice k (vcomp (liftS (fieldSer S x.2.2))
      (fiberSer (jointGraph S N x) (fun l => if l < k then jointFiber S N x l else 0))) =
      vcomp (taylorSeries (scalarComposition N k x)) (ser (jointBeta S N x)) :=
    (scalarComposition_subst h R hkM hx).symm
  rw [hG]
  set t1 := ser (jointFiber S N x 1)
  set sk := reducedSub N k x
  set tk := ser (jointFiber S N x k)
  set G := vcomp (taylorSeries (scalarComposition N k x)) (ser (jointBeta S N x))
  set β := ser (jointBeta S N x)
  set b' := vcomp (PowerSeries.derivative (fieldSer S x.2.2)) (ser (jointGraph S N x))
  set iv := ser (fiberOneInv N x)
  have F1 := (jointFiber_factorization h R hk hkM hx).mono
    (Set.inter_subset_left (s := leftSet S N) (t := rightSet S N))
  have F2 := (reducedSub_equation h R hk hkM hx).mono
    (Set.inter_subset_left (s := leftSet S N) (t := rightSet S N))
  have F3 : t1 * iv = 1 := jointFiber_one_mul_inv h hN x
  have F4 := jointFiber_one_equation h R hx
  have F2' : AgreeOn (leftSet S N ∩ rightSet S N) (wderiv (imbW S) sk)
      (iv * G - MvPowerSeries.C (-(((k : ℂ) - 1) * x.1)) * sk -
        MvPowerSeries.C ((k : ℂ) - 1) * β * sk) := by
    refine (AgreeOn.of_eq ?_).trans ((F2.sub (AgreeOn.refl _ _)).sub (AgreeOn.refl _ _))
    ring
  set J := leftSet S N ∩ rightSet S N
  have E1 : AgreeOn J
      (wderiv (imbW S) tk + (β - MvPowerSeries.C x.1) * (MvPowerSeries.C (k : ℂ) * tk) +
        MvPowerSeries.C x.1 * tk - (b' * tk + G))
      (wderiv (imbW S) t1 * sk + t1 * wderiv (imbW S) sk +
        (β - MvPowerSeries.C x.1) * (MvPowerSeries.C (k : ℂ) * (t1 * sk)) +
        MvPowerSeries.C x.1 * (t1 * sk) - (b' * (t1 * sk) + G)) := by
    rw [← wderiv_mul hw]
    exact (((F1.wderiv (imbW S)).add ((AgreeOn.refl J _).mul hJ ((AgreeOn.refl J _).mul hJ F1))).add
      ((AgreeOn.refl J _).mul hJ F1)).sub (((AgreeOn.refl J _).mul hJ F1).add (AgreeOn.refl J _))
  have E2 : AgreeOn J
      (wderiv (imbW S) t1 * sk + t1 * wderiv (imbW S) sk +
        (β - MvPowerSeries.C x.1) * (MvPowerSeries.C (k : ℂ) * (t1 * sk)) +
        MvPowerSeries.C x.1 * (t1 * sk) - (b' * (t1 * sk) + G))
      ((b' - β) * t1 * sk + t1 * (iv * G - MvPowerSeries.C (-(((k : ℂ) - 1) * x.1)) * sk -
          MvPowerSeries.C ((k : ℂ) - 1) * β * sk) +
        (β - MvPowerSeries.C x.1) * (MvPowerSeries.C (k : ℂ) * (t1 * sk)) +
        MvPowerSeries.C x.1 * (t1 * sk) - (b' * (t1 * sk) + G)) :=
    ((((F4.mul hJ (AgreeOn.refl J sk)).add ((AgreeOn.refl J t1).mul hJ F2')).add
      (AgreeOn.refl J _)).add (AgreeOn.refl J _)).sub (AgreeOn.refl J _)
  refine E1.trans (E2.trans (AgreeOn.of_eq ?_))
  simp only [map_neg, map_mul, map_sub, map_natCast, map_one]
  linear_combination G * F3

/-- Output conjugacy `ΔT + (β - c) u T_u + c T - g(T) = 0` through fiber order `M` in the
joint ring. Source: `08-mixed.tex:906–908`. -/
theorem jointT_conjugacy (h : S.damped = true) (R : FastChartRoom S) {N M : ℕ} (hM : 1 ≤ M)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius)) :
    AgreeOn (fiberSet (leftSet S N ∩ rightSet S N) M)
      (wderiv (frontWeight (imbW S)) (jointT S N x) +
        liftF (ser (jointBeta S N x) - MvPowerSeries.C x.1) * wderiv lastW (jointT S N x) +
        liftF (MvPowerSeries.C x.1) * jointT S N x -
        vcomp (liftS (fieldSer S x.2.2)) (jointT S N x)) 0 := by
  obtain ⟨hO, hI⟩ := chargeSets_isLowerSet S h N
  have hJ := hO.inter hI
  have hxb : x ∈ fastBaseDomain S N (4 * R.parameterRadius) :=
    mixedFastChartDomain_subset_base S N M _ hx
  have hφ0 : jointGraph S N x 0 = 0 := by simp [jointGraph, leftTrunc, fastGraph_zero]
  have hT0 := constantCoeff_jointT x N
  refine agreeOn_fiberSet_of_slices fun k hk => ?_
  have e0 : slice k (0 : FastSeries (S.left.count + S.right.count + 1)) = 0 :=
    ser_ext fun κ => by rw [cf_slice]; simp [cf]
  rw [e0, slice_sub, slice_add, slice_add, slice_wderiv_front, slice_liftF_mul, slice_liftF_mul,
    slice_wderiv_last]
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · -- graph equation
      rw [slice_zero_vcomp_liftS hT0, jointT, slice_fiberSer, if_pos rfl]
      have hG : AgreeOn (leftSet S N) (ser (jointGraph S N x)) (graphSer S x) := by
        intro ν hν
        rw [cf_ser, graphSer, cf_ser, jointGraph, leftTrunc_of_lt hν]
      have hg := (fastGraph_series S h x hxb).mono
        (Set.inter_subset_left (s := leftSet S N) (t := rightSet S N))
      have hG' := hG.mono (Set.inter_subset_left (s := leftSet S N) (t := rightSet S N))
      have e1 := ((hG'.wderiv (imbW S)).add ((AgreeOn.refl _ (MvPowerSeries.C x.1)).mul hJ hG')).trans
        (hg.trans (AgreeOn.vcomp hJ (fun j => AgreeOn.refl _ _) hG'.symm))
      refine (AgreeOn.of_eq ?_).trans (e1.sub (AgreeOn.refl _
        (vcomp (fieldSer S x.2.2) (ser (jointGraph S N x))))) |>.trans (AgreeOn.of_eq (sub_self _))
      simp only [Nat.cast_zero, map_zero, zero_mul, mul_zero, add_zero]
    · -- linear fiber equation
      rw [slice_one_vcomp_liftS hT0, jointT, slice_fiberSer, slice_fiberSer, if_pos rfl,
        if_neg one_ne_zero]
      have e1 := jointFiber_one_equation h R hx
      have e2 : wderiv (imbW S) (ser (jointFiber S N x 1)) +
          (ser (jointBeta S N x) - MvPowerSeries.C x.1) *
            (MvPowerSeries.C ((1 : ℕ) : ℂ) * ser (jointFiber S N x 1)) +
          MvPowerSeries.C x.1 * ser (jointFiber S N x 1) -
          vcomp (PowerSeries.derivative (fieldSer S x.2.2)) (ser (jointGraph S N x)) *
            ser (jointFiber S N x 1) =
          wderiv (imbW S) (ser (jointFiber S N x 1)) -
            (vcomp (PowerSeries.derivative (fieldSer S x.2.2)) (ser (jointGraph S N x)) -
              ser (jointBeta S N x)) * ser (jointFiber S N x 1) := by
        simp only [Nat.cast_one, map_one]
        ring
      rw [e2]
      exact (e1.sub (AgreeOn.refl _ _)).trans (AgreeOn.of_eq (sub_self _))
  · -- reduced fiber equations
    rw [jointT, slice_vcomp_fiberSer_decomp hφ0 _ _ (by omega), slice_fiberSer, if_neg (by omega)]
    exact jointFiber_relation h R hk2 hk hx

end Hilbert16.MixedLayers
