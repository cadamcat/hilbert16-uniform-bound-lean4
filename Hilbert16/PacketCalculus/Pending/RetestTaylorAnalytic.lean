import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Pending.RetestExtractionIdentity
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.PacketCalculus.AnalyticArrayCoefficient
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayTransport
import Hilbert16.Retest.ArrayTransportAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.ChartComposition
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.DerivativeSupport
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.HomogeneousTaylor
import Hilbert16.Retest.IncrementAlphabet
import Hilbert16.Retest.InsertionTransport
import Hilbert16.Retest.JetProduct
import Hilbert16.Retest.JetSymmetry
import Hilbert16.Retest.MixedTaylorCoefficients
import Hilbert16.Retest.OrdinaryGerm
import Hilbert16.Retest.PositiveTaylorComposition
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.ProductFiber
import Hilbert16.Retest.RefinementExtraction
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorAlgebra
import Hilbert16.Retest.TaylorGerm
import Hilbert16.Retest.TupleRegrouping
import Hilbert16.Retest.WordRegrouping
import Hilbert16.Retest.WordSeries
import Hilbert16.Retest.WordShuffle
/-! # Finite Taylor extraction commutes with analytic substitution -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

open scoped BigOperators Pointwise

/-! ### Section A: Complex chart Taylor transport and germ evaluation -/

private def toGerm {Context : Type*} {c : Retest.OrdinaryChart Context} :
    ComplexChartGerm c →+* Germ (𝓝 c.point) ℂ :=
  (complexAnalyticGermSubring c.point).subtype.comp (ComplexChartGerm.ringEquiv c).toRingHom

private theorem toGerm_injective {Context : Type*} {c : Retest.OrdinaryChart Context} :
    Function.Injective (@toGerm Context c) := by
  intro x y h
  exact ComplexChartGerm.ext (Subtype.ext h)

@[simp]
private theorem toGerm_mk {Context : Type*} {c : Retest.OrdinaryChart Context}
    (g : ComplexOrdinaryGerm c.point) :
    toGerm (⟨g⟩ : ComplexChartGerm c) = (g : Germ (𝓝 c.point) ℂ) := rfl

@[simp]
private theorem toGerm_ofFun {Context : Type*} {c : Retest.OrdinaryChart Context}
    (f : (Fin c.dimension → ℝ) → ℂ) (hf : AnalyticAt ℝ f c.point) :
    toGerm (ComplexChartGerm.ofFun f hf) = (f : Germ (𝓝 c.point) ℂ) := rfl

@[simp]
private theorem toGerm_chartConstant {Context : Type*} (c : Retest.OrdinaryChart Context) (z : ℂ) :
    toGerm (chartConstant c z) = ((fun _ : Fin c.dimension → ℝ => z) : Germ (𝓝 c.point) ℂ) := rfl

private theorem toGerm_pullback_ofFun {Context : Type*} {c d : Retest.OrdinaryChart Context}
    (φ : Retest.OrdinaryChartMap c d)
    (f : (Fin d.dimension → ℝ) → ℂ) (hf : AnalyticAt ℝ f d.point) :
    toGerm (ComplexChartMap.pullback φ (ComplexChartGerm.ofFun f hf)) =
      ((fun y => f (φ.toFun y)) : Germ (𝓝 c.point) ℂ) := rfl

private def chartConstantHom {Context : Type*} (c : Retest.OrdinaryChart Context) :
    ℂ →+* ComplexChartGerm c where
  toFun z := chartConstant c z
  map_zero' := by
    apply toGerm_injective
    rw [map_zero]
    rfl
  map_one' := by
    apply toGerm_injective
    rw [map_one]
    rfl
  map_add' z w := by
    apply toGerm_injective
    rw [map_add]
    rfl
  map_mul' z w := by
    apply toGerm_injective
    rw [map_mul]
    rfl

private def constantRealHom {Context : Type*} (c : Retest.OrdinaryChart Context) :
    ℝ →+* ComplexChartGerm c :=
  (chartConstantHom c).comp Complex.ofRealHom

private theorem coordinateDerivative_mul {Context : Type*} {c : Retest.OrdinaryChart Context}
    (i : Fin c.dimension) (f g : ComplexChartGerm c) :
    ComplexChartGerm.coordinateDerivative i (f * g) =
      ComplexChartGerm.coordinateDerivative i f * g +
        f * ComplexChartGerm.coordinateDerivative i g := by
  apply ComplexChartGerm.ext
  exact ComplexOrdinaryGerm.directionalDerivative_mul _ f.germ g.germ

private theorem complex_directionalDerivative_comm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : E} (v w : E) (f : ComplexOrdinaryGerm x) :
    ComplexOrdinaryGerm.directionalDerivative v
        (ComplexOrdinaryGerm.directionalDerivative w f) =
      ComplexOrdinaryGerm.directionalDerivative w
        (ComplexOrdinaryGerm.directionalDerivative v f) := by
  apply ComplexOrdinaryGerm.ext_parts
  · simp only [ComplexOrdinaryGerm.realPart_derivative,
      Retest.OrdinaryGerm.directionalDerivative_comm]
  · simp only [ComplexOrdinaryGerm.imagPart_derivative,
      Retest.OrdinaryGerm.directionalDerivative_comm]

private theorem cplx_coordinateDerivative_comm {Context : Type*} {c : Retest.OrdinaryChart Context}
    (i j : Fin c.dimension) (f : ComplexChartGerm c) :
    ComplexChartGerm.coordinateDerivative i (ComplexChartGerm.coordinateDerivative j f) =
      ComplexChartGerm.coordinateDerivative j (ComplexChartGerm.coordinateDerivative i f) := by
  apply ComplexChartGerm.ext
  exact complex_directionalDerivative_comm _ _ f.germ

private theorem iteratedJet_append {Context : Type*} {c : Retest.OrdinaryChart Context}
    (word tail : List (Fin c.dimension)) (f : ComplexChartGerm c) :
    ComplexChartGerm.iteratedJet (word ++ tail) f =
      ComplexChartGerm.iteratedJet word (ComplexChartGerm.iteratedJet tail f) := by
  induction word with
  | nil => rfl
  | cons i word ih =>
      change ComplexChartGerm.coordinateDerivative i (ComplexChartGerm.iteratedJet (word ++ tail) f) = _
      rw [ih]
      rfl

private theorem cplx_iteratedJet_perm {Context : Type*} {c : Retest.OrdinaryChart Context}
    {word tail : List (Fin c.dimension)} (h : word.Perm tail) (f : ComplexChartGerm c) :
    ComplexChartGerm.iteratedJet word f = ComplexChartGerm.iteratedJet tail f := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
      change ComplexChartGerm.coordinateDerivative x (ComplexChartGerm.iteratedJet _ f) =
        ComplexChartGerm.coordinateDerivative x (ComplexChartGerm.iteratedJet _ f)
      rw [ih]
  | swap x y l =>
      change ComplexChartGerm.coordinateDerivative y
          (ComplexChartGerm.coordinateDerivative x (ComplexChartGerm.iteratedJet l f)) =
        ComplexChartGerm.coordinateDerivative x
          (ComplexChartGerm.coordinateDerivative y (ComplexChartGerm.iteratedJet l f))
      rw [cplx_coordinateDerivative_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem cplx_iteratedJet_coordinateDerivative {Context : Type*}
    {c : Retest.OrdinaryChart Context}
    (word : List (Fin c.dimension)) (i : Fin c.dimension) (f : ComplexChartGerm c) :
    ComplexChartGerm.iteratedJet word (ComplexChartGerm.coordinateDerivative i f) =
      ComplexChartGerm.coordinateDerivative i (ComplexChartGerm.iteratedJet word f) := by
  have hp : (word ++ [i]).Perm ([i] ++ word) := List.perm_append_comm
  have hj := cplx_iteratedJet_perm hp f
  rw [iteratedJet_append, iteratedJet_append] at hj
  exact hj

private def complexUnnormalizedTaylorJet {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m : ℕ} (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c)) :
    List (Retest.FlagExponent m) → (ComplexChartGerm d →+ ComplexChartGerm c)
  | [] => ComplexChartMap.pullback φ
  | a :: word =>
      { toFun f := ∑ i : Fin d.dimension, (increment i).coeff a *
          complexUnnormalizedTaylorJet φ increment word
            (ComplexChartGerm.coordinateDerivativeHom i f)
        map_zero' := by simp
        map_add' f g := by simp only [map_add, mul_add, Finset.sum_add_distrib] }

@[simp]
private theorem complexUnnormalizedTaylorJet_nil {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m : ℕ} (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (f : ComplexChartGerm d) :
    complexUnnormalizedTaylorJet φ increment [] f = ComplexChartMap.pullback φ f := rfl

@[simp]
private theorem complexUnnormalizedTaylorJet_cons {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (a : Retest.FlagExponent m) (word : List (Retest.FlagExponent m)) (f : ComplexChartGerm d) :
    complexUnnormalizedTaylorJet φ increment (a :: word) f =
      ∑ i : Fin d.dimension, (increment i).coeff a *
        complexUnnormalizedTaylorJet φ increment word (ComplexChartGerm.coordinateDerivativeHom i f) :=
  rfl

private theorem sum_list_map {α : Type*} {β : Type*} {R : Type*}
    [Fintype α] [AddCommMonoid R] (l : List β) (F : α → β → R) :
    (∑ i, (l.map (F i)).sum) = (l.map (fun p => ∑ i, F i p)).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp [Finset.sum_add_distrib, ih]

private theorem complexUnnormalizedTaylorJet_mul {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (word : List (Retest.FlagExponent m)) (f g : ComplexChartGerm d) :
    complexUnnormalizedTaylorJet φ increment word (f * g) =
      ((Retest.derivativePartitions word).map (fun p =>
        complexUnnormalizedTaylorJet φ increment p.1 f *
          complexUnnormalizedTaylorJet φ increment p.2 g)).sum := by
  induction word generalizing f g with
  | nil =>
      simp only [complexUnnormalizedTaylorJet_nil, Retest.derivativePartitions, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_mul]
  | cons a word ih =>
      rw [complexUnnormalizedTaylorJet_cons]
      have hd (i : Fin d.dimension) :
          ComplexChartGerm.coordinateDerivativeHom i (f * g) =
            ComplexChartGerm.coordinateDerivativeHom i f * g +
              f * ComplexChartGerm.coordinateDerivativeHom i g :=
        coordinateDerivative_mul i f g
      simp only [hd, map_add, ih, mul_add, Finset.sum_add_distrib]
      simp only [Retest.derivativePartitions, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, complexUnnormalizedTaylorJet_cons, Finset.sum_mul, Finset.mul_sum]
      simp only [← List.sum_map_mul_left, sum_list_map, mul_assoc]
      simp only [mul_left_comm]

private theorem complexUnnormalizedTaylorJet_eq_sum {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (word : List (Retest.FlagExponent m)) (f : ComplexChartGerm d) :
    complexUnnormalizedTaylorJet φ increment word f =
      ∑ assignment : Fin word.length → Fin d.dimension,
        (∏ i, (increment (assignment i)).coeff (word.get i)) *
          ComplexChartMap.pullback φ (ComplexChartGerm.iteratedJet (List.ofFn assignment) f) := by
  classical
  induction word generalizing f with
  | nil =>
      simp [ComplexChartGerm.iteratedJet]
  | cons a word ih =>
      rw [complexUnnormalizedTaylorJet_cons]
      simp_rw [ih, Finset.mul_sum]
      calc
        _ = ∑ p : Fin d.dimension × (Fin word.length → Fin d.dimension),
            (increment p.1).coeff a *
              ((∏ i, (increment (p.2 i)).coeff (word.get i)) *
                ComplexChartMap.pullback φ (ComplexChartGerm.iteratedJet (List.ofFn p.2)
                  (ComplexChartGerm.coordinateDerivativeHom p.1 f))) := by
          rw [Fintype.sum_prod_type]
        _ = _ := by
          apply Fintype.sum_equiv
            (Fin.consEquiv (fun _ : Fin (word.length + 1) => Fin d.dimension))
          intro p
          have hprod :
              (∏ i : Fin (a :: word).length,
                (increment ((Fin.cons p.1 p.2 : Fin (word.length + 1) → Fin d.dimension) i)).coeff
                  ((a :: word).get i)) =
              (increment p.1).coeff a * ∏ i, (increment (p.2 i)).coeff (word.get i) := by
            change (∏ i : Fin (word.length + 1),
              (increment ((Fin.cons p.1 p.2 : Fin (word.length + 1) → Fin d.dimension) i)).coeff
                ((a :: word).get i)) = _
            rw [Fin.prod_univ_succ]
            rfl
          simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_cons, hprod]
          change (increment p.1).coeff a *
            ((∏ i, (increment (p.2 i)).coeff (word.get i)) *
              ComplexChartMap.pullback φ (ComplexChartGerm.iteratedJet (List.ofFn p.2)
                (ComplexChartGerm.coordinateDerivative p.1 f))) =
            ((increment p.1).coeff a * ∏ i, (increment (p.2 i)).coeff (word.get i)) *
              ComplexChartMap.pullback φ (ComplexChartGerm.coordinateDerivative p.1
                (ComplexChartGerm.iteratedJet (List.ofFn p.2) f))
          rw [cplx_iteratedJet_coordinateDerivative, mul_assoc]

private theorem coordinateTaylorJet_eq_normalization_mul {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (word : List (Retest.FlagExponent m)) (f : ComplexChartGerm d) :
    coordinateTaylorJet φ increment word f =
      chartConstant c ((word.length.factorial : ℂ)⁻¹) *
        complexUnnormalizedTaylorJet φ increment word f := by
  change (AddMonoidHom.eval f) (coordinateTaylorJet φ increment word) = _
  unfold coordinateTaylorJet
  rw [map_sum]
  change (∑ slots, (chartConstant c ((word.length.factorial : ℂ)⁻¹) *
    ∏ i, (increment (slots i)).coeff (word.get i)) *
    ComplexChartMap.pullback φ (ComplexChartGerm.iteratedJet (List.ofFn slots) f)) = _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [complexUnnormalizedTaylorJet_eq_sum]

private theorem chartConstant_factorial_mul_coordinateTaylorJet {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (word : List (Retest.FlagExponent m)) (f : ComplexChartGerm d) :
    chartConstant c (word.length.factorial : ℂ) * coordinateTaylorJet φ increment word f =
      complexUnnormalizedTaylorJet φ increment word f := by
  rw [coordinateTaylorJet_eq_normalization_mul, ← mul_assoc]
  have hnz : (word.length.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 : chartConstant c (word.length.factorial : ℂ) *
      chartConstant c ((word.length.factorial : ℂ)⁻¹) = 1 := by
    change chartConstantHom c (word.length.factorial : ℂ) *
      chartConstantHom c ((word.length.factorial : ℂ)⁻¹) = 1
    rw [← map_mul (chartConstantHom c), mul_inv_cancel₀ hnz, map_one (chartConstantHom c)]
  rw [h1, one_mul]

private theorem coordinateTaylorJet_mul {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (word : List (Retest.FlagExponent m)) (f g : ComplexChartGerm d) :
    coordinateTaylorJet φ increment word (f * g) =
      ((Retest.derivativePartitions word).map (fun p =>
        constantRealHom c
          (((p.1.length.factorial : ℝ) * (p.2.length.factorial : ℝ)) /
            (word.length.factorial : ℝ)) *
          (coordinateTaylorJet φ increment p.1 f * coordinateTaylorJet φ increment p.2 g))).sum := by
  rw [coordinateTaylorJet_eq_normalization_mul, complexUnnormalizedTaylorJet_mul,
    ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [← chartConstant_factorial_mul_coordinateTaylorJet φ increment p.1 f,
    ← chartConstant_factorial_mul_coordinateTaylorJet φ increment p.2 g]
  have hreal : constantRealHom c
      (((p.1.length.factorial : ℝ) * (p.2.length.factorial : ℝ)) / (word.length.factorial : ℝ)) =
      chartConstant c (((p.1.length.factorial : ℂ) * (p.2.length.factorial : ℂ)) /
        (word.length.factorial : ℂ)) := by
    change chartConstantHom c (Complex.ofRealHom _) = chartConstantHom c _
    congr 1
    simp only [map_div₀, map_mul, map_natCast]
  rw [hreal]
  change (chartConstantHom c) ((word.length.factorial : ℂ)⁻¹) *
    ((chartConstantHom c) (p.1.length.factorial : ℂ) * (coordinateTaylorJet φ increment p.1) f *
      ((chartConstantHom c) (p.2.length.factorial : ℂ) * (coordinateTaylorJet φ increment p.2) g)) =
    (chartConstantHom c) (((p.1.length.factorial : ℂ) * (p.2.length.factorial : ℂ)) /
      (word.length.factorial : ℂ)) *
      ((coordinateTaylorJet φ increment p.1) f * (coordinateTaylorJet φ increment p.2) g)
  rw [div_eq_mul_inv, map_mul (chartConstantHom c), map_mul (chartConstantHom c)]
  ring

private theorem sum_coordinateTaylorJet_mul {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    {B : Set (Retest.FlagExponent m)} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b) (g : Retest.FlagExponent m) (f h : ComplexChartGerm d) :
    (∑ word ∈ (Retest.finite_coefficientWords hB.isPWO hpos g).toFinset,
      coordinateTaylorJet φ increment word (f * h)) =
      ∑ p ∈ (Retest.finite_pairedCoefficientWords hB.isPWO hpos g).toFinset,
        coordinateTaylorJet φ increment p.1 f * coordinateTaylorJet φ increment p.2 h := by
  simp_rw [coordinateTaylorJet_mul]
  exact Retest.normalized_partition_regroup hB.isPWO hpos g
    (constantRealHom c)
    (fun p => coordinateTaylorJet φ increment p.1 f * coordinateTaylorJet φ increment p.2 h)

private theorem complexTransport_mul {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    {B : Set (Retest.FlagExponent m)} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (a b : Retest.CoefficientArray m (ComplexChartGerm d)) :
    (a * b).transport hB hpos (fun p => coordinateTaylorJet φ increment p.2) =
      a.transport hB hpos (fun p => coordinateTaylorJet φ increment p.2) *
        b.transport hB hpos (fun p => coordinateTaylorJet φ increment p.2) := by
  classical
  let A := Function.support a.coeff
  let C := Function.support b.coeff
  have hA : Retest.PrefixLeftFinite A := a.prefixLeftFinite
  have hC : Retest.PrefixLeftFinite C := b.prefixLeftFinite
  have hS := hB.addSubmonoid_closure hpos
  let jet (word : List (Retest.FlagExponent m)) : ComplexChartGerm d →+ ComplexChartGerm c :=
    coordinateTaylorJet φ increment word
  let weight (p : (Retest.FlagExponent m × List (Retest.FlagExponent m)) ×
      (Retest.FlagExponent m × List (Retest.FlagExponent m))) : ComplexChartGerm c :=
    jet p.1.2 (a.coeff p.1.1) * jet p.2.2 (b.coeff p.2.1)
  apply Retest.CoefficientArray.ext
  funext g
  have hsource : ((a * b).transport hB hpos (fun p => jet p.2)).coeff g =
      ∑ p ∈ (Retest.finite_productCoefficientFiber hA hC hB hpos g).toFinset, weight p := by
    have hbound := Retest.CoefficientArray.transport_coeff_of_support_subset (a * b)
      (hA.add hC) hB hpos (fun p => jet p.2)
      (Retest.CoefficientArray.support_mul_subset a b)
    change ((a * b).transport hB hpos (fun p => jet p.2)).coeff g = _
    rw [congrFun hbound g]
    change Retest.extractTaylorCoefficient (hA.add hC) hB hpos
      (fun p => jet p.2 ((a * b).coeff p.1)) g = _
    rw [Retest.extractTaylorCoefficient_grouped (hA.add hC) hB hpos
      (fun p => jet p.2 ((a * b).coeff p.1)) g,
      Retest.sum_productCoefficientFiber_raw_grouped hA hC hB hpos g weight]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only
    rw [Retest.CoefficientArray.coeff_mul_of_support_subset a b hA hC Set.Subset.rfl
      Set.Subset.rfl k.1]
    simp only [map_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro raw _
    exact sum_coordinateTaylorJet_mul φ increment hB hpos k.2 (a.coeff raw.1) (b.coeff raw.2)
  have htarget : (a.transport hB hpos (fun p => jet p.2) *
      b.transport hB hpos (fun p => jet p.2)).coeff g =
      ∑ p ∈ (Retest.finite_productCoefficientFiber hA hC hB hpos g).toFinset, weight p := by
    rw [Retest.CoefficientArray.coeff_mul_of_support_subset
      (a.transport hB hpos (fun p => jet p.2))
      (b.transport hB hpos (fun p => jet p.2)) (hA.add hS) (hC.add hS)
      (a.support_transport_subset hB hpos (fun p => jet p.2))
      (b.support_transport_subset hB hpos (fun p => jet p.2)) g]
    rw [Retest.sum_productCoefficientFiber_grouped hA hC hB hpos g weight]
    apply Finset.sum_congr rfl
    intro k _
    change Retest.extractTaylorCoefficient hA hB hpos
        (fun p => jet p.2 (a.coeff p.1)) k.1 *
      Retest.extractTaylorCoefficient hC hB hpos
        (fun p => jet p.2 (b.coeff p.1)) k.2 = _
    unfold Retest.extractTaylorCoefficient
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, weight]
  exact hsource.trans htarget.symm

private theorem coordinateDerivative_chartConstant {Context : Type*}
    (c : Retest.OrdinaryChart Context) (i : Fin c.dimension) (z : ℂ) :
    ComplexChartGerm.coordinateDerivative i (chartConstant c z) = 0 := by
  apply ComplexChartGerm.ext
  apply Subtype.ext
  change (ComplexOrdinaryGerm.directionalDerivative (Pi.single i 1)
    (ComplexOrdinaryGerm.ofFun (fun _ => z) analyticAt_const)).val = 0
  rw [ComplexOrdinaryGerm.directionalDerivative_ofFun]
  have h : (fun w : Fin c.dimension → ℝ =>
      fderiv ℝ (fun _ : Fin c.dimension → ℝ => z) w (Pi.single i 1)) = 0 := by
    ext w
    rw [fderiv_const_apply]
    rfl
  rw [h]
  rfl

private theorem pullback_chartConstant {Context : Type*}
    {c d : Retest.OrdinaryChart Context} (φ : Retest.OrdinaryChartMap c d) (z : ℂ) :
    ComplexChartMap.pullback φ (chartConstant d z) = chartConstant c z := by
  apply ComplexChartGerm.ext
  change ComplexOrdinaryGerm.pullback φ.toFun φ.analytic φ.map_point
    (ComplexOrdinaryGerm.ofFun (fun _ => z) analyticAt_const) =
      ComplexOrdinaryGerm.ofFun (fun _ => z) analyticAt_const
  rw [ComplexOrdinaryGerm.pullback_ofFun]
  rfl

private theorem complexUnnormalizedTaylorJet_chartConstant {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (inc : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (word : List (Retest.FlagExponent m)) (z : ℂ) :
    complexUnnormalizedTaylorJet φ inc word (chartConstant d z) =
      if word = [] then chartConstant c z else 0 := by
  cases word with
  | nil =>
    simp [pullback_chartConstant]
  | cons a rest =>
    rw [if_neg (List.cons_ne_nil a rest), complexUnnormalizedTaylorJet_cons]
    apply Finset.sum_eq_zero
    intro i _
    change (inc i).coeff a *
      complexUnnormalizedTaylorJet φ inc rest
        (ComplexChartGerm.coordinateDerivative i (chartConstant d z)) = 0
    rw [coordinateDerivative_chartConstant, map_zero, mul_zero]

private theorem coordinateTaylorJet_chartConstant {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (inc : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (word : List (Retest.FlagExponent m)) (z : ℂ) :
    coordinateTaylorJet φ inc word (chartConstant d z) =
      if word = [] then chartConstant c z else 0 := by
  rw [coordinateTaylorJet_eq_normalization_mul, complexUnnormalizedTaylorJet_chartConstant]
  split_ifs with hw
  · subst hw
    simp only [List.length_nil, Nat.factorial_zero, Nat.cast_one, inv_one]
    change chartConstantHom c 1 * chartConstant c z = chartConstant c z
    rw [map_one, one_mul]
  · rw [mul_zero]

private theorem refine_mul {Context : Type*} {d : Retest.OrdinaryChart Context}
    {m m' : ℕ} (e : Retest.FlagInsertion m m')
    (u v : Retest.CoefficientArray m (ComplexChartGerm d)) :
    (u * v).refine e = u.refine e * v.refine e := by
  apply Retest.CoefficientArray.toHahnSeries_injective
  simp only [Retest.CoefficientArray.toHahnSeries_refine,
    Retest.CoefficientArray.toHahnSeries_mul, map_mul]

private theorem refine_add {Context : Type*} {d : Retest.OrdinaryChart Context}
    {m m' : ℕ} (e : Retest.FlagInsertion m m')
    (u v : Retest.CoefficientArray m (ComplexChartGerm d)) :
    (u + v).refine e = u.refine e + v.refine e := by
  apply Retest.CoefficientArray.toHahnSeries_injective
  simp only [Retest.CoefficientArray.toHahnSeries_refine,
    Retest.CoefficientArray.toHahnSeries_add, map_add]

private theorem refine_constantHom {m m' : ℕ} {R : Type*} [Ring R]
    (e : Retest.FlagInsertion m m') (r : R) :
    (Retest.CoefficientArray.constantHom m R r).refine e =
      Retest.CoefficientArray.constantHom m' R r := by
  apply Retest.CoefficientArray.ext
  funext μ
  change Function.extend e.map (fun ν => (Retest.CoefficientArray.constantHom m R r).coeff ν) 0 μ =
    (Retest.CoefficientArray.constantHom m' R r).coeff μ
  simp only [Retest.CoefficientArray.coeff_constantHom]
  have hinj : Function.Injective e.map := e.orderEmbedding.injective
  by_cases hμ : μ = 0
  · subst μ
    have h0 : (0 : Retest.FlagExponent m') = e.map 0 := (map_zero e.addMonoidHom).symm
    rw [h0, hinj.extend_apply]
    simp
  · rw [if_neg hμ]
    by_cases hrange : ∃ ν, e.map ν = μ
    · obtain ⟨ν, rfl⟩ := hrange
      rw [hinj.extend_apply]
      have hν : ν ≠ 0 := by
        rintro rfl
        exact hμ (map_zero e.addMonoidHom)
      simp [hν]
    · exact Function.extend_apply' _ _ _ hrange

private def insTransport {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m m' : ℕ} (e : Retest.FlagInsertion m m') (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (X : Retest.CoefficientArray m (ComplexChartGerm d)) :
    Retest.CoefficientArray m' (ComplexChartGerm c) :=
  (X.refine e).transport hB hpos (fun p => coordinateTaylorJet φ inc p.2)

private theorem insTransport_zero {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m m' : ℕ} (e : Retest.FlagInsertion m m') (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c)) :
    insTransport e φ hB hpos inc 0 = 0 := by
  have h0 : (0 : Retest.CoefficientArray m (ComplexChartGerm d)).refine e = 0 := by
    apply Retest.CoefficientArray.toHahnSeries_injective
    simp [Retest.CoefficientArray.toHahnSeries_refine]
  unfold insTransport
  rw [h0]
  exact map_zero (Retest.CoefficientArray.transportHom hB hpos (fun p => coordinateTaylorJet φ inc p.2))

private theorem insTransport_add {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m m' : ℕ} (e : Retest.FlagInsertion m m') (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (X Y : Retest.CoefficientArray m (ComplexChartGerm d)) :
    insTransport e φ hB hpos inc (X + Y) =
      insTransport e φ hB hpos inc X + insTransport e φ hB hpos inc Y := by
  unfold insTransport
  rw [refine_add]
  exact map_add (Retest.CoefficientArray.transportHom hB hpos (fun p => coordinateTaylorJet φ inc p.2))
    _ _

private theorem insTransport_mul {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m m' : ℕ} (e : Retest.FlagInsertion m m') (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (X Y : Retest.CoefficientArray m (ComplexChartGerm d)) :
    insTransport e φ hB hpos inc (X * Y) =
      insTransport e φ hB hpos inc X * insTransport e φ hB hpos inc Y := by
  unfold insTransport
  rw [refine_mul]
  exact complexTransport_mul φ inc hB hpos _ _

private theorem insTransport_sum {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m m' : ℕ} {ι : Type*} (e : Retest.FlagInsertion m m') (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (s : Finset ι) (f : ι → Retest.CoefficientArray m (ComplexChartGerm d)) :
    insTransport e φ hB hpos inc (∑ i ∈ s, f i) =
      ∑ i ∈ s, insTransport e φ hB hpos inc (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact insTransport_zero e φ hB hpos inc
  | @insert i s hi ih => simp only [Finset.sum_insert hi, insTransport_add, ih]

private def cplxTaylorGerm {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m' : ℕ} (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (f : ComplexChartGerm d) :
    Retest.CoefficientArray m' (ComplexChartGerm c) :=
  (Retest.CoefficientArray.constantHom m' (ComplexChartGerm d) f).transport
    hB hpos (fun p => coordinateTaylorJet φ inc p.2)

private theorem insTransport_constantHom {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m m' : ℕ} (e : Retest.FlagInsertion m m') (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (f : ComplexChartGerm d) :
    insTransport e φ hB hpos inc (Retest.CoefficientArray.constantHom m (ComplexChartGerm d) f) =
      cplxTaylorGerm φ hB hpos inc f := by
  unfold insTransport cplxTaylorGerm
  rw [refine_constantHom]

private theorem insTransport_one {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m m' : ℕ} (e : Retest.FlagInsertion m m') (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c)) :
    insTransport e φ hB hpos inc 1 = cplxTaylorGerm φ hB hpos inc 1 := by
  rw [← map_one (Retest.CoefficientArray.constantHom m (ComplexChartGerm d))]
  exact insTransport_constantHom e φ hB hpos inc 1

private theorem cplxTaylorGerm_mul {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m' : ℕ} (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (f g : ComplexChartGerm d) :
    cplxTaylorGerm φ hB hpos inc (f * g) =
      cplxTaylorGerm φ hB hpos inc f * cplxTaylorGerm φ hB hpos inc g := by
  unfold cplxTaylorGerm
  rw [map_mul]
  exact complexTransport_mul φ inc hB hpos _ _

private theorem cplxTaylorGerm_coeff {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m' : ℕ} (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (f : ComplexChartGerm d) (g : Retest.FlagExponent m') :
    (cplxTaylorGerm φ hB hpos inc f).coeff g =
      ∑ word ∈ (Retest.finite_coefficientWords hB.isPWO hpos g).toFinset,
        coordinateTaylorJet φ inc word f := by
  classical
  have hbound := Retest.CoefficientArray.transport_coeff_of_support_subset
    (Retest.CoefficientArray.constantHom m' (ComplexChartGerm d) f)
    (Retest.PrefixLeftFinite.of_finite (Set.finite_singleton (0 : Retest.FlagExponent m')))
    hB hpos (fun p => coordinateTaylorJet φ inc p.2)
    (Retest.CoefficientArray.support_constantHom_subset f)
  change ((Retest.CoefficientArray.constantHom m' (ComplexChartGerm d) f).transport hB
    hpos (fun p => coordinateTaylorJet φ inc p.2)).coeff g = _
  rw [congrFun hbound g]
  change Retest.extractTaylorCoefficient
    (Retest.PrefixLeftFinite.of_finite (Set.finite_singleton (0 : Retest.FlagExponent m')))
    hB hpos
    (fun p => coordinateTaylorJet φ inc p.2
      ((Retest.CoefficientArray.constantHom m' (ComplexChartGerm d) f).coeff p.1)) g = _
  unfold Retest.extractTaylorCoefficient
  apply Finset.sum_bij (fun p _ => p.2)
  · intro p hp
    have hp' : p ∈ Retest.taylorCoefficientFiber {0} B g := by simpa using hp
    have hz : p.1 = 0 := hp'.1
    have hw : p.2 ∈ Retest.coefficientWords B g :=
      ⟨hp'.2.1, by simpa only [hz, zero_add] using hp'.2.2⟩
    simpa using hw
  · intro p hp q hq hpq
    have hp' : p ∈ Retest.taylorCoefficientFiber {0} B g := by simpa using hp
    have hq' : q ∈ Retest.taylorCoefficientFiber {0} B g := by simpa using hq
    exact Prod.ext ((show p.1 = 0 from hp'.1).trans (show q.1 = 0 from hq'.1).symm) hpq
  · intro word hw
    have hw' : word ∈ Retest.coefficientWords B g := by simpa using hw
    have hp : (0, word) ∈ Retest.taylorCoefficientFiber {0} B g :=
      ⟨rfl, hw'.1, by simpa only [zero_add] using hw'.2⟩
    exact ⟨(0, word), by simpa using hp, rfl⟩
  · intro p hp
    have hp' : p ∈ Retest.taylorCoefficientFiber {0} B g := by simpa using hp
    have hz : p.1 = 0 := hp'.1
    rw [Retest.CoefficientArray.coeff_constantHom, if_pos hz]

private theorem cplxTaylorGerm_coeff_zero {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m' : ℕ} (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (f : ComplexChartGerm d) :
    (cplxTaylorGerm φ hB hpos inc f).coeff 0 = ComplexChartMap.pullback φ f := by
  classical
  have hW : (Retest.finite_coefficientWords hB.isPWO hpos 0).toFinset = {[]} := by
    ext word
    simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]
    rw [Retest.coefficientWords_zero hpos]
    rfl
  rw [cplxTaylorGerm_coeff, hW, Finset.sum_singleton,
    coordinateTaylorJet_eq_normalization_mul, complexUnnormalizedTaylorJet_nil]
  simp only [List.length_nil, Nat.factorial_zero, Nat.cast_one, inv_one]
  change chartConstantHom c 1 * ComplexChartMap.pullback φ f = _
  rw [map_one, one_mul]

private theorem support_cplxTaylorGerm_subset {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m' : ℕ} (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (f : ComplexChartGerm d) :
    Function.support (cplxTaylorGerm φ hB hpos inc f).coeff ⊆
      (AddSubmonoid.closure B : Set (Retest.FlagExponent m')) := by
  intro g hg
  have hbound := (Retest.CoefficientArray.constantHom m' (ComplexChartGerm d) f).support_transport_subset
    hB hpos (fun p => coordinateTaylorJet φ inc p.2)
  rcases hbound hg with ⟨raw, hr, tail, hi, rfl⟩
  have hz : raw = 0 := Retest.CoefficientArray.support_constantHom_subset f hr
  simpa only [hz, zero_add] using hi

private theorem cplxTaylorGerm_chartConstant {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m' : ℕ} (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (z : ℂ) :
    cplxTaylorGerm φ hB hpos inc (chartConstant d z) =
      Retest.CoefficientArray.constantHom m' (ComplexChartGerm c) (chartConstant c z) := by
  classical
  apply Retest.CoefficientArray.ext
  funext g
  by_cases hg : g = 0
  · subst g
    rw [cplxTaylorGerm_coeff_zero, pullback_chartConstant,
      Retest.CoefficientArray.coeff_constantHom, if_pos rfl]
  · rw [cplxTaylorGerm_coeff, Retest.CoefficientArray.coeff_constantHom, if_neg hg]
    apply Finset.sum_eq_zero
    intro word hw
    have hw' : word ∈ Retest.coefficientWords B g := by simpa using hw
    have hne : word ≠ [] := by
      rintro rfl
      exact hg hw'.2.symm
    rw [coordinateTaylorJet_chartConstant, if_neg hne]

private theorem insTransport_prod {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m m' : ℕ} {ι : Type*} (e : Retest.FlagInsertion m m') (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (s : Finset ι) (f : ι → Retest.CoefficientArray m (ComplexChartGerm d)) :
    insTransport e φ hB hpos inc (∏ i ∈ s, f i) =
      ∏ i ∈ s, insTransport e φ hB hpos inc (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have h1 : (1 : ComplexChartGerm d) = chartConstant d 1 := by
      exact (map_one (chartConstantHom d)).symm
    have h1c : (1 : ComplexChartGerm c) = chartConstant c 1 := by
      exact (map_one (chartConstantHom c)).symm
    rw [insTransport_one, h1, cplxTaylorGerm_chartConstant, ← h1c, map_one]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, insTransport_mul, ih]

private theorem complexUnnormalizedTaylorJet_zero_of_not_supported {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m' : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')}
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (hsupp : ∀ β, (∃ j, (inc j).coeff β ≠ 0) → β ∈ B)
    (word : List (Retest.FlagExponent m'))
    (hnot : ¬ (∀ b ∈ word, b ∈ B)) (f : ComplexChartGerm d) :
    complexUnnormalizedTaylorJet φ inc word f = 0 := by
  classical
  rcases not_forall.mp hnot with ⟨a, ha⟩
  rcases not_imp.mp ha with ⟨hmem, haB⟩
  rcases List.mem_iff_get.mp hmem with ⟨k, hk⟩
  rw [complexUnnormalizedTaylorJet_eq_sum]
  apply Finset.sum_eq_zero
  intro assignment _
  have hz : (∏ i, (inc (assignment i)).coeff (word.get i)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    rw [hk]
    by_contra hne
    exact haB (hsupp a ⟨assignment k, hne⟩)
  rw [hz, zero_mul]

private theorem coordinateTaylorJet_zero_of_not_supported {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m' : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')}
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (hsupp : ∀ β, (∃ j, (inc j).coeff β ≠ 0) → β ∈ B)
    (word : List (Retest.FlagExponent m'))
    (hnot : ¬ (∀ b ∈ word, b ∈ B)) (f : ComplexChartGerm d) :
    coordinateTaylorJet φ inc word f = 0 := by
  rw [coordinateTaylorJet_eq_normalization_mul,
    complexUnnormalizedTaylorJet_zero_of_not_supported φ inc hsupp word hnot f, mul_zero]

private theorem cplxTaylorGerm_coeff_upperAlphabet {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m' : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    {B H : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β) (hH : Retest.PrefixLeftFinite H)
    (hposH : ∀ β ∈ H, 0 < β) (hBH : B ⊆ H)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (hsupp : ∀ β, (∃ j, (inc j).coeff β ≠ 0) → β ∈ B)
    (f : ComplexChartGerm d) (g : Retest.FlagExponent m') :
    (cplxTaylorGerm φ hB hpos inc f).coeff g =
      ∑ word ∈ (Retest.finite_coefficientWords hH.isPWO hposH g).toFinset,
        coordinateTaylorJet φ inc word f := by
  classical
  rw [cplxTaylorGerm_coeff]
  apply Finset.sum_subset
  · intro word hw
    have hw' : word ∈ Retest.coefficientWords B g := by simpa using hw
    have hwH : word ∈ Retest.coefficientWords H g :=
      ⟨fun b hb => hBH (hw'.1 b hb), hw'.2⟩
    simpa using hwH
  · intro word hw hnot
    have hw' : word ∈ Retest.coefficientWords H g := by simpa using hw
    apply coordinateTaylorJet_zero_of_not_supported φ inc hsupp word _ f
    intro hletters
    apply hnot
    have hwB : word ∈ Retest.coefficientWords B g := ⟨hletters, hw'.2⟩
    simpa using hwB

private theorem transport_congr' {n : ℕ} {R S : Type*} [AddCommMonoid R] [AddCommMonoid S]
    (a : Retest.CoefficientArray n R) {B B' : Set (Retest.FlagExponent n)}
    (hB : Retest.PrefixLeftFinite B) (hB' : Retest.PrefixLeftFinite B')
    (hpos : ∀ β ∈ B, 0 < β) (hpos' : ∀ β ∈ B', 0 < β)
    (jet jet' : Retest.FlagExponent n × List (Retest.FlagExponent n) → R →+ S)
    (hBB : B = B') (hj : jet = jet') :
    a.transport hB hpos jet = a.transport hB' hpos' jet' := by
  subst hBB
  subst hj
  rfl

private theorem ordinaryMap_ext {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {φ ψ : Retest.OrdinaryChartMap c d} (h : φ.toFun = ψ.toFun) : φ = ψ := by
  obtain ⟨f, fa, fp⟩ := φ
  obtain ⟨g, ga, gp⟩ := ψ
  dsimp only at h
  subst h
  rfl

private theorem apply_eq_refine_transport {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m m' : ℕ} {source : PairedChartArray m d}
    (T : TaylorRetest (c := c) (m' := m') source) (sign : Bool) :
    T.apply sign =
      (((source sign).refine T.insertion).transport (T.increment_left_finite sign)
        (T.increment_positive sign)
        (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2)).coeff := by
  have hc : ((source sign).refine T.insertion).coeff =
      (T.insertion.seriesRingHom (source sign).toHahnSeries).coeff :=
    congrArg HahnSeries.coeff
      (Retest.CoefficientArray.toHahnSeries_refine (source sign) T.insertion)
  have hraw : Function.support ((source sign).refine T.insertion).coeff ⊆ T.rawSupport sign := by
    rw [hc]
    exact T.retained_support sign
  have h := Retest.CoefficientArray.transport_coeff_of_support_subset
    ((source sign).refine T.insertion) (T.raw_left_finite sign) (T.increment_left_finite sign)
    (T.increment_positive sign) (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2)
    hraw
  funext ν
  rw [h]
  change Retest.coefficientTransport (T.raw_left_finite sign) (T.increment_left_finite sign)
      (T.increment_positive sign) (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2)
      (T.insertion.seriesRingHom (source sign).toHahnSeries).coeff ν = _
  rw [← hc]

private theorem apply_eq_insTransport {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m m' : ℕ} {source : PairedChartArray m d}
    (T : TaylorRetest (c := c) (m' := m') source) (sign : Bool)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (e : Retest.FlagInsertion m m') (φ : Retest.OrdinaryChartMap c d)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (hTe : T.insertion = e) (hTφ : T.ordinary = φ) (hTi : T.increment sign = inc)
    (hTB : T.incrementSupport sign = B) :
    T.apply sign = (insTransport e φ hB hpos inc (source sign)).coeff := by
  rw [apply_eq_refine_transport T sign, hTe]
  exact congrArg Retest.CoefficientArray.coeff
    (transport_congr' ((source sign).refine e) (T.increment_left_finite sign) hB
      (T.increment_positive sign) hpos _ _ hTB (by rw [hTφ, hTi]))

private def incArr {m' n o : ℕ} {pt : Space o} (inc : Fin n → PairedArray m' o pt) (sign : Bool)
    (j : Fin n) :
    Retest.CoefficientArray m'
      (ComplexChartGerm ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)) :=
  pairedArrayInChart () (inc j) sign

private def incSupp {m' n o : ℕ} {pt : Space o} (inc : Fin n → PairedArray m' o pt)
    (sign : Bool) : Set (Retest.FlagExponent m') :=
  ⋃ j ∈ (Set.univ : Set (Fin n)), Function.support (incArr inc sign j).coeff

private theorem incSupp_iff {m' n o : ℕ} {pt : Space o} (inc : Fin n → PairedArray m' o pt)
    (sign : Bool) (β : Retest.FlagExponent m') :
    β ∈ incSupp inc sign ↔ ∃ j, (incArr inc sign j).coeff β ≠ 0 := by
  simp only [incSupp, Set.mem_iUnion, Set.mem_univ, exists_true_left, Function.mem_support]

private theorem incSupp_left {m' n o : ℕ} {pt : Space o} (inc : Fin n → PairedArray m' o pt)
    (sign : Bool) : Retest.PrefixLeftFinite (incSupp inc sign) :=
  Retest.PrefixLeftFinite.biUnion Set.finite_univ (fun j _ => (incArr inc sign j).prefixLeftFinite)

private theorem incSupp_pos {m' n o : ℕ} {pt : Space o} (inc : Fin n → PairedArray m' o pt)
    (hinc : ∀ j sign ν, ν ≤ 0 → ((inc j) sign).coeff ν = 0) (sign : Bool) :
    ∀ β ∈ incSupp inc sign, 0 < β := by
  intro β hβ
  obtain ⟨j, hj⟩ := (incSupp_iff inc sign β).mp hβ
  refine not_le.mp fun hle => hj ?_
  apply ComplexChartGerm.ext
  exact (hinc j sign β hle).trans
    (map_zero (ComplexChartGerm.ringEquiv
      ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit))).symm

/-! ### Section B: Holomorphic coordinate jets and first-order real chain rule -/

@[simp]
private theorem analyticCoordinateJet_nil {s : ℕ} (f : ComplexSpace s → ℂ) (w : ComplexSpace s) :
    analyticCoordinateJet [] f w = f w := rfl

@[simp]
private theorem analyticCoordinateJet_cons {s : ℕ} (i : Fin s) (word : List (Fin s))
    (f : ComplexSpace s → ℂ) (w : ComplexSpace s) :
    analyticCoordinateJet (i :: word) f w =
      fderiv ℂ (analyticCoordinateJet word f) w (Pi.single i 1) := rfl

private theorem analyticCoordinateJet_cons_fun {s : ℕ} (i : Fin s) (word : List (Fin s))
    (f : ComplexSpace s → ℂ) :
    analyticCoordinateJet (i :: word) f =
      fun w => fderiv ℂ (analyticCoordinateJet word f) w (Pi.single i 1) := rfl

private theorem analyticCoordinateJet_append {s : ℕ} (w₁ w₂ : List (Fin s))
    (f : ComplexSpace s → ℂ) :
    analyticCoordinateJet (w₁ ++ w₂) f =
      analyticCoordinateJet w₁ (analyticCoordinateJet w₂ f) := by
  induction w₁ with
  | nil => rfl
  | cons i w₁ ih =>
    ext x
    simp only [List.cons_append, analyticCoordinateJet_cons, ih]

private theorem analyticAt_analyticCoordinateJet {s : ℕ} {f : ComplexSpace s → ℂ}
    {x : ComplexSpace s} (hf : AnalyticAt ℂ f x) (word : List (Fin s)) :
    AnalyticAt ℂ (analyticCoordinateJet word f) x := by
  induction word generalizing x with
  | nil => exact hf
  | cons i rest ih =>
    let v : ComplexSpace s := Pi.single i 1
    let L : (ComplexSpace s →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ v
    exact (L.analyticAt _).comp (ih hf).fderiv

private theorem analyticCoordinateJet_swap_at {s : ℕ} {f : ComplexSpace s → ℂ}
    {x : ComplexSpace s} (hf : AnalyticAt ℂ f x) (i j : Fin s) (word : List (Fin s)) :
    analyticCoordinateJet (i :: j :: word) f x =
      analyticCoordinateJet (j :: i :: word) f x := by
  have hg : AnalyticAt ℂ (analyticCoordinateJet word f) x :=
    analyticAt_analyticCoordinateJet hf word
  have heval (a b : ComplexSpace s) :
      fderiv ℂ (fun y => fderiv ℂ (analyticCoordinateJet word f) y b) x a =
        fderiv ℂ (fderiv ℂ (analyticCoordinateJet word f)) x a b := by
    rw [fderiv_clm_apply hg.fderiv.differentiableAt (differentiableAt_const b)]
    simp
  rw [analyticCoordinateJet_cons, analyticCoordinateJet_cons,
    analyticCoordinateJet_cons_fun j word f, analyticCoordinateJet_cons_fun i word f]
  rw [heval (Pi.single i 1) (Pi.single j 1), heval (Pi.single j 1) (Pi.single i 1)]
  exact hg.contDiffAt.isSymmSndFDerivAt_of_omega (Pi.single i 1) (Pi.single j 1)

private theorem analyticCoordinateJet_perm_at {s : ℕ} {w₁ w₂ : List (Fin s)}
    (hp : w₁.Perm w₂) {f : ComplexSpace s → ℂ} {x : ComplexSpace s}
    (hf : AnalyticAt ℂ f x) :
    analyticCoordinateJet w₁ f x = analyticCoordinateJet w₂ f x := by
  induction hp generalizing x with
  | nil => rfl
  | cons i _ ih =>
    have hev : analyticCoordinateJet _ f =ᶠ[𝓝 x] analyticCoordinateJet _ f :=
      hf.eventually_analyticAt.mono fun _ hy => ih hy
    simp only [analyticCoordinateJet_cons, hev.fderiv_eq]
  | swap i j w =>
    exact analyticCoordinateJet_swap_at hf j i w
  | trans _ _ ih₁ ih₂ =>
    exact (ih₁ hf).trans (ih₂ hf)

private theorem analyticCoordinateJet_perm_eventuallyEq {s : ℕ} {w₁ w₂ : List (Fin s)}
    (hp : w₁.Perm w₂) {f : ComplexSpace s → ℂ} {x : ComplexSpace s}
    (hf : AnalyticAt ℂ f x) :
    analyticCoordinateJet w₁ f =ᶠ[𝓝 x] analyticCoordinateJet w₂ f :=
  hf.eventually_analyticAt.mono fun _ hy => analyticCoordinateJet_perm_at hp hy

private theorem analyticAt_limitTuple_coord {m n s : ℕ} {b : Space n}
    (S : Fin s → PairedArray m n b) (ℓ : Space n → ComplexSpace s)
    (hℓ : ∀ i sign, ((((S i) sign).coeff 0 : ComplexOrdinaryGerm b) : Germ (𝓝 b) ℂ) =
      ((fun t => ℓ t i) : Germ (𝓝 b) ℂ))
    (i : Fin s) : AnalyticAt ℝ (fun t => ℓ t i) b := by
  let g : ComplexOrdinaryGerm b := ((S i) true).coeff 0
  have heq : (ComplexOrdinaryGerm.representative g : Germ (𝓝 b) ℂ) =
      ((fun t => ℓ t i) : Germ (𝓝 b) ℂ) :=
    (ComplexOrdinaryGerm.germ_representative g).trans (hℓ i true)
  exact (ComplexOrdinaryGerm.analytic_representative g).congr (Germ.coe_eq.mp heq)

private theorem analyticAt_limitTuple {m n s : ℕ} {b : Space n}
    (S : Fin s → PairedArray m n b) (ℓ : Space n → ComplexSpace s)
    (hℓ : ∀ i sign, ((((S i) sign).coeff 0 : ComplexOrdinaryGerm b) : Germ (𝓝 b) ℂ) =
      ((fun t => ℓ t i) : Germ (𝓝 b) ℂ)) :
    AnalyticAt ℝ ℓ b :=
  analyticAt_pi_iff.mpr (analyticAt_limitTuple_coord S ℓ hℓ)

private def jetGerm {n s : ℕ} {b : Space n}
    (h : ComplexSpace s → ℂ) (ℓ : Space n → ComplexSpace s)
    (hh : AnalyticAt ℂ h (ℓ b)) (hℓA : AnalyticAt ℝ ℓ b)
    (w₀ : List (Fin s)) :
    ComplexChartGerm ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit) :=
  ComplexChartGerm.ofFun (fun t => analyticCoordinateJet w₀ h (ℓ t))
    (((analyticAt_analyticCoordinateJet hh w₀).restrictScalars).comp hℓA)

private def ℓGerm {n s : ℕ} {b : Space n}
    (ℓ : Space n → ComplexSpace s) (hℓ_coord : ∀ i, AnalyticAt ℝ (fun t => ℓ t i) b)
    (i : Fin s) :
    ComplexChartGerm ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit) :=
  ComplexChartGerm.ofFun (fun t => ℓ t i) (hℓ_coord i)

private theorem jetGerm_perm {n s : ℕ} {b : Space n}
    (h : ComplexSpace s → ℂ) (ℓ : Space n → ComplexSpace s)
    (hh : AnalyticAt ℂ h (ℓ b)) (hℓA : AnalyticAt ℝ ℓ b)
    {w₁ w₂ : List (Fin s)} (hp : w₁.Perm w₂) :
    jetGerm h ℓ hh hℓA w₁ = jetGerm h ℓ hh hℓA w₂ := by
  apply toGerm_injective
  simp only [jetGerm]
  apply Germ.coe_eq.mpr
  have hcont : Tendsto ℓ (𝓝 b) (𝓝 (ℓ b)) := hℓA.continuousAt
  exact hcont.eventually (analyticCoordinateJet_perm_eventuallyEq hp hh)

private theorem coordinateDerivative_jetGerm {n s : ℕ} {b : Space n}
    (h : ComplexSpace s → ℂ) (ℓ : Space n → ComplexSpace s)
    (hh : AnalyticAt ℂ h (ℓ b)) (hℓA : AnalyticAt ℝ ℓ b)
    (hℓ_coord : ∀ i, AnalyticAt ℝ (fun t => ℓ t i) b)
    (j : Fin n) (w₀ : List (Fin s)) :
    ComplexChartGerm.coordinateDerivative j (jetGerm h ℓ hh hℓA w₀) =
      ∑ i : Fin s, jetGerm h ℓ hh hℓA (i :: w₀) *
        ComplexChartGerm.coordinateDerivative j (ℓGerm ℓ hℓ_coord i) := by
  apply toGerm_injective
  rw [map_sum]
  change ((fun z => fderiv ℝ (fun t => analyticCoordinateJet w₀ h (ℓ t)) z (Pi.single j 1)) :
      Germ (𝓝 b) ℂ) =
    ∑ i : Fin s,
      ((fun z => analyticCoordinateJet (i :: w₀) h (ℓ z)) : Germ (𝓝 b) ℂ) *
        ((fun z => fderiv ℝ (fun t => ℓ t i) z (Pi.single j 1)) : Germ (𝓝 b) ℂ)
  simp only [← Germ.coe_mul, ← Germ.coe_sum]
  apply Germ.coe_eq.mpr
  have hcont : Tendsto ℓ (𝓝 b) (𝓝 (ℓ b)) := hℓA.continuousAt
  have hjet : AnalyticAt ℂ (analyticCoordinateJet w₀ h) (ℓ b) :=
    analyticAt_analyticCoordinateJet hh w₀
  filter_upwards [hℓA.eventually_analyticAt, hcont.eventually hjet.eventually_analyticAt]
    with z hℓz hgz
  simp only [Finset.sum_apply, Pi.mul_apply]
  have hcomp : fderiv ℝ (fun t => analyticCoordinateJet w₀ h (ℓ t)) z (Pi.single j 1) =
      fderiv ℝ (analyticCoordinateJet w₀ h) (ℓ z) (fderiv ℝ ℓ z (Pi.single j 1)) := by
    exact congrArg (fun L : Space n →L[ℝ] ℂ => L (Pi.single j 1))
      (fderiv_comp z hgz.restrictScalars.differentiableAt hℓz.differentiableAt)
  rw [hcomp, hgz.differentiableAt.fderiv_restrictScalars ℝ]
  set v : ComplexSpace s := fderiv ℝ ℓ z (Pi.single j 1)
  have hv : v = ∑ i : Fin s, v i • Pi.single i (1 : ℂ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  change (fderiv ℂ (analyticCoordinateJet w₀ h) (ℓ z)) v = _
  rw [hv, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(fderiv ℂ (analyticCoordinateJet w₀ h) (ℓ z)).map_smul, smul_eq_mul, mul_comm]
  congr 1
  let proj_i : ComplexSpace s →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have hproj := (proj_i.hasFDerivAt.comp z hℓz.differentiableAt.hasFDerivAt).fderiv
  exact (congrArg (fun L : Space n →L[ℝ] ℂ => L (Pi.single j 1)) hproj).symm

/-! ### Section C: Inductive Faà di Bruno on complexUnnormalizedTaylorJet -/

private theorem J_cons_jetGerm {m' n o s : ℕ} {b : Space n} {pt : Space o}
    (φ : Retest.OrdinaryChartMap
      ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
      ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit))
    (Δ : Fin n → Retest.CoefficientArray m'
      (ComplexChartGerm ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)))
    (h : ComplexSpace s → ℂ) (ℓ : Space n → ComplexSpace s)
    (hh : AnalyticAt ℂ h (ℓ b)) (hℓA : AnalyticAt ℝ ℓ b)
    (hℓ_coord : ∀ i, AnalyticAt ℝ (fun t => ℓ t i) b)
    (a : Retest.FlagExponent m') (w' : List (Retest.FlagExponent m')) (w₀ : List (Fin s)) :
    complexUnnormalizedTaylorJet φ Δ (a :: w') (jetGerm h ℓ hh hℓA w₀) =
      ∑ i : Fin s, ((Retest.derivativePartitions w').map (fun p =>
        complexUnnormalizedTaylorJet φ Δ p.1 (jetGerm h ℓ hh hℓA (i :: w₀)) *
          complexUnnormalizedTaylorJet φ Δ (a :: p.2) (ℓGerm ℓ hℓ_coord i))).sum := by
  rw [complexUnnormalizedTaylorJet_cons]
  have hd (j : Fin n) :
      ComplexChartGerm.coordinateDerivativeHom j (jetGerm h ℓ hh hℓA w₀) =
        ∑ i : Fin s, jetGerm h ℓ hh hℓA (i :: w₀) *
          ComplexChartGerm.coordinateDerivativeHom j (ℓGerm ℓ hℓ_coord i) :=
    coordinateDerivative_jetGerm h ℓ hh hℓA hℓ_coord j w₀
  simp only [hd, map_sum, complexUnnormalizedTaylorJet_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← List.sum_map_mul_left, sum_list_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  simp only [complexUnnormalizedTaylorJet_cons, Finset.mul_sum, mul_left_comm]

private def Jpos {Context : Type*} {c d : Retest.OrdinaryChart Context} {m' : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (Δ : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (w : List (Retest.FlagExponent m')) (f : ComplexChartGerm d) : ComplexChartGerm c :=
  if w = [] then 0 else complexUnnormalizedTaylorJet φ Δ w f

private def J_ord {m' n o s : ℕ} {b : Space n} {pt : Space o}
    (φ : Retest.OrdinaryChartMap
      ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
      ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit))
    (Δ : Fin n → Retest.CoefficientArray m'
      (ComplexChartGerm ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)))
    (h : ComplexSpace s → ℂ) (ℓ : Space n → ComplexSpace s)
    (hh : AnalyticAt ℂ h (ℓ b)) (hℓA : AnalyticAt ℝ ℓ b)
    (hℓ_coord : ∀ i, AnalyticAt ℝ (fun t => ℓ t i) b) :
    ℕ → List (Retest.FlagExponent m') → List (Fin s) →
      ComplexChartGerm ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
  | 0, [], w₀ => ComplexChartMap.pullback φ (jetGerm h ℓ hh hℓA w₀)
  | 0, _ :: _, _ => 0
  | _ + 1, [], _ => 0
  | r + 1, a :: w', w₀ =>
      ∑ i : Fin s, ((Retest.derivativePartitions w').map (fun p =>
        J_ord φ Δ h ℓ hh hℓA hℓ_coord r p.1 (i :: w₀) *
          complexUnnormalizedTaylorJet φ Δ (a :: p.2) (ℓGerm ℓ hℓ_coord i))).sum

private theorem J_ord_perm {m' n o s : ℕ} {b : Space n} {pt : Space o}
    (φ : Retest.OrdinaryChartMap
      ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
      ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit))
    (Δ : Fin n → Retest.CoefficientArray m'
      (ComplexChartGerm ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)))
    (h : ComplexSpace s → ℂ) (ℓ : Space n → ComplexSpace s)
    (hh : AnalyticAt ℂ h (ℓ b)) (hℓA : AnalyticAt ℝ ℓ b)
    (hℓ_coord : ∀ i, AnalyticAt ℝ (fun t => ℓ t i) b)
    (r : ℕ) (w : List (Retest.FlagExponent m')) {w₁ w₂ : List (Fin s)} (hp : w₁.Perm w₂) :
    J_ord φ Δ h ℓ hh hℓA hℓ_coord r w w₁ = J_ord φ Δ h ℓ hh hℓA hℓ_coord r w w₂ := by
  induction r generalizing w w₁ w₂ with
  | zero =>
    cases w with
    | nil =>
      dsimp [J_ord]
      rw [jetGerm_perm h ℓ hh hℓA hp]
    | cons _ _ => rfl
  | succ r ih =>
    cases w with
    | nil => rfl
    | cons a w' =>
      dsimp [J_ord]
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg List.sum
      apply List.map_congr_left
      intro p _
      rw [ih p.1 (hp.cons i)]

private theorem derivativePartitions_fst_length_le {α : Type*} (w : List α)
    (p : List α × List α) (hp : p ∈ Retest.derivativePartitions w) :
    p.1.length ≤ w.length := by
  induction w generalizing p with
  | nil =>
    simp only [Retest.derivativePartitions, List.mem_singleton] at hp
    subst hp
    rfl
  | cons a w ih =>
    simp only [Retest.derivativePartitions, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Nat.succ_le_succ (ih q hq)
    · exact Nat.le_succ_of_le (ih q hq)

private theorem finset_sum_list_map {α β R : Type*} [AddCommMonoid R]
    (s : Finset α) (l : List β) (F : α → β → R) :
    (∑ i ∈ s, (l.map (F i)).sum) = (l.map (fun p => ∑ i ∈ s, F i p)).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp [Finset.sum_add_distrib, ih]

private theorem J_eq_sum_J_ord {m' n o s : ℕ} {b : Space n} {pt : Space o}
    (φ : Retest.OrdinaryChartMap
      ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
      ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit))
    (Δ : Fin n → Retest.CoefficientArray m'
      (ComplexChartGerm ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)))
    (h : ComplexSpace s → ℂ) (ℓ : Space n → ComplexSpace s)
    (hh : AnalyticAt ℂ h (ℓ b)) (hℓA : AnalyticAt ℝ ℓ b)
    (hℓ_coord : ∀ i, AnalyticAt ℝ (fun t => ℓ t i) b)
    (w : List (Retest.FlagExponent m')) (N : ℕ) (hN : w.length < N) (w₀ : List (Fin s)) :
    complexUnnormalizedTaylorJet φ Δ w (jetGerm h ℓ hh hℓA w₀) =
      ∑ r ∈ Finset.range N, J_ord φ Δ h ℓ hh hℓA hℓ_coord r w w₀ := by
  induction N generalizing w w₀ with
  | zero => omega
  | succ M ih =>
    cases w with
    | nil =>
      rw [Finset.sum_range_succ']
      simp [J_ord]
    | cons a w' =>
      have hM : w'.length < M := Nat.lt_of_succ_lt_succ hN
      rw [Finset.sum_range_succ']
      change _ = (∑ r ∈ Finset.range M, J_ord φ Δ h ℓ hh hℓA hℓ_coord (r + 1) (a :: w') w₀) + 0
      rw [add_zero, J_cons_jetGerm φ Δ h ℓ hh hℓA hℓ_coord a w' w₀]
      dsimp only [J_ord]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [finset_sum_list_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      have hpM : p.1.length < M :=
        lt_of_le_of_lt (derivativePartitions_fst_length_le w' p hp) hM
      rw [ih p.1 hpM (i :: w₀), Finset.sum_mul]

private theorem derivativePartitions_swap23 {α R : Type*} [AddCommMonoid R]
    (w : List α) (F : List α → List α → List α → R) :
    ((Retest.derivativePartitions w).map (fun p =>
      ((Retest.derivativePartitions p.1).map (fun q => F q.1 q.2 p.2)).sum)).sum =
    ((Retest.derivativePartitions w).map (fun p =>
      ((Retest.derivativePartitions p.1).map (fun q => F q.1 p.2 q.2)).sum)).sum := by
  induction w generalizing F with
  | nil =>
    simp [Retest.derivativePartitions]
  | cons a w ih =>
    simp only [Retest.derivativePartitions, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, List.sum_map_add]
    have h1 := ih (fun x y z => F (a :: x) y z)
    have h2 := ih (fun x y z => F x (a :: y) z)
    have h3 := ih (fun x y z => F x y (a :: z))
    rw [h1, h2, h3, add_assoc, add_assoc]
    exact congrArg (_ + ·) (add_comm _ _)

private theorem list_sum_map_nsmul {α R : Type*} [AddCommMonoid R]
    (l : List α) (n : ℕ) (f : α → R) :
    (l.map (fun x => n • f x)).sum = n • (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.map_cons, List.sum_cons, ih, smul_add]

private theorem sum_J_ord_Jpos {m' n o s : ℕ} {b : Space n} {pt : Space o}
    (φ : Retest.OrdinaryChartMap
      ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
      ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit))
    (Δ : Fin n → Retest.CoefficientArray m'
      (ComplexChartGerm ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)))
    (h : ComplexSpace s → ℂ) (ℓ : Space n → ComplexSpace s)
    (hh : AnalyticAt ℂ h (ℓ b)) (hℓA : AnalyticAt ℝ ℓ b)
    (hℓ_coord : ∀ i, AnalyticAt ℝ (fun t => ℓ t i) b)
    (r : ℕ) (w : List (Retest.FlagExponent m')) (w₀ : List (Fin s)) :
    (∑ i : Fin s, ((Retest.derivativePartitions w).map (fun p =>
      J_ord φ Δ h ℓ hh hℓA hℓ_coord r p.1 (i :: w₀) *
        Jpos φ Δ p.2 (ℓGerm ℓ hℓ_coord i))).sum) =
      (r + 1) • J_ord φ Δ h ℓ hh hℓA hℓ_coord (r + 1) w w₀ := by
  induction r generalizing w w₀ with
  | zero =>
    cases w with
    | nil =>
      simp [Retest.derivativePartitions, Jpos, J_ord]
    | cons a w' =>
      simp [Retest.derivativePartitions, Jpos, J_ord, Function.comp_def]
  | succ m ih =>
    cases w with
    | nil =>
      simp [Retest.derivativePartitions, Jpos, J_ord]
    | cons a w' =>
      simp only [Retest.derivativePartitions, List.map_append, List.sum_append,
        List.map_map, Function.comp_def, Finset.sum_add_distrib]
      have hpart2 :
          (∑ i : Fin s, ((Retest.derivativePartitions w').map (fun p =>
            J_ord φ Δ h ℓ hh hℓA hℓ_coord (m + 1) p.1 (i :: w₀) *
              Jpos φ Δ (a :: p.2) (ℓGerm ℓ hℓ_coord i))).sum) =
          J_ord φ Δ h ℓ hh hℓA hℓ_coord (m + 2) (a :: w') w₀ := by
        rfl
      have hpart1 :
          (∑ i : Fin s, ((Retest.derivativePartitions w').map (fun p =>
            J_ord φ Δ h ℓ hh hℓA hℓ_coord (m + 1) (a :: p.1) (i :: w₀) *
              Jpos φ Δ p.2 (ℓGerm ℓ hℓ_coord i))).sum) =
          (m + 1) • J_ord φ Δ h ℓ hh hℓA hℓ_coord (m + 2) (a :: w') w₀ := by
        calc
          _ = ∑ i : Fin s, ∑ j : Fin s,
              ((Retest.derivativePartitions w').map (fun p =>
                ((Retest.derivativePartitions p.1).map (fun q =>
                  J_ord φ Δ h ℓ hh hℓA hℓ_coord m q.1 (j :: i :: w₀) *
                    complexUnnormalizedTaylorJet φ Δ (a :: q.2) (ℓGerm ℓ hℓ_coord j) *
                    Jpos φ Δ p.2 (ℓGerm ℓ hℓ_coord i))).sum)).sum := by
            apply Finset.sum_congr rfl
            intro i _
            rw [sum_list_map]
            apply congrArg List.sum
            apply List.map_congr_left
            intro p _
            dsimp only [J_ord]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            rw [← List.sum_map_mul_right]
          _ = ∑ i : Fin s, ∑ j : Fin s,
              ((Retest.derivativePartitions w').map (fun p =>
                ((Retest.derivativePartitions p.1).map (fun q =>
                  J_ord φ Δ h ℓ hh hℓA hℓ_coord m q.1 (j :: i :: w₀) *
                    complexUnnormalizedTaylorJet φ Δ (a :: p.2) (ℓGerm ℓ hℓ_coord j) *
                    Jpos φ Δ q.2 (ℓGerm ℓ hℓ_coord i))).sum)).sum := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            exact derivativePartitions_swap23 w' (fun x y z =>
              J_ord φ Δ h ℓ hh hℓA hℓ_coord m x (j :: i :: w₀) *
                complexUnnormalizedTaylorJet φ Δ (a :: y) (ℓGerm ℓ hℓ_coord j) *
                Jpos φ Δ z (ℓGerm ℓ hℓ_coord i))
          _ = ∑ j : Fin s, ((Retest.derivativePartitions w').map (fun p =>
              (∑ i : Fin s, ((Retest.derivativePartitions p.1).map (fun q =>
                J_ord φ Δ h ℓ hh hℓA hℓ_coord m q.1 (i :: j :: w₀) *
                  Jpos φ Δ q.2 (ℓGerm ℓ hℓ_coord i))).sum) *
                complexUnnormalizedTaylorJet φ Δ (a :: p.2) (ℓGerm ℓ hℓ_coord j))).sum := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            rw [sum_list_map]
            apply congrArg List.sum
            apply List.map_congr_left
            intro p _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            rw [← List.sum_map_mul_right]
            apply congrArg List.sum
            apply List.map_congr_left
            intro q _
            rw [J_ord_perm φ Δ h ℓ hh hℓA hℓ_coord m q.1 (List.Perm.swap i j w₀)]
            ring
          _ = (m + 1) • J_ord φ Δ h ℓ hh hℓA hℓ_coord (m + 2) (a :: w') w₀ := by
            dsimp only [J_ord]
            rw [Finset.smul_sum]
            apply Finset.sum_congr rfl
            intro j _
            simp_rw [ih _ (j :: w₀), smul_mul_assoc, list_sum_map_nsmul]
      rw [hpart1, hpart2, ← succ_nsmul]

private def T_ord {m' n o s : ℕ} {b : Space n} {pt : Space o}
    (φ : Retest.OrdinaryChartMap
      ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
      ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit))
    (Δ : Fin n → Retest.CoefficientArray m'
      (ComplexChartGerm ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)))
    (h : ComplexSpace s → ℂ) (ℓ : Space n → ComplexSpace s)
    (hh : AnalyticAt ℂ h (ℓ b)) (hℓA : AnalyticAt ℝ ℓ b)
    (hℓ_coord : ∀ i, AnalyticAt ℝ (fun t => ℓ t i) b)
    (r : ℕ) (w : List (Retest.FlagExponent m')) (w₀ : List (Fin s)) :
    ComplexChartGerm ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit) :=
  chartConstant ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
    ((w.length.factorial : ℂ)⁻¹) *
    J_ord φ Δ h ℓ hh hℓA hℓ_coord r w w₀

private def Tpos {Context : Type*} {c d : Retest.OrdinaryChart Context} {m' : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (Δ : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (w : List (Retest.FlagExponent m')) (f : ComplexChartGerm d) : ComplexChartGerm c :=
  if w = [] then 0 else coordinateTaylorJet φ Δ w f

private theorem chartConstant_factorial_mul_T_ord {m' n o s : ℕ} {b : Space n} {pt : Space o}
    (φ : Retest.OrdinaryChartMap
      ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
      ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit))
    (Δ : Fin n → Retest.CoefficientArray m'
      (ComplexChartGerm ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)))
    (h : ComplexSpace s → ℂ) (ℓ : Space n → ComplexSpace s)
    (hh : AnalyticAt ℂ h (ℓ b)) (hℓA : AnalyticAt ℝ ℓ b)
    (hℓ_coord : ∀ i, AnalyticAt ℝ (fun t => ℓ t i) b)
    (r : ℕ) (w : List (Retest.FlagExponent m')) (w₀ : List (Fin s)) :
    chartConstant ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
      (w.length.factorial : ℂ) * T_ord φ Δ h ℓ hh hℓA hℓ_coord r w w₀ =
      J_ord φ Δ h ℓ hh hℓA hℓ_coord r w w₀ := by
  unfold T_ord
  rw [← mul_assoc]
  have hnz : (w.length.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 : chartConstant ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
      (w.length.factorial : ℂ) *
      chartConstant ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
      ((w.length.factorial : ℂ)⁻¹) = 1 := by
    change chartConstantHom _ (w.length.factorial : ℂ) *
      chartConstantHom _ ((w.length.factorial : ℂ)⁻¹) = 1
    rw [← map_mul (chartConstantHom _), mul_inv_cancel₀ hnz, map_one (chartConstantHom _)]
  rw [h1, one_mul]

private theorem chartConstant_factorial_mul_Tpos {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m' : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (Δ : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (w : List (Retest.FlagExponent m')) (f : ComplexChartGerm d) :
    chartConstant c (w.length.factorial : ℂ) * Tpos φ Δ w f = Jpos φ Δ w f := by
  unfold Tpos Jpos
  split_ifs with hw
  · rw [mul_zero]
  · exact chartConstant_factorial_mul_coordinateTaylorJet φ Δ w f

private theorem nsmul_T_ord_succ {m' n o s : ℕ} {b : Space n} {pt : Space o}
    (φ : Retest.OrdinaryChartMap
      ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
      ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit))
    (Δ : Fin n → Retest.CoefficientArray m'
      (ComplexChartGerm ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)))
    (h : ComplexSpace s → ℂ) (ℓ : Space n → ComplexSpace s)
    (hh : AnalyticAt ℂ h (ℓ b)) (hℓA : AnalyticAt ℝ ℓ b)
    (hℓ_coord : ∀ i, AnalyticAt ℝ (fun t => ℓ t i) b)
    (r : ℕ) (w : List (Retest.FlagExponent m')) (w₀ : List (Fin s)) :
    (r + 1) • T_ord φ Δ h ℓ hh hℓA hℓ_coord (r + 1) w w₀ =
      ∑ i : Fin s, ((Retest.derivativePartitions w).map (fun p =>
        constantRealHom ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
          (((p.1.length.factorial : ℝ) * (p.2.length.factorial : ℝ)) /
            (w.length.factorial : ℝ)) *
          (T_ord φ Δ h ℓ hh hℓA hℓ_coord r p.1 (i :: w₀) *
            Tpos φ Δ p.2 (ℓGerm ℓ hℓ_coord i)))).sum := by
  let c : Retest.OrdinaryChart Unit := {context := (), dimension := o, point := pt}
  change (r + 1) • (chartConstant c ((w.length.factorial : ℂ)⁻¹) *
    J_ord φ Δ h ℓ hh hℓA hℓ_coord (r + 1) w w₀) = _
  rw [← mul_smul_comm, ← sum_J_ord_Jpos φ Δ h ℓ hh hℓA hℓ_coord r w w₀, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [← chartConstant_factorial_mul_T_ord φ Δ h ℓ hh hℓA hℓ_coord r p.1 (i :: w₀),
    ← chartConstant_factorial_mul_Tpos φ Δ p.2 (ℓGerm ℓ hℓ_coord i)]
  have hreal : constantRealHom c
      (((p.1.length.factorial : ℝ) * (p.2.length.factorial : ℝ)) / (w.length.factorial : ℝ)) =
      chartConstant c (((p.1.length.factorial : ℂ) * (p.2.length.factorial : ℂ)) /
        (w.length.factorial : ℂ)) := by
    change chartConstantHom c (Complex.ofRealHom _) = chartConstantHom c _
    congr 1
    simp only [map_div₀, map_mul, map_natCast]
  rw [hreal]
  change (chartConstantHom c) ((w.length.factorial : ℂ)⁻¹) *
    ((chartConstantHom c) (p.1.length.factorial : ℂ) * T_ord φ Δ h ℓ hh hℓA hℓ_coord r p.1 (i :: w₀) *
      ((chartConstantHom c) (p.2.length.factorial : ℂ) * Tpos φ Δ p.2 (ℓGerm ℓ hℓ_coord i))) =
    (chartConstantHom c) (((p.1.length.factorial : ℂ) * (p.2.length.factorial : ℂ)) /
      (w.length.factorial : ℂ)) *
      (T_ord φ Δ h ℓ hh hℓA hℓ_coord r p.1 (i :: w₀) * Tpos φ Δ p.2 (ℓGerm ℓ hℓ_coord i))
  rw [div_eq_mul_inv, map_mul (chartConstantHom c), map_mul (chartConstantHom c)]
  ring

private theorem sum_Tpos_eq_removeConstant_coeff {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m' : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    {B H : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β) (hH : Retest.PrefixLeftFinite H)
    (hposH : ∀ β ∈ H, 0 < β) (hBH : B ⊆ H)
    (Δ : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (hsupp : ∀ β, (∃ j, (Δ j).coeff β ≠ 0) → β ∈ B)
    (f : ComplexChartGerm d) (ν : Retest.FlagExponent m') :
    (∑ w ∈ (Retest.finite_coefficientWords hH.isPWO hposH ν).toFinset, Tpos φ Δ w f) =
      ((cplxTaylorGerm φ hB hpos Δ f).removeConstant).coeff ν := by
  classical
  rw [Retest.CoefficientArray.coeff_removeConstant]
  by_cases hν : ν = 0
  · subst ν
    rw [if_pos rfl]
    apply Finset.sum_eq_zero
    intro w hw
    have hw' : w ∈ Retest.coefficientWords H 0 := by simpa using hw
    rw [Retest.coefficientWords_zero hposH] at hw'
    have hnil : w = [] := hw'
    subst w
    rfl
  · rw [if_neg hν, cplxTaylorGerm_coeff_upperAlphabet φ hB hpos hH hposH hBH Δ hsupp f ν]
    apply Finset.sum_congr rfl
    intro w hw
    have hw' : w ∈ Retest.coefficientWords H ν := by simpa using hw
    have hne : w ≠ [] := by
      rintro rfl
      exact hν hw'.2.symm
    exact if_neg hne

private theorem support_removeConstant_cplxTaylorGerm_subset {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m' : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    {B H : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β) (hBH : B ⊆ H)
    (Δ : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (f : ComplexChartGerm d) :
    Function.support ((cplxTaylorGerm φ hB hpos Δ f).removeConstant).coeff ⊆
      (AddSubmonoid.closure H : Set (Retest.FlagExponent m')) := by
  intro ν hν
  rw [Retest.CoefficientArray.support_removeConstant] at hν
  exact AddSubmonoid.closure_mono hBH (support_cplxTaylorGerm_subset φ hB hpos Δ f hν.1)

private theorem sum_T_ord_eq {m' n o s : ℕ} {b : Space n} {pt : Space o}
    (φ : Retest.OrdinaryChartMap
      ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
      ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit))
    {B H : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β) (hH : Retest.PrefixLeftFinite H)
    (hposH : ∀ β ∈ H, 0 < β) (hBH : B ⊆ H)
    (Δ : Fin n → Retest.CoefficientArray m'
      (ComplexChartGerm ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)))
    (hsupp : ∀ β, (∃ j, (Δ j).coeff β ≠ 0) → β ∈ B)
    (h : ComplexSpace s → ℂ) (ℓ : Space n → ComplexSpace s)
    (hh : AnalyticAt ℂ h (ℓ b)) (hℓA : AnalyticAt ℝ ℓ b)
    (hℓ_coord : ∀ i, AnalyticAt ℝ (fun t => ℓ t i) b)
    (r : ℕ) (w₀ : List (Fin s)) (μ : Retest.FlagExponent m') :
    r.factorial •
      (∑ w ∈ (Retest.finite_coefficientWords hH.isPWO hposH μ).toFinset,
        T_ord φ Δ h ℓ hh hℓA hℓ_coord r w w₀) =
      (∑ leftColor : Fin r → Fin s,
        Retest.CoefficientArray.constantHom m'
          (ComplexChartGerm ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit))
          (ComplexChartMap.pullback φ (jetGerm h ℓ hh hℓA (List.ofFn leftColor ++ w₀))) *
        ∏ p : Fin r,
          (cplxTaylorGerm φ hB hpos Δ (ℓGerm ℓ hℓ_coord (leftColor p))).removeConstant).coeff μ := by
  classical
  let c : Retest.OrdinaryChart Unit := {context := (), dimension := o, point := pt}
  let Γ (i : Fin s) : Retest.CoefficientArray m' (ComplexChartGerm c) :=
    (cplxTaylorGerm φ hB hpos Δ (ℓGerm ℓ hℓ_coord i)).removeConstant
  have hΓ_supp (i : Fin s) :
      Function.support (Γ i).coeff ⊆ (AddSubmonoid.closure H : Set (Retest.FlagExponent m')) :=
    support_removeConstant_cplxTaylorGerm_subset φ hB hpos hBH Δ (ℓGerm ℓ hℓ_coord i)
  induction r generalizing w₀ μ with
  | zero =>
    simp only [Nat.factorial_zero, one_smul, Fin.prod_univ_zero, mul_one]
    have huniq : Unique (Fin 0 → Fin s) := inferInstance
    rw [Fintype.sum_unique]
    have hofFn : List.ofFn (default : Fin 0 → Fin s) = [] := rfl
    rw [hofFn, List.nil_append, Retest.CoefficientArray.coeff_constantHom]
    by_cases hμ : μ = 0
    · subst μ
      rw [if_pos rfl]
      have hW : (Retest.finite_coefficientWords hH.isPWO hposH 0).toFinset = {[]} := by
        ext word
        simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]
        rw [Retest.coefficientWords_zero hposH]
        rfl
      rw [hW, Finset.sum_singleton]
      unfold T_ord J_ord
      simp only [List.length_nil, Nat.factorial_zero, Nat.cast_one, inv_one]
      change chartConstantHom c 1 * ComplexChartMap.pullback φ (jetGerm h ℓ hh hℓA w₀) = _
      rw [map_one, one_mul]
    · rw [if_neg hμ]
      apply Finset.sum_eq_zero
      intro w hw
      have hw' : w ∈ Retest.coefficientWords H μ := by simpa using hw
      cases w with
      | nil => exact (hμ hw'.2.symm).elim
      | cons a w' => simp [T_ord, J_ord]
  | succ r ih =>
    have hstep :
        (r + 1).factorial •
          (∑ w ∈ (Retest.finite_coefficientWords hH.isPWO hposH μ).toFinset,
            T_ord φ Δ h ℓ hh hℓA hℓ_coord (r + 1) w w₀) =
        ∑ i : Fin s,
          r.factorial •
            (∑ w ∈ (Retest.finite_coefficientWords hH.isPWO hposH μ).toFinset,
              ((Retest.derivativePartitions w).map (fun p =>
                constantRealHom c
                  (((p.1.length.factorial : ℝ) * (p.2.length.factorial : ℝ)) /
                    (w.length.factorial : ℝ)) *
                  (T_ord φ Δ h ℓ hh hℓA hℓ_coord r p.1 (i :: w₀) *
                    Tpos φ Δ p.2 (ℓGerm ℓ hℓ_coord i)))).sum) := by
      rw [Nat.factorial_succ, mul_comm (r + 1) r.factorial, mul_smul, Finset.smul_sum]
      simp_rw [nsmul_T_ord_succ φ Δ h ℓ hh hℓA hℓ_coord r _ w₀]
      rw [Finset.sum_comm, Finset.smul_sum]
    rw [hstep]
    have hregroup (i : Fin s) :
        r.factorial •
          (∑ w ∈ (Retest.finite_coefficientWords hH.isPWO hposH μ).toFinset,
            ((Retest.derivativePartitions w).map (fun p =>
              constantRealHom c
                (((p.1.length.factorial : ℝ) * (p.2.length.factorial : ℝ)) /
                  (w.length.factorial : ℝ)) *
                (T_ord φ Δ h ℓ hh hℓA hℓ_coord r p.1 (i :: w₀) *
                  Tpos φ Δ p.2 (ℓGerm ℓ hℓ_coord i)))).sum) =
        ∑ tailColor : Fin r → Fin s,
          ((Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
              (ComplexChartMap.pullback φ
                (jetGerm h ℓ hh hℓA (List.ofFn tailColor ++ (i :: w₀)))) *
            ∏ p : Fin r, Γ (tailColor p)) * Γ i).coeff μ := by
      rw [Retest.normalized_partition_regroup hH.isPWO hposH μ (constantRealHom c)
        (fun p => T_ord φ Δ h ℓ hh hℓA hℓ_coord r p.1 (i :: w₀) *
          Tpos φ Δ p.2 (ℓGerm ℓ hℓ_coord i))]
      rw [Retest.sum_pairedCoefficientWords_grouped hH hposH μ
        (fun p => T_ord φ Δ h ℓ hh hℓA hℓ_coord r p.1 (i :: w₀) *
          Tpos φ Δ p.2 (ℓGerm ℓ hℓ_coord i))]
      rw [Finset.smul_sum]
      have hanti :
          (∑ k ∈ Finset.antidiagonal (hH.addSubmonoid_closure hposH).isPWO
              (hH.addSubmonoid_closure hposH).isPWO μ,
            r.factorial •
              ∑ left ∈ (Retest.finite_coefficientWords hH.isPWO hposH k.1).toFinset,
                ∑ right ∈ (Retest.finite_coefficientWords hH.isPWO hposH k.2).toFinset,
                  T_ord φ Δ h ℓ hh hℓA hℓ_coord r (left, right).1 (i :: w₀) *
                    Tpos φ Δ (left, right).2 (ℓGerm ℓ hℓ_coord i)) =
          ∑ k ∈ Finset.antidiagonal (hH.addSubmonoid_closure hposH).isPWO
              (hH.addSubmonoid_closure hposH).isPWO μ,
            (∑ tailColor : Fin r → Fin s,
              (Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
                (ComplexChartMap.pullback φ
                  (jetGerm h ℓ hh hℓA (List.ofFn tailColor ++ (i :: w₀)))) *
                ∏ p : Fin r, Γ (tailColor p)).coeff k.1 * (Γ i).coeff k.2) := by
        apply Finset.sum_congr rfl
        intro k _
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, ← smul_mul_assoc, ih (i :: w₀) k.1,
          sum_Tpos_eq_removeConstant_coeff φ hB hpos hH hposH hBH Δ hsupp (ℓGerm ℓ hℓ_coord i) k.2,
          Retest.CoefficientArray.coeff_sum, Finset.sum_mul]
      rw [hanti, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro tailColor _
      have hleft_supp :
          Function.support
            (Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
              (ComplexChartMap.pullback φ
                (jetGerm h ℓ hh hℓA (List.ofFn tailColor ++ (i :: w₀)))) *
              ∏ p : Fin r, Γ (tailColor p)).coeff ⊆
            (AddSubmonoid.closure H : Set (Retest.FlagExponent m')) := by
        intro ν hν
        rw [Function.mem_support, Retest.CoefficientArray.coeff_constantHom_mul] at hν
        exact Retest.CoefficientArray.support_prod_fin_submonoid (AddSubmonoid.closure H)
          (fun p => Γ (tailColor p)) (fun p => hΓ_supp (tailColor p))
          (right_ne_zero_of_mul hν)
      exact (Retest.CoefficientArray.coeff_mul_of_support_subset _ (Γ i)
        (hH.addSubmonoid_closure hposH) (hH.addSubmonoid_closure hposH)
        hleft_supp (hΓ_supp i) μ).symm
    simp_rw [hregroup]
    rw [Retest.CoefficientArray.coeff_sum, ← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (r + 1) => Fin s))
    rintro ⟨i, tailColor⟩
    congr 1
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_cons, List.cons_append]
    have hperm : (i :: (List.ofFn tailColor ++ w₀)).Perm (List.ofFn tailColor ++ (i :: w₀)) :=
      List.perm_middle.symm
    have hprod :
        (∏ p : Fin (r + 1), Γ ((Fin.cons i tailColor : Fin (r + 1) → Fin s) p)) =
          (∏ p : Fin r, Γ (tailColor p)) * Γ i := by
      rw [Fin.prod_univ_succ, mul_comm]
      rfl
    rw [jetGerm_perm h ℓ hh hℓA hperm, hprod, mul_assoc]

private theorem cplxTaylorGerm_jetGerm_coeff_eq {m' n o s : ℕ} {b : Space n} {pt : Space o}
    (φ : Retest.OrdinaryChartMap
      ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
      ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit))
    {B H : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β) (hH : Retest.PrefixLeftFinite H)
    (hposH : ∀ β ∈ H, 0 < β) (hBH : B ⊆ H)
    (Δ : Fin n → Retest.CoefficientArray m'
      (ComplexChartGerm ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)))
    (hsupp : ∀ β, (∃ j, (Δ j).coeff β ≠ 0) → β ∈ B)
    (h : ComplexSpace s → ℂ) (ℓ : Space n → ComplexSpace s)
    (hh : AnalyticAt ℂ h (ℓ b)) (hℓA : AnalyticAt ℝ ℓ b)
    (hℓ_coord : ∀ i, AnalyticAt ℝ (fun t => ℓ t i) b)
    (w₀ : List (Fin s)) (μ : Retest.FlagExponent m') (N : ℕ)
    (hN : ∀ w ∈ Retest.coefficientWords H μ, w.length < N) :
    (cplxTaylorGerm φ hB hpos Δ (jetGerm h ℓ hh hℓA w₀)).coeff μ =
      (∑ r ∈ Finset.range N,
        ∑ leftColor : Fin r → Fin s,
          Retest.CoefficientArray.constantHom m'
            (ComplexChartGerm ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit))
            (chartConstant ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
              ((r.factorial : ℂ)⁻¹) *
              ComplexChartMap.pullback φ (jetGerm h ℓ hh hℓA (List.ofFn leftColor ++ w₀))) *
          ∏ p : Fin r,
            (cplxTaylorGerm φ hB hpos Δ (ℓGerm ℓ hℓ_coord (leftColor p))).removeConstant).coeff μ := by
  classical
  let c : Retest.OrdinaryChart Unit := {context := (), dimension := o, point := pt}
  rw [cplxTaylorGerm_coeff_upperAlphabet φ hB hpos hH hposH hBH Δ hsupp _ μ]
  have hwords :
      (∑ word ∈ (Retest.finite_coefficientWords hH.isPWO hposH μ).toFinset,
        coordinateTaylorJet φ Δ word (jetGerm h ℓ hh hℓA w₀)) =
      ∑ r ∈ Finset.range N,
        ∑ word ∈ (Retest.finite_coefficientWords hH.isPWO hposH μ).toFinset,
          T_ord φ Δ h ℓ hh hℓA hℓ_coord r word w₀ := by
    calc
      _ = ∑ word ∈ (Retest.finite_coefficientWords hH.isPWO hposH μ).toFinset,
            ∑ r ∈ Finset.range N, T_ord φ Δ h ℓ hh hℓA hℓ_coord r word w₀ := by
        apply Finset.sum_congr rfl
        intro word hw
        have hw' : word ∈ Retest.coefficientWords H μ := by simpa using hw
        rw [coordinateTaylorJet_eq_normalization_mul,
          J_eq_sum_J_ord φ Δ h ℓ hh hℓA hℓ_coord word N (hN word hw') w₀,
          Finset.mul_sum]
        rfl
      _ = _ := Finset.sum_comm
  rw [hwords, Retest.CoefficientArray.coeff_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hnsmul : ∀ x : ComplexChartGerm c,
      r.factorial • x = chartConstant c (r.factorial : ℂ) * x := by
    intro x
    rw [nsmul_eq_mul, ← map_natCast (chartConstantHom c) r.factorial]
    rfl
  have hinv : chartConstant c ((r.factorial : ℂ)⁻¹) * chartConstant c (r.factorial : ℂ) = 1 := by
    have hnz : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    change chartConstantHom c ((r.factorial : ℂ)⁻¹) * chartConstantHom c (r.factorial : ℂ) = 1
    rw [← map_mul (chartConstantHom c), inv_mul_cancel₀ hnz, map_one (chartConstantHom c)]
  have hsum := congrArg (chartConstant c ((r.factorial : ℂ)⁻¹) * ·)
    (sum_T_ord_eq φ hB hpos hH hposH hBH Δ hsupp h ℓ hh hℓA hℓ_coord r w₀ μ)
  rw [hnsmul, ← mul_assoc, hinv, one_mul] at hsum
  rw [hsum, Retest.CoefficientArray.coeff_sum, Retest.CoefficientArray.coeff_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro leftColor _
  rw [Retest.CoefficientArray.coeff_constantHom_mul,
    Retest.CoefficientArray.coeff_constantHom_mul, mul_assoc]

/-! ### Section D: Homogeneous analytic arrays and binomial split -/

private def homogAnalytic {m s : ℕ} {c : Retest.OrdinaryChart Unit}
    (jet : List (Fin s) → ComplexChartGerm c)
    (Θ : Fin s → Retest.CoefficientArray m (ComplexChartGerm c)) (k : ℕ) :
    Retest.CoefficientArray m (ComplexChartGerm c) :=
  ∑ color : Fin k → Fin s,
    Retest.CoefficientArray.constantHom m (ComplexChartGerm c)
      (chartConstant c ((k.factorial : ℂ)⁻¹) * jet (List.ofFn color)) *
    ∏ q : Fin k, Θ (color q)

private theorem homogAnalytic_coeff_words {m s : ℕ} {c : Retest.OrdinaryChart Unit}
    {H : Set (Retest.FlagExponent m)} (hH : Retest.PrefixLeftFinite H)
    (hposH : ∀ β ∈ H, 0 < β)
    (jet : List (Fin s) → ComplexChartGerm c)
    (Θ : Fin s → Retest.CoefficientArray m (ComplexChartGerm c))
    (hΘ : ∀ i, Function.support (Θ i).coeff ⊆ H)
    (k : ℕ) (ν : Retest.FlagExponent m) :
    (homogAnalytic jet Θ k).coeff ν =
      ∑ word ∈ (Retest.finite_coefficientWords hH.isPWO hposH ν).toFinset with word.length = k,
        ∑ color : Fin word.length → Fin s,
          (chartConstant c ((word.length.factorial : ℂ)⁻¹) * jet (List.ofFn color)) *
          ∏ q : Fin word.length, (Θ (color q)).coeff (word.get q) := by
  classical
  unfold homogAnalytic
  rw [Retest.CoefficientArray.coeff_sum]
  have hslot (color : Fin k → Fin s) (q : Fin k) :
      Function.support (Θ (color q)).coeff ⊆ H := hΘ (color q)
  simp_rw [Retest.CoefficientArray.coeff_constantHom_mul,
    Retest.CoefficientArray.coeff_prod_fin hH hposH _ (hslot _), Finset.mul_sum]
  rw [Finset.sum_comm]
  let F : (degree : ℕ) → (Fin degree → Retest.FlagExponent m) → ComplexChartGerm c :=
    fun degree tuple =>
      ∑ color : Fin degree → Fin s,
        (chartConstant c ((degree.factorial : ℂ)⁻¹) * jet (List.ofFn color)) *
        ∏ q : Fin degree, (Θ (color q)).coeff (tuple q)
  simpa only [Retest.tupleWordWeight, F] using
    (Retest.sum_coefficientWords_length_eq_tuples hH.isPWO hposH ν k F).symm

private theorem support_homogAnalytic_subset_closure {m s : ℕ} {c : Retest.OrdinaryChart Unit}
    {H : Set (Retest.FlagExponent m)}
    (jet : List (Fin s) → ComplexChartGerm c)
    (Θ : Fin s → Retest.CoefficientArray m (ComplexChartGerm c))
    (hΘ : ∀ i, Function.support (Θ i).coeff ⊆ H) (k : ℕ) :
    Function.support (homogAnalytic jet Θ k).coeff ⊆
      (AddSubmonoid.closure H : Set (Retest.FlagExponent m)) := by
  classical
  intro ν hν
  by_contra hn
  apply hν
  unfold homogAnalytic
  rw [Retest.CoefficientArray.coeff_sum]
  apply Finset.sum_eq_zero
  intro color _
  rw [Retest.CoefficientArray.coeff_constantHom_mul]
  have hprod : (∏ q : Fin k, Θ (color q)).coeff ν = 0 := by
    by_contra hne
    exact hn (Retest.CoefficientArray.support_prod_fin_submonoid (AddSubmonoid.closure H)
      (fun q => Θ (color q))
      (fun q _ hx => AddSubmonoid.subset_closure (hΘ (color q) hx)) hne)
  rw [hprod, mul_zero]

private theorem support_homogAnalytic_sum_subset_closure {m s : ℕ} {c : Retest.OrdinaryChart Unit}
    {H : Set (Retest.FlagExponent m)}
    (jet : List (Fin s) → ComplexChartGerm c)
    (Θ : Fin s → Retest.CoefficientArray m (ComplexChartGerm c))
    (hΘ : ∀ i, Function.support (Θ i).coeff ⊆ H) (N : ℕ) :
    Function.support (∑ k ∈ Finset.range N, homogAnalytic jet Θ k).coeff ⊆
      (AddSubmonoid.closure H : Set (Retest.FlagExponent m)) := by
  classical
  intro ν hν
  by_contra hn
  apply hν
  rw [Retest.CoefficientArray.coeff_sum]
  apply Finset.sum_eq_zero
  intro k _
  by_contra hk
  exact hn (support_homogAnalytic_subset_closure jet Θ hΘ k hk)

private theorem homogAnalytic_sum_coeff_eq_words {m s : ℕ} {c : Retest.OrdinaryChart Unit}
    {H : Set (Retest.FlagExponent m)} (hH : Retest.PrefixLeftFinite H)
    (hposH : ∀ β ∈ H, 0 < β)
    (jet : List (Fin s) → ComplexChartGerm c)
    (Θ : Fin s → Retest.CoefficientArray m (ComplexChartGerm c))
    (hΘ : ∀ i, Function.support (Θ i).coeff ⊆ H)
    (ν : Retest.FlagExponent m) (N : ℕ)
    (hN : ∀ word ∈ Retest.coefficientWords H ν, word.length < N) :
    (∑ k ∈ Finset.range N, homogAnalytic jet Θ k).coeff ν =
      ∑ word ∈ (Retest.finite_coefficientWords hH.isPWO hposH ν).toFinset,
        ∑ color : Fin word.length → Fin s,
          (chartConstant c ((word.length.factorial : ℂ)⁻¹) * jet (List.ofFn color)) *
          ∏ q : Fin word.length, (Θ (color q)).coeff (word.get q) := by
  classical
  let W := (Retest.finite_coefficientWords hH.isPWO hposH ν).toFinset
  have hmap (word : List (Retest.FlagExponent m)) (hw : word ∈ W) :
      word.length ∈ Finset.range N :=
    Finset.mem_range.mpr (hN word (by simpa [W] using hw))
  rw [Retest.CoefficientArray.coeff_sum]
  simp_rw [homogAnalytic_coeff_words hH hposH jet Θ hΘ]
  exact Finset.sum_fiberwise_of_maps_to hmap _

private theorem toGerm_homogAnalytic_sum_eq_arrayAnalyticCoefficient {m n s : ℕ} {b : Space n}
    (h : ComplexSpace s → ℂ) (ℓ' : Space n → ComplexSpace s)
    (A : Fin s → PairedArray m n b) (sign : Bool)
    (jet : List (Fin s) →
      ComplexChartGerm ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit))
    (hjet : ∀ w₀ : List (Fin s),
      toGerm (jet w₀) = ((fun t : Space n => analyticCoordinateJet w₀ h (ℓ' t)) : Germ (𝓝 b) ℂ))
    {H : Set (Retest.FlagExponent m)} (hH : Retest.PrefixLeftFinite H)
    (hposH : ∀ β ∈ H, 0 < β)
    (hsupp : arrayIncrementSupport A sign ⊆ H)
    (hΘ : ∀ i, Function.support ((pairedArrayInChart () (A i) sign).removeConstant).coeff ⊆ H)
    (ν : Retest.FlagExponent m) (N : ℕ)
    (hN : ∀ word ∈ Retest.coefficientWords H ν, word.length < N) :
    toGerm ((∑ k ∈ Finset.range N,
      homogAnalytic jet (fun i => (pairedArrayInChart () (A i) sign).removeConstant) k).coeff ν) =
      arrayAnalyticCoefficient h ℓ' A sign ν := by
  classical
  let c : Retest.OrdinaryChart Unit := {context := (), dimension := n, point := b}
  let Θ (i : Fin s) := (pairedArrayInChart () (A i) sign).removeConstant
  rw [homogAnalytic_sum_coeff_eq_words hH hposH jet Θ hΘ ν N hN, map_sum]
  have hterm (word : List (Retest.FlagExponent m)) (hw : word ∈ Retest.coefficientWords H ν) :
      toGerm (∑ color : Fin word.length → Fin s,
        (chartConstant c ((word.length.factorial : ℂ)⁻¹) * jet (List.ofFn color)) *
        ∏ q : Fin word.length, (Θ (color q)).coeff (word.get q)) =
      ∑ color : Fin word.length → Fin s, arrayAnalyticWeight h ℓ' A sign word color := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro color _
    rw [map_mul, map_mul, map_prod]
    unfold arrayAnalyticWeight
    congr 1
    · rw [toGerm_chartConstant, hjet (List.ofFn color), ← Germ.coe_mul]
      apply Germ.coe_eq.mpr
      filter_upwards [] with t
      simp [one_div]
    · apply Finset.prod_congr rfl
      intro q _
      have hpos_q : 0 < word.get q := hposH _ (hw.1 _ (List.get_mem word q))
      have hne_q : word.get q ≠ 0 := ne_of_gt hpos_q
      change toGerm (((pairedArrayInChart () (A (color q)) sign).removeConstant).coeff
        (word.get q)) = _
      rw [Retest.CoefficientArray.coeff_removeConstant, if_neg hne_q]
      rfl
  calc
    _ = ∑ word ∈ (Retest.finite_coefficientWords hH.isPWO hposH ν).toFinset,
          ∑ color : Fin word.length → Fin s, arrayAnalyticWeight h ℓ' A sign word color := by
      apply Finset.sum_congr rfl
      intro word hw
      exact hterm word (by simpa using hw)
    _ = arrayAnalyticCoefficient h ℓ' A sign ν := by
      unfold arrayAnalyticCoefficient arrayAnalyticWords
      symm
      apply Finset.sum_subset
      · intro word hw
        have hw' : word ∈ Retest.coefficientWords (arrayIncrementSupport A sign) ν := by
          simpa using hw
        have hwH : word ∈ Retest.coefficientWords H ν :=
          ⟨fun β hβ => hsupp (hw'.1 β hβ), hw'.2⟩
        simpa using hwH
      · intro word hw hnot
        have hw' : word ∈ Retest.coefficientWords H ν := by simpa using hw
        have hnot_letters : ¬ (∀ β ∈ word, β ∈ arrayIncrementSupport A sign) := by
          intro hletters
          apply hnot
          have hwA : word ∈ Retest.coefficientWords (arrayIncrementSupport A sign) ν :=
            ⟨hletters, hw'.2⟩
          simpa using hwA
        rcases not_forall.mp hnot_letters with ⟨β, hβ⟩
        rcases not_imp.mp hβ with ⟨hmem, hβA⟩
        rcases List.mem_iff_get.mp hmem with ⟨q, hq⟩
        have hpos_β : 0 < β := hposH β (hw'.1 β hmem)
        apply Finset.sum_eq_zero
        intro color _
        unfold arrayAnalyticWeight
        have hzero_q : (((A (color q)) sign).coeff (word.get q) : Germ (𝓝 b) ℂ) = 0 := by
          have hc0 : ((A (color q)) sign).coeff (word.get q) = 0 := by
            rw [hq]
            by_contra hne
            exact hβA ⟨hpos_β, color q, hne⟩
          rw [hc0]
          rfl
        rw [Finset.prod_eq_zero (Finset.mem_univ q) hzero_q, mul_zero]

private def P_arr {m' s : ℕ} {c : Retest.OrdinaryChart Unit}
    (jet_c : List (Fin s) → ComplexChartGerm c)
    (Γ Θ' : Fin s → Retest.CoefficientArray m' (ComplexChartGerm c))
    (m : ℕ) (w₀ : List (Fin s)) :
    Retest.CoefficientArray m' (ComplexChartGerm c) :=
  ∑ color : Fin m → Fin s,
    Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
      (jet_c (List.ofFn color ++ w₀)) *
    ∏ q : Fin m, (Γ (color q) + Θ' (color q))

private def Q_arr {m' s : ℕ} {c : Retest.OrdinaryChart Unit}
    (jet_c : List (Fin s) → ComplexChartGerm c)
    (Γ Θ' : Fin s → Retest.CoefficientArray m' (ComplexChartGerm c))
    (r k : ℕ) (w₀ : List (Fin s)) :
    Retest.CoefficientArray m' (ComplexChartGerm c) :=
  ∑ leftColor : Fin r → Fin s, ∑ rightColor : Fin k → Fin s,
    Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
      (jet_c (List.ofFn leftColor ++ List.ofFn rightColor ++ w₀)) *
    (∏ i : Fin r, Γ (leftColor i)) * (∏ j : Fin k, Θ' (rightColor j))

private theorem P_arr_succ {m' s : ℕ} {c : Retest.OrdinaryChart Unit}
    (jet_c : List (Fin s) → ComplexChartGerm c)
    (hjet_perm : ∀ {w₁ w₂ : List (Fin s)}, w₁.Perm w₂ → jet_c w₁ = jet_c w₂)
    (Γ Θ' : Fin s → Retest.CoefficientArray m' (ComplexChartGerm c))
    (m : ℕ) (w₀ : List (Fin s)) :
    P_arr jet_c Γ Θ' (m + 1) w₀ =
      ∑ i : Fin s, (Γ i + Θ' i) * P_arr jet_c Γ Θ' m (i :: w₀) := by
  classical
  unfold P_arr
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Fin s))
  rintro ⟨i, tailColor⟩
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_cons, List.cons_append]
  have hperm : (List.ofFn tailColor ++ (i :: w₀)).Perm (i :: (List.ofFn tailColor ++ w₀)) :=
    List.perm_middle
  have hprod :
      (∏ q : Fin (m + 1),
        (Γ ((Fin.cons i tailColor : Fin (m + 1) → Fin s) q) +
          Θ' ((Fin.cons i tailColor : Fin (m + 1) → Fin s) q))) =
        (Γ i + Θ' i) * ∏ q : Fin m, (Γ (tailColor q) + Θ' (tailColor q)) := by
    rw [Fin.prod_univ_succ]
    rfl
  rw [hjet_perm hperm, hprod]
  ring

private theorem sum_Γ_mul_Q_arr {m' s : ℕ} {c : Retest.OrdinaryChart Unit}
    (jet_c : List (Fin s) → ComplexChartGerm c)
    (hjet_perm : ∀ {w₁ w₂ : List (Fin s)}, w₁.Perm w₂ → jet_c w₁ = jet_c w₂)
    (Γ Θ' : Fin s → Retest.CoefficientArray m' (ComplexChartGerm c))
    (r k : ℕ) (w₀ : List (Fin s)) :
    (∑ i : Fin s, Γ i * Q_arr jet_c Γ Θ' r k (i :: w₀)) =
      Q_arr jet_c Γ Θ' (r + 1) k w₀ := by
  classical
  unfold Q_arr
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (r + 1) => Fin s))
  rintro ⟨i, leftColor⟩
  apply Finset.sum_congr rfl
  intro rightColor _
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_cons, List.cons_append]
  have hperm :
      (List.ofFn leftColor ++ List.ofFn rightColor ++ (i :: w₀)).Perm
        (i :: (List.ofFn leftColor ++ List.ofFn rightColor ++ w₀)) := by
    simpa only [List.append_assoc] using
      (List.perm_middle (l₁ := List.ofFn leftColor ++ List.ofFn rightColor) (a := i) (l₂ := w₀))
  have hprod :
      (∏ p : Fin (r + 1), Γ ((Fin.cons i leftColor : Fin (r + 1) → Fin s) p)) =
        Γ i * ∏ p : Fin r, Γ (leftColor p) := by
    rw [Fin.prod_univ_succ]
    rfl
  rw [hjet_perm hperm, hprod]
  ring

private theorem sum_Θ_mul_Q_arr {m' s : ℕ} {c : Retest.OrdinaryChart Unit}
    (jet_c : List (Fin s) → ComplexChartGerm c)
    (hjet_perm : ∀ {w₁ w₂ : List (Fin s)}, w₁.Perm w₂ → jet_c w₁ = jet_c w₂)
    (Γ Θ' : Fin s → Retest.CoefficientArray m' (ComplexChartGerm c))
    (r k : ℕ) (w₀ : List (Fin s)) :
    (∑ i : Fin s, Θ' i * Q_arr jet_c Γ Θ' r k (i :: w₀)) =
      Q_arr jet_c Γ Θ' r (k + 1) w₀ := by
  classical
  unfold Q_arr
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro leftColor _
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Fin s))
  rintro ⟨i, rightColor⟩
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_cons]
  have hperm :
      (List.ofFn leftColor ++ List.ofFn rightColor ++ (i :: w₀)).Perm
        (List.ofFn leftColor ++ i :: List.ofFn rightColor ++ w₀) := by
    simp only [List.append_assoc, List.cons_append]
    exact List.Perm.append_left (List.ofFn leftColor) List.perm_middle
  have hprod :
      (∏ q : Fin (k + 1), Θ' ((Fin.cons i rightColor : Fin (k + 1) → Fin s) q)) =
        Θ' i * ∏ q : Fin k, Θ' (rightColor q) := by
    rw [Fin.prod_univ_succ]
    rfl
  rw [hjet_perm hperm, hprod]
  ring

private theorem P_arr_eq_sum_Q_arr {m' s : ℕ} {c : Retest.OrdinaryChart Unit}
    (jet_c : List (Fin s) → ComplexChartGerm c)
    (hjet_perm : ∀ {w₁ w₂ : List (Fin s)}, w₁.Perm w₂ → jet_c w₁ = jet_c w₂)
    (Γ Θ' : Fin s → Retest.CoefficientArray m' (ComplexChartGerm c))
    (m : ℕ) (w₀ : List (Fin s)) :
    P_arr jet_c Γ Θ' m w₀ =
      ∑ r ∈ Finset.range (m + 1), m.choose r • Q_arr jet_c Γ Θ' r (m - r) w₀ := by
  induction m generalizing w₀ with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, Nat.choose_self, one_smul]
    unfold P_arr Q_arr
    have huniq : Unique (Fin 0 → Fin s) := inferInstance
    rw [Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique]
    simp
  | succ m ih =>
    rw [P_arr_succ jet_c hjet_perm Γ Θ' m w₀]
    simp_rw [ih, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_comm (s := Finset.univ), Finset.sum_comm (s := Finset.univ)]
    simp_rw [← Finset.smul_sum, sum_Γ_mul_Q_arr jet_c hjet_perm Γ Θ',
      sum_Θ_mul_Q_arr jet_c hjet_perm Γ Θ']
    rw [Finset.sum_range_succ (fun r => m.choose r • Q_arr jet_c Γ Θ' (r + 1) (m - r) w₀) m,
      Finset.sum_range_succ' (fun r => m.choose r • Q_arr jet_c Γ Θ' r (m - r + 1) w₀) m]
    rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ' _ m]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, one_smul]
    have hmid :
        (∑ r ∈ Finset.range m, m.choose r • Q_arr jet_c Γ Θ' (r + 1) (m - r) w₀) +
          (∑ r ∈ Finset.range m, m.choose (r + 1) • Q_arr jet_c Γ Θ' (r + 1) (m - (r + 1) + 1) w₀) =
        ∑ r ∈ Finset.range m,
          (m + 1).choose (r + 1) • Q_arr jet_c Γ Θ' (r + 1) (m + 1 - (r + 1)) w₀ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hrm : r < m := Finset.mem_range.mp hr
      have hsub1 : m - r = m + 1 - (r + 1) := by omega
      have hsub2 : m - (r + 1) + 1 = m + 1 - (r + 1) := by omega
      rw [hsub1, hsub2, ← add_nsmul, Nat.choose_succ_succ]
    rw [← hmid]
    abel

private def Q_norm {m' s : ℕ} {c : Retest.OrdinaryChart Unit}
    (jet_c : List (Fin s) → ComplexChartGerm c)
    (Γ Θ' : Fin s → Retest.CoefficientArray m' (ComplexChartGerm c))
    (r k : ℕ) :
    Retest.CoefficientArray m' (ComplexChartGerm c) :=
  Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
    (chartConstant c ((r.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹)) *
  Q_arr jet_c Γ Θ' r k []

private theorem homogAnalytic_add_eq_sum_Q_norm {m' s : ℕ} {c : Retest.OrdinaryChart Unit}
    (jet_c : List (Fin s) → ComplexChartGerm c)
    (hjet_perm : ∀ {w₁ w₂ : List (Fin s)}, w₁.Perm w₂ → jet_c w₁ = jet_c w₂)
    (Γ Θ' : Fin s → Retest.CoefficientArray m' (ComplexChartGerm c))
    (m : ℕ) :
    homogAnalytic jet_c (fun i => Γ i + Θ' i) m =
      ∑ r ∈ Finset.range (m + 1), Q_norm jet_c Γ Θ' r (m - r) := by
  have hP : homogAnalytic jet_c (fun i => Γ i + Θ' i) m =
      Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
        (chartConstant c ((m.factorial : ℂ)⁻¹)) *
      P_arr jet_c Γ Θ' m [] := by
    unfold homogAnalytic P_arr
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro color _
    rw [List.append_nil, ← mul_assoc, ← map_mul]
  rw [hP, P_arr_eq_sum_Q_arr jet_c hjet_perm Γ Θ' m [], Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrm : r ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  unfold Q_norm
  rw [nsmul_eq_mul, ← mul_assoc]
  congr 1
  have hcast :
      (m.choose r : Retest.CoefficientArray m' (ComplexChartGerm c)) =
        Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
          (chartConstant c (m.choose r : ℂ)) := by
    change (m.choose r : Retest.CoefficientArray m' (ComplexChartGerm c)) =
      ((Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)).comp (chartConstantHom c))
        (m.choose r)
    exact (map_natCast _ (m.choose r)).symm
  rw [hcast, ← map_mul]
  congr 1
  change chartConstantHom c ((m.factorial : ℂ)⁻¹) * chartConstantHom c (m.choose r : ℂ) =
    chartConstantHom c ((r.factorial : ℂ)⁻¹ * ((m - r).factorial : ℂ)⁻¹)
  rw [← map_mul (chartConstantHom c)]
  congr 1
  have hchoose : (m.choose r : ℂ) * (r.factorial : ℂ) * ((m - r).factorial : ℂ) = (m.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrm
  have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkf : ((m - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcf : (m.choose r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hrm))
  rw [← hchoose]
  field_simp [hrf, hkf, hcf]

private theorem Q_norm_coeff_eq_zero_of_le {m' s : ℕ} {c : Retest.OrdinaryChart Unit}
    {H : Set (Retest.FlagExponent m')} (hH : Retest.PrefixLeftFinite H)
    (hposH : ∀ β ∈ H, 0 < β)
    (jet_c : List (Fin s) → ComplexChartGerm c)
    (Γ Θ' : Fin s → Retest.CoefficientArray m' (ComplexChartGerm c))
    (hΓ : ∀ i, Function.support (Γ i).coeff ⊆ H)
    (hΘ' : ∀ i, Function.support (Θ' i).coeff ⊆ H)
    (g : Retest.FlagExponent m') (r k : ℕ)
    (hbound : Retest.coefficientDegreeBound hH hposH g ≤ r + k) :
    (Q_norm jet_c Γ Θ' r k).coeff g = 0 := by
  classical
  unfold Q_norm Q_arr
  rw [Retest.CoefficientArray.coeff_constantHom_mul, Retest.CoefficientArray.coeff_sum]
  suffices hsum :
      (∑ leftColor : Fin r → Fin s,
        (∑ rightColor : Fin k → Fin s,
          Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
            (jet_c (List.ofFn leftColor ++ List.ofFn rightColor ++ [])) *
          (∏ i : Fin r, Γ (leftColor i)) * (∏ j : Fin k, Θ' (rightColor j))).coeff g) = 0 by
    rw [hsum, mul_zero]
  apply Finset.sum_eq_zero
  intro leftColor _
  rw [Retest.CoefficientArray.coeff_sum]
  apply Finset.sum_eq_zero
  intro rightColor _
  rw [mul_assoc, Retest.CoefficientArray.coeff_constantHom_mul]
  have hprod : ((∏ i : Fin r, Γ (leftColor i)) * (∏ j : Fin k, Θ' (rightColor j))).coeff g = 0 := by
    by_contra hne
    rcases Retest.CoefficientArray.support_mul_subset
        (∏ i : Fin r, Γ (leftColor i)) (∏ j : Fin k, Θ' (rightColor j)) hne with
      ⟨g₁, hg₁, g₂, hg₂, hg⟩
    obtain ⟨t₁, ht₁⟩ := Retest.CoefficientArray.coefficientTuples_nonempty_of_prod_ne_zero
      hH hposH (fun i => Γ (leftColor i)) (fun i => hΓ (leftColor i)) hg₁
    obtain ⟨t₂, ht₂⟩ := Retest.CoefficientArray.coefficientTuples_nonempty_of_prod_ne_zero
      hH hposH (fun j => Θ' (rightColor j)) (fun j => hΘ' (rightColor j)) hg₂
    have hw₁ : List.ofFn t₁ ∈ Retest.coefficientWords H g₁ := Retest.coefficientTuples_ofFn ht₁
    have hw₂ : List.ofFn t₂ ∈ Retest.coefficientWords H g₂ := Retest.coefficientTuples_ofFn ht₂
    have hw : List.ofFn t₁ ++ List.ofFn t₂ ∈ Retest.coefficientWords H g := by
      refine ⟨?_, ?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with hl | hr
        · exact hw₁.1 a hl
        · exact hw₂.1 a hr
      · rw [List.sum_append, hw₁.2, hw₂.2]
        exact hg
    have hlt := Retest.coefficientWord_length_lt_bound hH hposH hw
    rw [List.length_append, List.length_ofFn, List.length_ofFn] at hlt
    exact (not_lt_of_ge hbound) hlt
  rw [hprod, mul_zero]

private theorem sum_triangle_eq_sum_square {R : Type*} [AddCommMonoid R]
    (N : ℕ) (F : ℕ → ℕ → R) (hzero : ∀ r k, N ≤ r + k → F r k = 0) :
    (∑ m ∈ Finset.range N, ∑ r ∈ Finset.range (m + 1), F r (m - r)) =
      ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range N, F r k := by
  classical
  rw [Finset.sum_sigma', Finset.sum_comm (s := Finset.range N), ← Finset.sum_product']
  have hfilter :
      (∑ q ∈ Finset.range N ×ˢ Finset.range N, F q.1 q.2) =
        ∑ q ∈ (Finset.range N ×ˢ Finset.range N).filter (fun q => q.1 + q.2 < N), F q.1 q.2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hnot
    rw [Finset.mem_filter] at hnot
    exact hzero q.1 q.2 (not_lt.mp fun hlt => hnot ⟨hq, hlt⟩)
  rw [hfilter]
  apply Finset.sum_bij (fun p _ => (p.2, p.1 - p.2))
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨m₁, r₁⟩ hp₁ ⟨m₂, r₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    simp only [Prod.mk.injEq] at heq
    have hm : m₁ = m₂ := by omega
    have hr : r₁ = r₂ := by omega
    subst hm
    subst hr
    rfl
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · ext
      · rfl
      · dsimp; omega
  · intro p _
    rfl

/-! ### Section D.3: Replay and transport assembly -/

private theorem support_S_pos_subset {m n s : ℕ} {b : Space n}
    (S : Fin s → PairedArray m n b) (hS : ∀ i, (S i).IsPositive) (sign : Bool) (i : Fin s) :
    Function.support ((pairedArrayInChart () (S i) sign).removeConstant).coeff ⊆
      arrayIncrementSupport S sign := by
  intro ν hν
  rw [Retest.CoefficientArray.support_removeConstant] at hν
  have hne : ((S i) sign).coeff ν ≠ 0 := fun h0 => hν.1 (ComplexChartGerm.ext h0)
  have hne0 : ν ≠ 0 := hν.2
  have hpos_ν : 0 < ν :=
    lt_of_le_of_ne (not_lt.mp fun hlt => hne (hS i sign ν hlt)) hne0.symm
  exact ⟨hpos_ν, i, hne⟩

private theorem S0_coeff_eq_homogAnalytic_sum {m n s : ℕ} {b : Space n}
    (h : ComplexSpace s → ℂ) (ℓ : Space n → ComplexSpace s)
    (hh : AnalyticAt ℂ h (ℓ b)) (hℓA : AnalyticAt ℝ ℓ b)
    (S : Fin s → PairedArray m n b) (hS : ∀ i, (S i).IsPositive)
    (S₀ : PairedArray m n b)
    (hS₀ : ∀ sign ν, (((S₀ sign).coeff ν : ComplexOrdinaryGerm b) : Germ (𝓝 b) ℂ) =
      arrayAnalyticCoefficient h ℓ S sign ν)
    (sign : Bool) (ν : Retest.FlagExponent m) (N : ℕ)
    (hN : ∀ word ∈ Retest.coefficientWords (arrayIncrementSupport S sign) ν, word.length < N) :
    (pairedArrayInChart () S₀ sign).coeff ν =
      (∑ k ∈ Finset.range N,
        homogAnalytic (jetGerm h ℓ hh hℓA)
          (fun i => (pairedArrayInChart () (S i) sign).removeConstant) k).coeff ν := by
  apply toGerm_injective
  rw [toGerm_homogAnalytic_sum_eq_arrayAnalyticCoefficient h ℓ S sign
    (jetGerm h ℓ hh hℓA) (fun _ => rfl) (arrayIncrementSupport_prefix S sign)
    (fun _ h => h.1) Set.Subset.rfl (support_S_pos_subset S hS sign) ν N hN]
  exact hS₀ sign ν

private theorem support_S0_subset_closure {m n s : ℕ} {b : Space n}
    (h : ComplexSpace s → ℂ) (ℓ : Space n → ComplexSpace s)
    (hh : AnalyticAt ℂ h (ℓ b)) (hℓA : AnalyticAt ℝ ℓ b)
    (S : Fin s → PairedArray m n b) (hS : ∀ i, (S i).IsPositive)
    (S₀ : PairedArray m n b)
    (hS₀ : ∀ sign ν, (((S₀ sign).coeff ν : ComplexOrdinaryGerm b) : Germ (𝓝 b) ℂ) =
      arrayAnalyticCoefficient h ℓ S sign ν)
    (sign : Bool) :
    Function.support (pairedArrayInChart () S₀ sign).coeff ⊆
      (AddSubmonoid.closure (arrayIncrementSupport S sign) : Set (Retest.FlagExponent m)) := by
  intro ν hν
  let hB_S := arrayIncrementSupport_prefix S sign
  have hpos_S : ∀ β ∈ arrayIncrementSupport S sign, 0 < β := fun _ h => h.1
  let N := Retest.coefficientDegreeBound hB_S hpos_S ν
  have heq := S0_coeff_eq_homogAnalytic_sum h ℓ hh hℓA S hS S₀ hS₀ sign ν N
    (fun _ hw => Retest.coefficientWord_length_lt_bound hB_S hpos_S hw)
  rw [Function.mem_support, heq] at hν
  exact support_homogAnalytic_sum_subset_closure (jetGerm h ℓ hh hℓA)
    (fun i => (pairedArrayInChart () (S i) sign).removeConstant)
    (support_S_pos_subset S hS sign) N hν

private theorem insTransport_S0_coeff_eq_homog_sum {m m' n o s : ℕ} {b : Space n} {pt : Space o}
    (e : Retest.FlagInsertion m m')
    (φ : Retest.OrdinaryChartMap
      ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
      ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit))
    {B H : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β) (_hH : Retest.PrefixLeftFinite H)
    (_hposH : ∀ β ∈ H, 0 < β) (hBH : B ⊆ H)
    (Δ : Fin n → Retest.CoefficientArray m'
      (ComplexChartGerm ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)))
    (h : ComplexSpace s → ℂ) (ℓ : Space n → ComplexSpace s)
    (hh : AnalyticAt ℂ h (ℓ b)) (hℓA : AnalyticAt ℝ ℓ b)
    (S : Fin s → PairedArray m n b) (hS : ∀ i, (S i).IsPositive)
    (S₀ : PairedArray m n b)
    (hS₀ : ∀ sign ν, (((S₀ sign).coeff ν : ComplexOrdinaryGerm b) : Germ (𝓝 b) ℂ) =
      arrayAnalyticCoefficient h ℓ S sign ν)
    (sign : Bool)
    (heS : e.map '' arrayIncrementSupport S sign ⊆ H)
    (g : Retest.FlagExponent m') (N : ℕ)
    (hN : ∀ word ∈ Retest.coefficientWords H g, word.length < N) :
    (insTransport e φ hB hpos Δ (pairedArrayInChart () S₀ sign)).coeff g =
      (insTransport e φ hB hpos Δ
        (∑ k ∈ Finset.range N,
          homogAnalytic (jetGerm h ℓ hh hℓA)
            (fun i => (pairedArrayInChart () (S i) sign).removeConstant) k)).coeff g := by
  classical
  let B_S := arrayIncrementSupport S sign
  have hB_S : Retest.PrefixLeftFinite B_S := arrayIncrementSupport_prefix S sign
  have hpos_S : ∀ β ∈ B_S, 0 < β := fun _ h => h.1
  let A_S : Set (Retest.FlagExponent m) := AddSubmonoid.closure B_S
  have hA_S : Retest.PrefixLeftFinite A_S := hB_S.addSubmonoid_closure hpos_S
  let A_raw : Set (Retest.FlagExponent m') := e.map '' A_S
  have hA_raw : Retest.PrefixLeftFinite A_raw := e.prefixLeftFinite hA_S
  let S₀_arr := pairedArrayInChart () S₀ sign
  let P_sum := ∑ k ∈ Finset.range N,
    homogAnalytic (jetGerm h ℓ hh hℓA)
      (fun i => (pairedArrayInChart () (S i) sign).removeConstant) k
  have hsupp_S0 : Function.support (S₀_arr.refine e).coeff ⊆ A_raw := by
    rw [Retest.CoefficientArray.support_refine]
    exact Set.image_mono (support_S0_subset_closure h ℓ hh hℓA S hS S₀ hS₀ sign)
  have hsupp_P : Function.support (P_sum.refine e).coeff ⊆ A_raw := by
    rw [Retest.CoefficientArray.support_refine]
    exact Set.image_mono (support_homogAnalytic_sum_subset_closure (jetGerm h ℓ hh hℓA)
      (fun i => (pairedArrayInChart () (S i) sign).removeConstant)
      (support_S_pos_subset S hS sign) N)
  have hc1 := Retest.CoefficientArray.transport_coeff_of_support_subset
    (S₀_arr.refine e) hA_raw hB hpos (fun p => coordinateTaylorJet φ Δ p.2) hsupp_S0
  have hc2 := Retest.CoefficientArray.transport_coeff_of_support_subset
    (P_sum.refine e) hA_raw hB hpos (fun p => coordinateTaylorJet φ Δ p.2) hsupp_P
  change ((S₀_arr.refine e).transport hB hpos (fun p => coordinateTaylorJet φ Δ p.2)).coeff g =
    ((P_sum.refine e).transport hB hpos (fun p => coordinateTaylorJet φ Δ p.2)).coeff g
  rw [congrFun hc1 g, congrFun hc2 g]
  unfold Retest.coefficientTransport Retest.extractTaylorCoefficient
  apply Finset.sum_congr rfl
  intro p hp
  have hp' : p ∈ Retest.taylorCoefficientFiber A_raw B g := by simpa using hp
  rcases hp'.1 with ⟨ν, _, hνmap⟩
  dsimp only
  rw [← hνmap, Retest.CoefficientArray.coeff_refine_map, Retest.CoefficientArray.coeff_refine_map]
  refine congrArg (coordinateTaylorJet φ Δ p.2) ?_
  refine S0_coeff_eq_homogAnalytic_sum h ℓ hh hℓA S hS S₀ hS₀ sign ν N ?_
  intro word hw
  have hw_append : word.map e.map ++ p.2 ∈ Retest.coefficientWords H g := by
    refine ⟨?_, ?_⟩
    · intro β hβ
      rcases List.mem_append.mp hβ with hl | hr
      · rcases List.mem_map.mp hl with ⟨α, hα, rfl⟩
        exact heS ⟨α, hw.1 α hα, rfl⟩
      · exact hBH (hp'.2.1 β hr)
    · rw [List.sum_append]
      have hmap_sum : (word.map e.map).sum = p.1 := by
        change (word.map e.addMonoidHom).sum = p.1
        rw [← map_list_sum, hw.2]
        exact hνmap
      rw [hmap_sum]
      exact hp'.2.2
  have hlt := hN _ hw_append
  rw [List.length_append, List.length_map] at hlt
  exact lt_of_le_of_lt (Nat.le_add_right _ _) hlt

private theorem support_insTransport_subset_positiveClosure {m m' n o : ℕ}
    {b : Space n} {pt : Space o}
    (e : Retest.FlagInsertion m m')
    (φ : Retest.OrdinaryChartMap
      ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
      ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit))
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    {B_S : Set (Retest.FlagExponent m)} (hpos_S : ∀ β ∈ B_S, 0 < β)
    (Δ : Fin n → Retest.CoefficientArray m'
      (ComplexChartGerm ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)))
    (a : Retest.CoefficientArray m
      (ComplexChartGerm ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit)))
    (ha : Function.support a.coeff ⊆ B_S) :
    Function.support (insTransport e φ hB hpos Δ a).coeff ⊆
      Retest.positiveClosureAlphabet (B ∪ e.map '' B_S) := by
  intro g hg
  rcases (a.refine e).support_transport_subset hB hpos
      (fun p => coordinateTaylorJet φ Δ p.2) hg with
    ⟨raw, hraw, inc, hinc, rfl⟩
  rw [Retest.CoefficientArray.support_refine] at hraw
  rcases hraw with ⟨old, hold, rfl⟩
  have hold_B : old ∈ B_S := ha hold
  have hraw_pos : 0 < e.map old := e.positive (hpos_S old hold_B)
  have hinc_nonneg : 0 ≤ inc := Retest.nonneg_of_mem_positiveClosure hpos hinc
  have hg_pos : 0 < e.map old + inc := add_pos_of_pos_of_nonneg hraw_pos hinc_nonneg
  refine ⟨?_, ne_of_gt hg_pos⟩
  apply (AddSubmonoid.closure (B ∪ e.map '' B_S)).add_mem
  · exact AddSubmonoid.subset_closure (Or.inr ⟨old, hold_B, rfl⟩)
  · exact AddSubmonoid.closure_mono Set.subset_union_left hinc

private theorem support_removeConstant_cplxTaylorGerm_subset_positiveClosure
    {Context : Type*} {c d : Retest.OrdinaryChart Context} {m m' : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β) (B_S : Set (Retest.FlagExponent m))
    (e : Retest.FlagInsertion m m')
    (Δ : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (f : ComplexChartGerm d) :
    Function.support ((cplxTaylorGerm φ hB hpos Δ f).removeConstant).coeff ⊆
      Retest.positiveClosureAlphabet (B ∪ e.map '' B_S) := by
  intro g hg
  rw [Retest.CoefficientArray.support_removeConstant] at hg
  refine ⟨?_, hg.2⟩
  exact AddSubmonoid.closure_mono Set.subset_union_left
    (support_cplxTaylorGerm_subset φ hB hpos Δ f hg.1)

private theorem U_removeConstant_eq_add {m m' n o s : ℕ} {b : Space n} {pt : Space o}
    (e : Retest.FlagInsertion m m')
    (φ : Retest.OrdinaryChartMap
      ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
      ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit))
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (Δ : Fin n → Retest.CoefficientArray m'
      (ComplexChartGerm ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)))
    (ℓ : Space n → ComplexSpace s) (hℓ_coord : ∀ i, AnalyticAt ℝ (fun t => ℓ t i) b)
    (S : Fin s → PairedArray m n b) (hS : ∀ i, (S i).IsPositive)
    (hℓ : ∀ i sign, ((((S i) sign).coeff 0 : ComplexOrdinaryGerm b) : Germ (𝓝 b) ℂ) =
      ((fun t => ℓ t i) : Germ (𝓝 b) ℂ))
    (U : Fin s → PairedArray m' o pt) (sign : Bool)
    (hU_eq : ∀ i, pairedArrayInChart () (U i) sign =
      insTransport e φ hB hpos Δ (pairedArrayInChart () (S i) sign))
    (i : Fin s) :
    (pairedArrayInChart () (U i) sign).removeConstant =
      (cplxTaylorGerm φ hB hpos Δ (ℓGerm ℓ hℓ_coord i)).removeConstant +
        insTransport e φ hB hpos Δ ((pairedArrayInChart () (S i) sign).removeConstant) := by
  let d : Retest.OrdinaryChart Unit := {context := (), dimension := n, point := b}
  have hc0 : (pairedArrayInChart () (S i) sign).coeff 0 = ℓGerm ℓ hℓ_coord i := by
    apply toGerm_injective
    exact hℓ i sign
  have hS_decomp : pairedArrayInChart () (S i) sign =
      Retest.CoefficientArray.constantHom m (ComplexChartGerm d) (ℓGerm ℓ hℓ_coord i) +
        (pairedArrayInChart () (S i) sign).removeConstant := by
    rw [← hc0, add_comm, Retest.CoefficientArray.removeConstant_add_constant]
  have hU_decomp : pairedArrayInChart () (U i) sign =
      cplxTaylorGerm φ hB hpos Δ (ℓGerm ℓ hℓ_coord i) +
        insTransport e φ hB hpos Δ ((pairedArrayInChart () (S i) sign).removeConstant) := by
    rw [hU_eq i]
    conv_lhs => rw [hS_decomp]
    rw [insTransport_add, insTransport_constantHom]
  have hΘ'_zero :
      (insTransport e φ hB hpos Δ ((pairedArrayInChart () (S i) sign).removeConstant)).coeff 0 = 0 := by
    by_contra hne
    have hmem := support_insTransport_subset_positiveClosure e φ hB hpos
      (fun _ h => h.1) Δ ((pairedArrayInChart () (S i) sign).removeConstant)
      (support_S_pos_subset S hS sign i) hne
    exact hmem.2 rfl
  apply Retest.CoefficientArray.ext
  funext g
  rw [Retest.CoefficientArray.coeff_removeConstant, hU_decomp,
    Retest.CoefficientArray.coeff_add, Pi.add_apply,
    Retest.CoefficientArray.coeff_add, Pi.add_apply,
    Retest.CoefficientArray.coeff_removeConstant]
  by_cases hg : g = 0
  · subst g
    simp [hΘ'_zero]
  · simp [hg]

private theorem insTransport_homogAnalytic_coeff_eq_sum_Q_norm
    {m m' n o s : ℕ} {b : Space n} {pt : Space o}
    (e : Retest.FlagInsertion m m')
    (φ : Retest.OrdinaryChartMap
      ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
      ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit))
    {B H : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β) (hH : Retest.PrefixLeftFinite H)
    (hposH : ∀ β ∈ H, 0 < β) (hBH : B ⊆ H)
    (Δ : Fin n → Retest.CoefficientArray m'
      (ComplexChartGerm ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)))
    (hsupp : ∀ β, (∃ j, (Δ j).coeff β ≠ 0) → β ∈ B)
    (h : ComplexSpace s → ℂ) (ℓ : Space n → ComplexSpace s)
    (hh : AnalyticAt ℂ h (ℓ b)) (hℓA : AnalyticAt ℝ ℓ b)
    (hℓ_coord : ∀ i, AnalyticAt ℝ (fun t => ℓ t i) b)
    (S_pos : Fin s → Retest.CoefficientArray m
      (ComplexChartGerm ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit)))
    (hΘ'_supp : ∀ i, Function.support (insTransport e φ hB hpos Δ (S_pos i)).coeff ⊆ H)
    (k : ℕ) (g : Retest.FlagExponent m') (N : ℕ)
    (hN : ∀ word ∈ Retest.coefficientWords H g, word.length < N) :
    (insTransport e φ hB hpos Δ (homogAnalytic (jetGerm h ℓ hh hℓA) S_pos k)).coeff g =
      ∑ r ∈ Finset.range N,
        (Q_norm (fun w₀ => ComplexChartMap.pullback φ (jetGerm h ℓ hh hℓA w₀))
          (fun i => (cplxTaylorGerm φ hB hpos Δ (ℓGerm ℓ hℓ_coord i)).removeConstant)
          (fun i => insTransport e φ hB hpos Δ (S_pos i)) r k).coeff g := by
  classical
  let c : Retest.OrdinaryChart Unit := {context := (), dimension := o, point := pt}
  let d : Retest.OrdinaryChart Unit := {context := (), dimension := n, point := b}
  let jet_c (w₀ : List (Fin s)) : ComplexChartGerm c :=
    ComplexChartMap.pullback φ (jetGerm h ℓ hh hℓA w₀)
  let Γ (i : Fin s) : Retest.CoefficientArray m' (ComplexChartGerm c) :=
    (cplxTaylorGerm φ hB hpos Δ (ℓGerm ℓ hℓ_coord i)).removeConstant
  let Θ' (i : Fin s) : Retest.CoefficientArray m' (ComplexChartGerm c) :=
    insTransport e φ hB hpos Δ (S_pos i)
  have hΓ_supp (i : Fin s) :
      Function.support (Γ i).coeff ⊆ (AddSubmonoid.closure H : Set (Retest.FlagExponent m')) :=
    support_removeConstant_cplxTaylorGerm_subset φ hB hpos hBH Δ (ℓGerm ℓ hℓ_coord i)
  let L_trunc (rightColor : Fin k → Fin s) : Retest.CoefficientArray m' (ComplexChartGerm c) :=
    ∑ r ∈ Finset.range N,
      ∑ leftColor : Fin r → Fin s,
        Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
          (chartConstant c ((r.factorial : ℂ)⁻¹) *
            jet_c (List.ofFn leftColor ++ List.ofFn rightColor)) *
        ∏ p : Fin r, Γ (leftColor p)
  have hterm (rightColor : Fin k → Fin s) :
      (cplxTaylorGerm φ hB hpos Δ (jetGerm h ℓ hh hℓA (List.ofFn rightColor)) *
        ∏ q : Fin k, Θ' (rightColor q)).coeff g =
      (L_trunc rightColor * ∏ q : Fin k, Θ' (rightColor q)).coeff g := by
    have hL_supp :
        Function.support
          (cplxTaylorGerm φ hB hpos Δ (jetGerm h ℓ hh hℓA (List.ofFn rightColor))).coeff ⊆
          (AddSubmonoid.closure H : Set (Retest.FlagExponent m')) :=
      fun _ hν => AddSubmonoid.closure_mono hBH (support_cplxTaylorGerm_subset φ hB hpos Δ _ hν)
    have hLt_supp :
        Function.support (L_trunc rightColor).coeff ⊆
          (AddSubmonoid.closure H : Set (Retest.FlagExponent m')) := by
      intro ν hν
      by_contra hn
      apply hν
      dsimp only [L_trunc]
      rw [Retest.CoefficientArray.coeff_sum]
      apply Finset.sum_eq_zero
      intro r _
      rw [Retest.CoefficientArray.coeff_sum]
      apply Finset.sum_eq_zero
      intro leftColor _
      rw [Retest.CoefficientArray.coeff_constantHom_mul]
      have hprod : (∏ p : Fin r, Γ (leftColor p)).coeff ν = 0 := by
        by_contra hne
        exact hn (Retest.CoefficientArray.support_prod_fin_submonoid (AddSubmonoid.closure H)
          (fun p => Γ (leftColor p)) (fun p => hΓ_supp (leftColor p)) hne)
      rw [hprod, mul_zero]
    have hR_supp :
        Function.support (∏ q : Fin k, Θ' (rightColor q)).coeff ⊆
          (AddSubmonoid.closure H : Set (Retest.FlagExponent m')) :=
      Retest.CoefficientArray.support_prod_fin_submonoid (AddSubmonoid.closure H)
        (fun q => Θ' (rightColor q))
        (fun q _ hx => AddSubmonoid.subset_closure (hΘ'_supp (rightColor q) hx))
    rw [Retest.CoefficientArray.coeff_mul_of_support_subset _ _
        (hH.addSubmonoid_closure hposH) (hH.addSubmonoid_closure hposH) hL_supp hR_supp g,
      Retest.CoefficientArray.coeff_mul_of_support_subset _ _
        (hH.addSubmonoid_closure hposH) (hH.addSubmonoid_closure hposH) hLt_supp hR_supp g]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.mem_antidiagonal.mp hp
    by_cases hR0 : (∏ q : Fin k, Θ' (rightColor q)).coeff p.2 = 0
    · rw [hR0, mul_zero, mul_zero]
    · congr 1
      obtain ⟨t₂, ht₂⟩ := Retest.CoefficientArray.coefficientTuples_nonempty_of_prod_ne_zero
        hH hposH (fun q => Θ' (rightColor q)) (fun q => hΘ'_supp (rightColor q)) hR0
      have hw₂ : List.ofFn t₂ ∈ Retest.coefficientWords H p.2 := Retest.coefficientTuples_ofFn ht₂
      refine cplxTaylorGerm_jetGerm_coeff_eq φ hB hpos hH hposH hBH Δ hsupp h ℓ hh hℓA hℓ_coord
        (List.ofFn rightColor) p.1 N ?_
      intro w hw₁
      have hw_app : w ++ List.ofFn t₂ ∈ Retest.coefficientWords H g := by
        refine ⟨?_, ?_⟩
        · intro β hβ
          rcases List.mem_append.mp hβ with hl | hr
          · exact hw₁.1 β hl
          · exact hw₂.1 β hr
        · rw [List.sum_append, hw₁.2, hw₂.2]
          exact hp'.2.2
      have hlt := hN _ hw_app
      rw [List.length_append] at hlt
      exact lt_of_le_of_lt (Nat.le_add_right _ _) hlt
  unfold homogAnalytic
  rw [insTransport_sum, Retest.CoefficientArray.coeff_sum]
  have hstep1 (rightColor : Fin k → Fin s) :
      (insTransport e φ hB hpos Δ
        (Retest.CoefficientArray.constantHom m (ComplexChartGerm d)
          (chartConstant d ((k.factorial : ℂ)⁻¹) * jetGerm h ℓ hh hℓA (List.ofFn rightColor)) *
          ∏ q : Fin k, S_pos (rightColor q))).coeff g =
      (chartConstant c ((k.factorial : ℂ)⁻¹)) *
        (L_trunc rightColor * ∏ q : Fin k, Θ' (rightColor q)).coeff g := by
    rw [insTransport_mul, insTransport_constantHom, cplxTaylorGerm_mul,
      cplxTaylorGerm_chartConstant, insTransport_prod, mul_assoc,
      Retest.CoefficientArray.coeff_constantHom_mul, hterm rightColor]
  have hstep2 (rightColor : Fin k → Fin s) :
      (chartConstant c ((k.factorial : ℂ)⁻¹)) *
        (L_trunc rightColor * ∏ q : Fin k, Θ' (rightColor q)).coeff g =
      ∑ r ∈ Finset.range N,
        ∑ leftColor : Fin r → Fin s,
          (Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
            (chartConstant c ((r.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹)) *
            (Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
              (jet_c (List.ofFn leftColor ++ List.ofFn rightColor ++ [])) *
              (∏ p : Fin r, Γ (leftColor p)) * (∏ q : Fin k, Θ' (rightColor q)))).coeff g := by
    dsimp only [L_trunc]
    rw [Finset.sum_mul, Retest.CoefficientArray.coeff_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_mul, Retest.CoefficientArray.coeff_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro leftColor _
    rw [← Retest.CoefficientArray.coeff_constantHom_mul]
    refine congrArg (fun a : Retest.CoefficientArray m' (ComplexChartGerm c) => a.coeff g) ?_
    rw [List.append_nil]
    have hconst :
        Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
          (chartConstant c ((k.factorial : ℂ)⁻¹)) *
        Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
          (chartConstant c ((r.factorial : ℂ)⁻¹) *
            jet_c (List.ofFn leftColor ++ List.ofFn rightColor)) =
        Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
          (chartConstant c ((r.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹)) *
        Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
          (jet_c (List.ofFn leftColor ++ List.ofFn rightColor)) := by
      rw [← map_mul, ← map_mul]
      refine congrArg (Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)) ?_
      change chartConstantHom c ((k.factorial : ℂ)⁻¹) *
          (chartConstantHom c ((r.factorial : ℂ)⁻¹) * _) =
        chartConstantHom c ((r.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹) * _
      rw [map_mul (chartConstantHom c)]
      ring
    calc
      Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
          (chartConstant c ((k.factorial : ℂ)⁻¹)) *
        (Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
          (chartConstant c ((r.factorial : ℂ)⁻¹) *
            jet_c (List.ofFn leftColor ++ List.ofFn rightColor)) *
          (∏ p : Fin r, Γ (leftColor p)) * (∏ q : Fin k, Θ' (rightColor q)))
        = (Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
            (chartConstant c ((k.factorial : ℂ)⁻¹)) *
          Retest.CoefficientArray.constantHom m' (ComplexChartGerm c)
            (chartConstant c ((r.factorial : ℂ)⁻¹) *
              jet_c (List.ofFn leftColor ++ List.ofFn rightColor))) *
          (∏ p : Fin r, Γ (leftColor p)) * (∏ q : Fin k, Θ' (rightColor q)) := by
            simp only [mul_assoc]
      _ = _ := by
        rw [hconst]
        simp only [mul_assoc]
  refine (Finset.sum_congr rfl (fun rightColor _ =>
    (hstep1 rightColor).trans (hstep2 rightColor))).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  unfold Q_norm Q_arr
  rw [Finset.mul_sum, Retest.CoefficientArray.coeff_sum]
  apply Finset.sum_congr rfl
  intro leftColor _
  rw [Finset.mul_sum, Retest.CoefficientArray.coeff_sum]




/-- The finite Taylor extraction of the analytic substitution `h(S)` at the limiting tuple `ℓ`
is the analytic substitution of the extracted inputs at `ℓ ∘ ord`.
Source: `04-calculus.tex:245–313,623–652,1089–1118`; `05-elimination.tex:1038–1051`. -/
theorem exists_taylorRetest_analytic {m m' n o : ℕ} {b : Space n} {pt : Space o}
    {s : ℕ} (D : Set (ComplexSpace s)) (hD : IsOpen D) (h : ComplexSpace s → ℂ)
    (hh : AnalyticOnNhd ℂ h D) (ℓ : Space n → ComplexSpace s) (hℓb : ℓ b ∈ D)
    (S : Fin s → PairedArray m n b) (hS : ∀ i, (S i).IsPositive)
    (hℓ : ∀ i sign, ((((S i) sign).coeff 0 : ComplexOrdinaryGerm b) : Germ (𝓝 b) ℂ) =
      ((fun t => ℓ t i) : Germ (𝓝 b) ℂ))
    (S₀ : PairedArray m n b)
    (hS₀ : ∀ sign ν, (((S₀ sign).coeff ν : ComplexOrdinaryGerm b) : Germ (𝓝 b) ℂ) =
      arrayAnalyticCoefficient h ℓ S sign ν)
    (e : Retest.FlagInsertion m m') (ord : Space o → Space n)
    (hordA : AnalyticAt ℝ ord pt) (hordb : ord pt = b)
    (inc : Fin n → PairedArray m' o pt)
    (hinc : ∀ j sign ν, ν ≤ 0 → ((inc j) sign).coeff ν = 0)
    (T : ∀ i, TaylorRetest
      (c := ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit))
      (m' := m') (pairedArrayInChart () (S i)))
    (hTins : ∀ i, (T i).insertion = e) (hTord : ∀ i, (T i).ordinary.toFun = ord)
    (hTinc : ∀ i sign j ν, (((T i).increment sign j).coeff ν).germ = ((inc j) sign).coeff ν)
    (U : Fin s → PairedArray m' o pt)
    (hU : ∀ i sign ν, ((T i).apply sign ν).germ = ((U i) sign).coeff ν)
    (U₀ : PairedArray m' o pt)
    (hU₀ : ∀ sign ν, (((U₀ sign).coeff ν : ComplexOrdinaryGerm pt) : Germ (𝓝 pt) ℂ) =
      arrayAnalyticCoefficient h (fun y => ℓ (ord y)) U sign ν) :
    ∃ E : TaylorRetest
        (c := ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit))
        (m' := m') (pairedArrayInChart () S₀),
      E.insertion = e ∧ E.ordinary.toFun = ord ∧
      (∀ sign j ν, ((E.increment sign j).coeff ν).germ = ((inc j) sign).coeff ν) ∧
      ∀ sign ν, (E.apply sign ν).germ = (U₀ sign).coeff ν := by
  have _ := hD
  let c : Retest.OrdinaryChart Unit := {context := (), dimension := o, point := pt}
  let d : Retest.OrdinaryChart Unit := {context := (), dimension := n, point := b}
  let φ : Retest.OrdinaryChartMap c d :=
    { toFun := ord, analytic := hordA, map_point := hordb }
  let E : TaylorRetest (c := c) (m' := m') (pairedArrayInChart () S₀) :=
    { insertion := e
      ordinary := φ
      increment := fun sign j => incArr inc sign j
      incrementSupport := fun sign => incSupp inc sign
      exact_increment_support := fun sign ν => incSupp_iff inc sign ν
      increment_left_finite := fun sign => incSupp_left inc sign
      increment_positive := fun sign ν hν => incSupp_pos inc hinc sign ν hν
      rawSupport := fun sign =>
        Function.support (e.seriesRingHom (pairedArrayInChart () S₀ sign).toHahnSeries).coeff
      raw_left_finite := fun sign => by
        rw [← Retest.CoefficientArray.toHahnSeries_refine]
        exact ((pairedArrayInChart () S₀ sign).refine e).prefixLeftFinite
      retained_support := fun _ => subset_rfl }
  have hTφ : ∀ i, (T i).ordinary = φ := fun i => ordinaryMap_ext (hTord i)
  have hTi : ∀ i sign, (T i).increment sign = fun j => incArr inc sign j := by
    intro i sign
    funext j
    apply Retest.CoefficientArray.ext
    funext ν
    exact ComplexChartGerm.ext (hTinc i sign j ν)
  have hTB : ∀ i sign, (T i).incrementSupport sign = incSupp inc sign := by
    intro i sign
    ext β
    rw [(T i).exact_increment_support sign β, incSupp_iff, hTi i sign]
  have hTapp : ∀ i sign ν, (T i).apply sign ν =
      (insTransport e φ (incSupp_left inc sign) (incSupp_pos inc hinc sign)
        (fun j => incArr inc sign j) (pairedArrayInChart () (S i) sign)).coeff ν :=
    fun i sign ν => congrFun (apply_eq_insTransport (T i) sign (incSupp_left inc sign)
      (incSupp_pos inc hinc sign) e φ (fun j => incArr inc sign j) (hTins i) (hTφ i)
      (hTi i sign) (hTB i sign)) ν
  have hU_eq : ∀ sign i, pairedArrayInChart () (U i) sign =
      insTransport e φ (incSupp_left inc sign) (incSupp_pos inc hinc sign)
        (fun j => incArr inc sign j) (pairedArrayInChart () (S i) sign) := by
    intro sign i
    apply Retest.CoefficientArray.ext
    funext ν
    apply ComplexChartGerm.ext
    exact (hU i sign ν).symm.trans (congrArg ComplexChartGerm.germ (hTapp i sign ν))
  have hh_at : AnalyticAt ℂ h (ℓ b) := hh (ℓ b) hℓb
  have hℓ_coord : ∀ i, AnalyticAt ℝ (fun t => ℓ t i) b :=
    analyticAt_limitTuple_coord S ℓ hℓ
  have hℓA : AnalyticAt ℝ ℓ b := analyticAt_limitTuple S ℓ hℓ
  refine ⟨E, rfl, rfl, fun _ _ _ => rfl, ?_⟩
  intro sign g
  rw [congrFun (apply_eq_insTransport E sign (incSupp_left inc sign)
    (incSupp_pos inc hinc sign) e φ (fun j => incArr inc sign j) rfl rfl rfl rfl) g]
  change ((insTransport e φ (incSupp_left inc sign) (incSupp_pos inc hinc sign)
      (fun j => incArr inc sign j) (pairedArrayInChart () S₀ sign)).coeff g).germ =
    ((pairedArrayInChart () U₀ sign).coeff g).germ
  congr 1
  let B := incSupp inc sign
  have hB : Retest.PrefixLeftFinite B := incSupp_left inc sign
  have hpos : ∀ β ∈ B, 0 < β := incSupp_pos inc hinc sign
  let Δ := fun j => incArr inc sign j
  have hsupp_Δ : ∀ β, (∃ j, (Δ j).coeff β ≠ 0) → β ∈ B :=
    fun β hβ => (incSupp_iff inc sign β).mpr hβ
  let B_S := arrayIncrementSupport S sign
  have hB_S : Retest.PrefixLeftFinite B_S := arrayIncrementSupport_prefix S sign
  have hpos_S : ∀ β ∈ B_S, 0 < β := fun _ h => h.1
  let B₀ : Set (Retest.FlagExponent m') := B ∪ e.map '' B_S
  have hB₀ : Retest.PrefixLeftFinite B₀ := hB.union (e.prefixLeftFinite hB_S)
  have hpos₀ : ∀ β ∈ B₀, 0 < β := by
    rintro β (hβ | hβ)
    · exact hpos β hβ
    · exact e.positive_image hpos_S β hβ
  let H : Set (Retest.FlagExponent m') := Retest.positiveClosureAlphabet B₀
  have hH : Retest.PrefixLeftFinite H := hB₀.positiveClosureAlphabet hpos₀
  have hposH : ∀ β ∈ H, 0 < β := Retest.positiveClosureAlphabet_positive hpos₀
  have hsub₀ : B₀ ⊆ H := Retest.subset_positiveClosureAlphabet hpos₀
  have hBH : B ⊆ H := Set.subset_union_left.trans hsub₀
  have heS : e.map '' B_S ⊆ H := Set.subset_union_right.trans hsub₀
  let S_pos (i : Fin s) := (pairedArrayInChart () (S i) sign).removeConstant
  let Γ (i : Fin s) := (cplxTaylorGerm φ hB hpos Δ (ℓGerm ℓ hℓ_coord i)).removeConstant
  let Θ' (i : Fin s) := insTransport e φ hB hpos Δ (S_pos i)
  have hΓ_H (i : Fin s) : Function.support (Γ i).coeff ⊆ H :=
    support_removeConstant_cplxTaylorGerm_subset_positiveClosure φ hB hpos B_S e Δ
      (ℓGerm ℓ hℓ_coord i)
  have hΘ'_H (i : Fin s) : Function.support (Θ' i).coeff ⊆ H :=
    support_insTransport_subset_positiveClosure e φ hB hpos hpos_S Δ (S_pos i)
      (support_S_pos_subset S hS sign i)
  have hU_pos (i : Fin s) : (pairedArrayInChart () (U i) sign).removeConstant = Γ i + Θ' i :=
    U_removeConstant_eq_add e φ hB hpos Δ ℓ hℓ_coord S hS hℓ U sign (hU_eq sign) i
  have hU_pos_H (i : Fin s) :
      Function.support ((pairedArrayInChart () (U i) sign).removeConstant).coeff ⊆ H := by
    intro ν hν
    rw [hU_pos i, Function.mem_support, Retest.CoefficientArray.coeff_add] at hν
    rcases Function.support_add _ _ hν with h1 | h2
    · exact hΓ_H i h1
    · exact hΘ'_H i h2
  have hU_supp_H : arrayIncrementSupport U sign ⊆ H := by
    rintro ν ⟨hν_pos, i, hne⟩
    apply hU_pos_H i
    rw [Function.mem_support, Retest.CoefficientArray.coeff_removeConstant,
      if_neg (ne_of_gt hν_pos)]
    intro h0
    exact hne (congrArg ComplexChartGerm.germ h0)
  let jet_c (w₀ : List (Fin s)) : ComplexChartGerm c :=
    ComplexChartMap.pullback φ (jetGerm h ℓ hh_at hℓA w₀)
  have hjet_perm : ∀ {w₁ w₂ : List (Fin s)}, w₁.Perm w₂ → jet_c w₁ = jet_c w₂ :=
    fun hp => congrArg (ComplexChartMap.pullback φ) (jetGerm_perm h ℓ hh_at hℓA hp)
  let N := Retest.coefficientDegreeBound hH hposH g
  have hN : ∀ word ∈ Retest.coefficientWords H g, word.length < N :=
    fun _ hw => Retest.coefficientWord_length_lt_bound hH hposH hw
  have h1 := insTransport_S0_coeff_eq_homog_sum e φ hB hpos hH hposH hBH Δ h ℓ hh_at hℓA
    S hS S₀ hS₀ sign heS g N hN
  have h2 :
      (insTransport e φ hB hpos Δ
        (∑ k ∈ Finset.range N, homogAnalytic (jetGerm h ℓ hh_at hℓA) S_pos k)).coeff g =
      ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range N, (Q_norm jet_c Γ Θ' r k).coeff g := by
    rw [insTransport_sum, Retest.CoefficientArray.coeff_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact insTransport_homogAnalytic_coeff_eq_sum_Q_norm e φ hB hpos hH hposH hBH Δ hsupp_Δ
      h ℓ hh_at hℓA hℓ_coord S_pos hΘ'_H k g N hN
  have h3 :
      (∑ k ∈ Finset.range N, ∑ r ∈ Finset.range N, (Q_norm jet_c Γ Θ' r k).coeff g) =
      (∑ m ∈ Finset.range N,
        homogAnalytic jet_c
          (fun i => (pairedArrayInChart () (U i) sign).removeConstant) m).coeff g := by
    rw [(sum_triangle_eq_sum_square N (fun r k => (Q_norm jet_c Γ Θ' r k).coeff g)
      (fun r k hbound => Q_norm_coeff_eq_zero_of_le hH hposH jet_c Γ Θ' hΓ_H hΘ'_H g r k hbound)).symm]
    rw [Retest.CoefficientArray.coeff_sum]
    apply Finset.sum_congr rfl
    intro m _
    simp_rw [hU_pos]
    rw [homogAnalytic_add_eq_sum_Q_norm jet_c hjet_perm Γ Θ' m,
      Retest.CoefficientArray.coeff_sum]
  rw [h1, h2, h3]
  apply toGerm_injective
  rw [toGerm_homogAnalytic_sum_eq_arrayAnalyticCoefficient h (fun y => ℓ (ord y)) U sign
    jet_c (fun _ => rfl) hH hposH hU_supp_H hU_pos_H g N hN]
  exact (hU₀ sign g).symm

end Hilbert16.PacketCalculus
