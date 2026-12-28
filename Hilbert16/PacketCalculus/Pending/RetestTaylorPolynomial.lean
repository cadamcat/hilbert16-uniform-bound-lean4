import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Pending.RetestExtractionIdentity
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayTransport
import Hilbert16.Retest.ArrayTransportAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.InsertionTransport
import Hilbert16.Retest.JetProduct
import Hilbert16.Retest.JetSymmetry
import Hilbert16.Retest.OrdinaryGerm
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.ProductFiber
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorAlgebra
import Hilbert16.Retest.TaylorGerm
import Hilbert16.Retest.WordRegrouping
import Hilbert16.Retest.WordShuffle
/-! # Finite Taylor extraction commutes with packet polynomials -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-! ### Complex Taylor transport is multiplicative -/

private def chartConstantHom {Context : Type*} (c : Retest.OrdinaryChart Context) :
    ℂ →+* ComplexChartGerm c where
  toFun z := chartConstant c z
  map_zero' := by
    apply ComplexChartGerm.ext
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [] with _
    rfl
  map_one' := by
    apply ComplexChartGerm.ext
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [] with _
    rfl
  map_add' z w := by
    apply ComplexChartGerm.ext
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [] with _
    rfl
  map_mul' z w := by
    apply ComplexChartGerm.ext
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [] with _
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
  | trans _ _ ih1 ih2 => exact (ih1).trans (ih2)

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

/-! ### Chart constants are fixed by the complex Taylor transport -/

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

private theorem iteratedJet_chartConstant_of_ne_nil {Context : Type*}
    (c : Retest.OrdinaryChart Context) (z : ℂ) :
    ∀ (word : List (Fin c.dimension)), word ≠ [] →
      ComplexChartGerm.iteratedJet word (chartConstant c z) = 0
  | [], h => False.elim (h rfl)
  | i :: rest, _ => by
    by_cases hrest : rest = []
    · subst rest
      change ComplexChartGerm.coordinateDerivative i (chartConstant c z) = 0
      exact coordinateDerivative_chartConstant c i z
    · change ComplexChartGerm.coordinateDerivative i
        (ComplexChartGerm.iteratedJet rest (chartConstant c z)) = 0
      rw [iteratedJet_chartConstant_of_ne_nil c z rest hrest]
      exact ComplexChartGerm.coordinateDerivative_zero i

private theorem pullback_chartConstant {Context : Type*}
    {c d : Retest.OrdinaryChart Context} (φ : Retest.OrdinaryChartMap c d) (z : ℂ) :
    ComplexChartMap.pullback φ (chartConstant d z) = chartConstant c z := by
  apply ComplexChartGerm.ext
  change ComplexOrdinaryGerm.pullback φ.toFun φ.analytic φ.map_point
    (ComplexOrdinaryGerm.ofFun (fun _ => z) analyticAt_const) =
      ComplexOrdinaryGerm.ofFun (fun _ => z) analyticAt_const
  rw [ComplexOrdinaryGerm.pullback_ofFun]
  rfl

private theorem weightedJet_apply {Context : Type*}
    {c d : Retest.OrdinaryChart Context}
    (φ : Retest.OrdinaryChartMap c d) (word : List (Fin d.dimension))
    (weight : ComplexChartGerm c) (f : ComplexChartGerm d) :
    ComplexChartMap.weightedJet φ word weight f =
      weight * ComplexChartMap.pullback φ (ComplexChartGerm.iteratedJet word f) := rfl

private theorem coordinateTaylorJet_chartConstant_of_ne_nil {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (inc : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (word : List (Retest.FlagExponent m)) (hw : word ≠ []) (z : ℂ) :
    coordinateTaylorJet φ inc word (chartConstant d z) = 0 := by
  unfold coordinateTaylorJet
  simp only [AddMonoidHom.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro slots _
  rw [weightedJet_apply]
  have hne : List.ofFn slots ≠ [] := by
    intro heq
    have hlen := congrArg List.length heq
    rw [List.length_ofFn] at hlen
    cases word with
    | nil => exact hw rfl
    | cons x xs => exact Nat.succ_ne_zero _ hlen
  rw [iteratedJet_chartConstant_of_ne_nil d z (List.ofFn slots) hne]
  simp

private theorem coordinateTaylorJet_chartConstant_nil {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (inc : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c)) (z : ℂ) :
    coordinateTaylorJet φ inc [] (chartConstant d z) = chartConstant c z := by
  unfold coordinateTaylorJet
  simp only [AddMonoidHom.finsetSum_apply]
  have huniq : Unique (Fin ([] : List (Retest.FlagExponent m)).length → Fin d.dimension) := by
    dsimp; infer_instance
  rw [Fintype.sum_unique, weightedJet_apply]
  dsimp only [List.length, Nat.factorial]
  rw [Fin.prod_univ_zero]
  have h_ofFn : List.ofFn (default : Fin 0 → Fin d.dimension) = [] := rfl
  rw [h_ofFn]
  have h_pullback := pullback_chartConstant φ z
  have h_iter : ComplexChartGerm.iteratedJet [] (chartConstant d z) = chartConstant d z := rfl
  rw [h_iter, h_pullback]
  simp only [Nat.cast_one, inv_one, mul_one]
  have h_one : chartConstant c 1 = 1 := by
    apply ComplexChartGerm.ext
    rfl
  rw [h_one, one_mul]

private theorem extendCoefficients_constant {m m' : ℕ} {Context : Type*}
    (d : Retest.OrdinaryChart Context)
    (e : Retest.FlagInsertion m m') (z : ℂ) (μ : Retest.FlagExponent m') :
    e.extendCoefficients (fun ν => if ν = 0 then chartConstant d z else 0) μ =
      if μ = 0 then chartConstant d z else 0 := by
  change Function.extend e.map (fun ν => if ν = 0 then chartConstant d z else 0) 0 μ = _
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

private theorem chartConstant_zero_of_zero {Context : Type*}
    {c d : Retest.OrdinaryChart Context} (φ : Retest.OrdinaryChartMap c d) (z : ℂ)
    (h : chartConstant d z = 0) : chartConstant c z = 0 := by
  have h_pb := pullback_chartConstant φ z
  rw [← h_pb, h, map_zero]

private theorem extractTaylorCoefficient_chartConstant {Context : Type*}
    {c d : Retest.OrdinaryChart Context} {m : ℕ}
    {A B : Set (Retest.FlagExponent m)}
    (hA : Retest.PrefixLeftFinite A) (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (φ : Retest.OrdinaryChartMap c d)
    (inc : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (z : ℂ)
    (hA_supp : chartConstant d z ≠ 0 → (0 : Retest.FlagExponent m) ∈ A)
    (g : Retest.FlagExponent m) :
    Retest.extractTaylorCoefficient hA hB hpos
      (fun p => coordinateTaylorJet φ inc p.2 (if p.1 = 0 then chartConstant d z else 0)) g =
      if g = 0 then chartConstant c z else 0 := by
  by_cases hz : chartConstant d z = 0
  · have hcz : chartConstant c z = 0 := chartConstant_zero_of_zero φ z hz
    have hzero : (fun p : Retest.FlagExponent m × List (Retest.FlagExponent m) =>
        coordinateTaylorJet φ inc p.2 (if p.1 = 0 then chartConstant d z else 0)) = 0 := by
      ext p
      rw [Pi.zero_apply]
      by_cases hp1 : p.1 = 0
      · rw [if_pos hp1, hz, map_zero]
      · rw [if_neg hp1, map_zero]
    rw [hzero]
    unfold Retest.extractTaylorCoefficient
    simp only [Pi.zero_apply, Finset.sum_const_zero]
    by_cases hg : g = 0
    · rw [if_pos hg, hcz]
    · rw [if_neg hg]
  · have h0 : (0 : Retest.FlagExponent m) ∈ A := hA_supp hz
    unfold Retest.extractTaylorCoefficient
    by_cases hg : g = 0
    · subst g
      rw [if_pos rfl]
      have hmem : ((0 : Retest.FlagExponent m), ([] : List (Retest.FlagExponent m))) ∈
          (Retest.finite_taylorCoefficientFiber hA hB hpos 0).toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨h0, fun b hb => (List.not_mem_nil hb).elim, add_zero 0⟩
      have hsum : ∑ p ∈ (Retest.finite_taylorCoefficientFiber hA hB hpos 0).toFinset,
          coordinateTaylorJet φ inc p.2 (if p.1 = 0 then chartConstant d z else 0) =
          coordinateTaylorJet φ inc [] (if (0 : Retest.FlagExponent m) = 0 then chartConstant d z else 0) := by
        apply Finset.sum_eq_single ((0 : Retest.FlagExponent m), ([] : List (Retest.FlagExponent m)))
        · intro p hp hpne
          rcases p with ⟨p1, p2⟩
          simp only [Set.Finite.mem_toFinset, Retest.taylorCoefficientFiber, Set.mem_setOf_eq] at hp
          by_cases hp1 : p1 = 0
          · subst hp1
            have hsum0 : p2.sum = 0 := by
              simpa only [zero_add] using hp.2.2
            have hwords : p2 ∈ Retest.coefficientWords B 0 := ⟨hp.2.1, hsum0⟩
            rw [Retest.coefficientWords_zero hpos] at hwords
            have hp2 : p2 = [] := Set.mem_singleton_iff.mp hwords
            subst p2
            exact (hpne rfl).elim
          · rw [if_neg hp1, map_zero]
        · intro hnot
          exact (hnot hmem).elim
      rw [hsum, if_pos rfl]
      exact coordinateTaylorJet_chartConstant_nil φ inc z
    · rw [if_neg hg]
      apply Finset.sum_eq_zero
      rintro ⟨p1, p2⟩ hp
      simp only [Set.Finite.mem_toFinset, Retest.taylorCoefficientFiber, Set.mem_setOf_eq] at hp
      by_cases hp1 : p1 = 0
      · subst hp1
        simp only [if_true]
        have hne : p2 ≠ [] := by
          rintro rfl
          have : g = 0 := by simpa using hp.2.2.symm
          exact hg this
        exact coordinateTaylorJet_chartConstant_of_ne_nil φ inc p2 hne z
      · simp only [if_neg hp1, map_zero]

/-! ### Coefficient arrays: constants, polynomial evaluation, germs -/

/-- The zero-exponent indicator function has support in `{0}`. -/
private theorem support_ite_zero_subset {m : ℕ} {R : Type*} [Zero R] (r : R) :
    Function.support (fun ν : Retest.FlagExponent m => if ν = 0 then r else 0) ⊆ {0} := by
  intro ν hν
  rw [Set.mem_singleton_iff]
  by_contra h
  exact (Function.mem_support.mp hν) (if_neg h)

/-- The array with value `r` at the zero exponent and zero elsewhere. -/
private def constArr {m : ℕ} {R : Type*} [Zero R] (r : R) : Retest.CoefficientArray m R where
  coeff ν := if ν = 0 then r else 0
  prefixLeftFinite := Retest.PrefixLeftFinite.of_finite
    ((Set.finite_singleton (0 : Retest.FlagExponent m)).subset (support_ite_zero_subset r))

private theorem constArr_toHahnSeries {m : ℕ} {R : Type*} [Zero R] (r : R) :
    (constArr r : Retest.CoefficientArray m R).toHahnSeries = HahnSeries.single 0 r := by
  apply HahnSeries.ext
  funext g
  by_cases hg : g = 0
  · subst hg
    simp [constArr, Retest.CoefficientArray.toHahnSeries]
  · simp [constArr, Retest.CoefficientArray.toHahnSeries, hg]

/-- Constant germs in ordinary coordinates, one for each complex value. -/
private def ordConst {n : ℕ} (x : Space n) (z : ℂ) : ComplexOrdinaryGerm x :=
  ComplexOrdinaryGerm.ofFun (fun _ => z) analyticAt_const

/-- Evaluate a packet polynomial on coefficient arrays, using `κ` for constants. -/
private def polyArr {m s : ℕ} {R : Type*} [CommRing R] (κ : ℂ → R)
    (A : Fin s → Retest.CoefficientArray m R) :
    PacketPolynomial s → Retest.CoefficientArray m R
  | .constant z => constArr (κ z)
  | .input i => A i
  | .add f g => polyArr κ A f + polyArr κ A g
  | .mul f g => polyArr κ A f * polyArr κ A g

private theorem polyArr_toHahnSeries {m n s : ℕ} {b : Space n}
    (A : Fin s → Retest.CoefficientArray m (ComplexOrdinaryGerm b)) (p : PacketPolynomial s) :
    (polyArr (ordConst b) A p).toHahnSeries = p.series A := by
  induction p with
  | constant z => exact constArr_toHahnSeries _
  | input i => rfl
  | add f g ihf ihg =>
      simp only [polyArr, Retest.CoefficientArray.toHahnSeries_add, PacketPolynomial.series,
        ihf, ihg]
  | mul f g ihf ihg =>
      simp only [polyArr, Retest.CoefficientArray.toHahnSeries_mul, PacketPolynomial.series,
        ihf, ihg]

private theorem germ_zero_eq {Context : Type*} (d : Retest.OrdinaryChart Context) :
    (0 : ComplexChartGerm d).germ = 0 :=
  map_zero (ComplexChartGerm.ringEquiv d)

private theorem germ_add_eq {Context : Type*} {d : Retest.OrdinaryChart Context}
    (x y : ComplexChartGerm d) : (x + y).germ = x.germ + y.germ :=
  map_add (ComplexChartGerm.ringEquiv d) x y

private theorem germ_mul_eq {Context : Type*} {d : Retest.OrdinaryChart Context}
    (x y : ComplexChartGerm d) : (x * y).germ = x.germ * y.germ :=
  map_mul (ComplexChartGerm.ringEquiv d) x y

private theorem germ_sum_eq {Context : Type*} {d : Retest.OrdinaryChart Context} {ι : Type*}
    (s : Finset ι) (f : ι → ComplexChartGerm d) :
    (∑ i ∈ s, f i).germ = ∑ i ∈ s, (f i).germ :=
  map_sum (ComplexChartGerm.ringEquiv d) f s

/-- The coefficientwise germ of a chart-valued coefficient array. -/
private def germArr {Context : Type*} {d : Retest.OrdinaryChart Context} {m : ℕ}
    (X : Retest.CoefficientArray m (ComplexChartGerm d)) :
    Retest.CoefficientArray m (ComplexOrdinaryGerm d.point) where
  coeff ν := (X.coeff ν).germ
  prefixLeftFinite := X.prefixLeftFinite.mono (by
    intro ν hν h0
    apply Function.mem_support.mp hν
    show (X.coeff ν).germ = 0
    rw [h0]
    exact germ_zero_eq d)

private theorem germArr_add {Context : Type*} {d : Retest.OrdinaryChart Context} {m : ℕ}
    (X Y : Retest.CoefficientArray m (ComplexChartGerm d)) :
    germArr (X + Y) = germArr X + germArr Y := by
  apply Retest.CoefficientArray.ext
  funext ν
  exact germ_add_eq _ _

private theorem germArr_mul {Context : Type*} {d : Retest.OrdinaryChart Context} {m : ℕ}
    (X Y : Retest.CoefficientArray m (ComplexChartGerm d)) :
    germArr (X * Y) = germArr X * germArr Y := by
  apply Retest.CoefficientArray.ext
  funext g
  show ((X * Y).coeff g).germ = (germArr X * germArr Y).coeff g
  have hgX : Function.support (germArr X).coeff ⊆ Function.support X.coeff := by
    intro ν hν h0
    apply Function.mem_support.mp hν
    show (X.coeff ν).germ = 0
    rw [h0]
    exact germ_zero_eq d
  have hgY : Function.support (germArr Y).coeff ⊆ Function.support Y.coeff := by
    intro ν hν h0
    apply Function.mem_support.mp hν
    show (Y.coeff ν).germ = 0
    rw [h0]
    exact germ_zero_eq d
  rw [Retest.CoefficientArray.coeff_mul_of_support_subset X Y X.prefixLeftFinite
    Y.prefixLeftFinite Set.Subset.rfl Set.Subset.rfl g]
  rw [Retest.CoefficientArray.coeff_mul_of_support_subset (germArr X) (germArr Y)
    X.prefixLeftFinite Y.prefixLeftFinite hgX hgY g]
  rw [germ_sum_eq]
  apply Finset.sum_congr rfl
  intro p _
  exact germ_mul_eq _ _

private theorem germArr_constArr {Context : Type*} {d : Retest.OrdinaryChart Context} {m : ℕ}
    (z : ℂ) :
    germArr (constArr (m := m) (chartConstant d z)) = constArr (ordConst d.point z) := by
  apply Retest.CoefficientArray.ext
  funext ν
  show (if ν = 0 then chartConstant d z else 0).germ =
    if ν = 0 then ordConst d.point z else 0
  split_ifs
  · rfl
  · exact germ_zero_eq d

private theorem germArr_polyArr {Context : Type*} {d : Retest.OrdinaryChart Context} {m s : ℕ}
    (A : Fin s → Retest.CoefficientArray m (ComplexChartGerm d)) (p : PacketPolynomial s) :
    germArr (polyArr (fun z => chartConstant d z) A p) =
      polyArr (ordConst d.point) (fun i => germArr (A i)) p := by
  induction p with
  | constant z => exact germArr_constArr z
  | input i => rfl
  | add f g ihf ihg =>
      simp only [polyArr, germArr_add, ihf, ihg]
  | mul f g ihf ihg =>
      simp only [polyArr, germArr_mul, ihf, ihg]

private theorem germArr_injective {Context : Type*} {d : Retest.OrdinaryChart Context} {m : ℕ}
    {X Y : Retest.CoefficientArray m (ComplexChartGerm d)} (h : germArr X = germArr Y) :
    X = Y := by
  apply Retest.CoefficientArray.ext
  funext ν
  apply ComplexChartGerm.ext
  exact congrArg (fun A : Retest.CoefficientArray m (ComplexOrdinaryGerm d.point) =>
    A.coeff ν) h

/-! ### Insertion and complex transport, as a map on coefficient arrays -/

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

/-- Insert an array into the retained flag, then extract its complex Taylor
coefficients along the fixed ordinary map and increments. -/
private def insTransport {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m m' : ℕ} (e : Retest.FlagInsertion m m') (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (X : Retest.CoefficientArray m (ComplexChartGerm d)) :
    Retest.CoefficientArray m' (ComplexChartGerm c) :=
  (X.refine e).transport hB hpos (fun p => coordinateTaylorJet φ inc p.2)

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

/-- Zero exponent constants are carried to the constant of the target chart. -/
private theorem insTransport_constArr {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m m' : ℕ} (e : Retest.FlagInsertion m m') (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c)) (z : ℂ) :
    insTransport e φ hB hpos inc (constArr (chartConstant d z)) = constArr (chartConstant c z) := by
  apply Retest.CoefficientArray.ext
  funext g
  have hcoeff : ((constArr (chartConstant d z) : Retest.CoefficientArray m (ComplexChartGerm d)).refine
      e).coeff = fun μ => if μ = 0 then chartConstant d z else 0 := by
    funext μ
    exact extendCoefficients_constant d e z μ
  have hA_supp : chartConstant d z ≠ 0 →
      (0 : Retest.FlagExponent m') ∈ Function.support
        (((constArr (chartConstant d z) : Retest.CoefficientArray m (ComplexChartGerm d)).refine
          e).coeff) := by
    intro hz
    rw [Function.mem_support, hcoeff]
    simpa using hz
  show Retest.coefficientTransport
      (((constArr (chartConstant d z) : Retest.CoefficientArray m (ComplexChartGerm d)).refine
        e).prefixLeftFinite) hB hpos (fun p => coordinateTaylorJet φ inc p.2)
      (((constArr (chartConstant d z) : Retest.CoefficientArray m (ComplexChartGerm d)).refine
        e).coeff) g = _
  rw [Retest.coefficientTransport_congr
    (((constArr (chartConstant d z) : Retest.CoefficientArray m (ComplexChartGerm d)).refine e).prefixLeftFinite)
    hB hpos (fun p => coordinateTaylorJet φ inc p.2) (fun μ _ => congrFun hcoeff μ)]
  exact extractTaylorCoefficient_chartConstant
    (((constArr (chartConstant d z) : Retest.CoefficientArray m (ComplexChartGerm d)).refine e).prefixLeftFinite)
    hB hpos φ inc z hA_supp g

/-- Polynomial evaluation commutes with the complex insertion transport. -/
private theorem insTransport_polyArr {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m m' s : ℕ} (e : Retest.FlagInsertion m m') (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (A : Fin s → Retest.CoefficientArray m (ComplexChartGerm d)) (p : PacketPolynomial s) :
    insTransport e φ hB hpos inc (polyArr (fun z => chartConstant d z) A p) =
      polyArr (fun z => chartConstant c z) (fun i => insTransport e φ hB hpos inc (A i)) p := by
  induction p with
  | constant z => exact insTransport_constArr e φ hB hpos inc z
  | input i => rfl
  | add f g ihf ihg =>
      simp only [polyArr, insTransport_add, ihf, ihg]
  | mul f g ihf ihg =>
      simp only [polyArr, insTransport_mul, ihf, ihg]

/-! ### Identifying the extraction of a retest with the insertion transport -/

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

/-- The retest transport of a single array, written with the insertion transport. -/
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

/-- A retest with the given insertion, ordinary map and increments has the
same finite extraction as the insertion transport. -/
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

/-! ### Increment arrays and their supports -/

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
    (germ_zero_eq ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)).symm

private theorem germArr_pairedArrayInChart {m n : ℕ} {b : Space n} (A : PairedArray m n b)
    (sign : Bool) :
    germArr (pairedArrayInChart () A sign) = A sign := by
  apply Retest.CoefficientArray.ext
  funext ν
  rfl

/-- Polynomial evaluation commutes with the insertion transport and with germs. -/
private theorem germArr_insTransport_eq {Context : Type*} {c d : Retest.OrdinaryChart Context}
    {m m' s : ℕ} (e : Retest.FlagInsertion m m') (φ : Retest.OrdinaryChartMap c d)
    {B : Set (Retest.FlagExponent m')} (hB : Retest.PrefixLeftFinite B)
    (hpos : ∀ β ∈ B, 0 < β)
    (inc : Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c))
    (A : Fin s → Retest.CoefficientArray m (ComplexChartGerm d))
    (Y : Retest.CoefficientArray m (ComplexChartGerm d)) {p : PacketPolynomial s}
    (hY : Y = polyArr (fun z => chartConstant d z) A p)
    (U : Fin s → Retest.CoefficientArray m' (ComplexOrdinaryGerm c.point))
    (hU : ∀ i, germArr (insTransport e φ hB hpos inc (A i)) = U i)
    (U₀ : Retest.CoefficientArray m' (ComplexOrdinaryGerm c.point))
    (hU₀ : U₀.toHahnSeries = p.series U) :
    germArr (insTransport e φ hB hpos inc Y) = U₀ := by
  subst hY
  rw [insTransport_polyArr, germArr_polyArr]
  simp only [hU]
  apply Retest.CoefficientArray.toHahnSeries_injective
  rw [polyArr_toHahnSeries, hU₀]

/-! ### The packet polynomial statement -/

/- Sketch. source: `04-calculus.tex:245–313,1107–1118` (the retest of a polynomial
is the same polynomial of the retests: the Taylor extraction is a ring map that
fixes constants); `11-counting.tex:881–923`.
idea: build `E` as `retestTaylor` (OneRateLayers/RetestTransport.lean:26–63) from
`e`, `⟨ord, hordA, hordb⟩` and the increments `pairedArrayInChart () (inc j) sign`
(positive by `hinc`); the first three clauses are `rfl`.
For the coefficients, the extraction `f ↦ T.operator f` (Blueprint/TaylorRetest.lean:77–84,
`apply_eq_operator`) at fixed insertion, ordinary map and increments is a ring
homomorphism on Hahn series that sends the constant `single 0 (const z)` to the
constant: use `Retest.taylorTransportRingHom` (Retest/TaylorAlgebra.lean:133–199,
`taylorTransportHom_mul`) through the bridge between `coordinateTaylorJet` and
`Retest.taylorJet` (compare `Retest/TaylorExtraction.lean:102–127`), and
`coefficientTransport_raw_independent` (Retest/ArrayTransportAlgebra.lean:57) to
compare `E` with each `T i` (same data, different raw supports). Then induct on
`p` (`PacketPolynomial.series`, Arithmetic.lean:147–152): constant, input
(`hU`, `hTins`, `hTord`, `hTinc`), add, mul; finally `hS₀`, `hU₀`.
constants: none. -/
/-- If the arrays `S i` have extractions `T i` with common insertion, ordinary map
and increments and with coefficients the arrays `U i`, then an array whose series
is a packet polynomial `p` of the `S i` has an extraction with the same data whose
coefficients are those of an array with series `p` of the `U i`.
Source: `04-calculus.tex:245–313,1107–1118`; `11-counting.tex:881–923`. -/
theorem exists_taylorRetest_polynomial {m m' n o : ℕ} {b : Space n} {pt : Space o}
    {s : ℕ} (p : PacketPolynomial s) (S : Fin s → PairedArray m n b)
    (S₀ : PairedArray m n b)
    (hS₀ : ∀ sign, (S₀ sign).toHahnSeries = p.series (fun i => S i sign))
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
    (hU₀ : ∀ sign, (U₀ sign).toHahnSeries = p.series (fun i => U i sign)) :
    ∃ E : TaylorRetest
        (c := ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit))
        (m' := m') (pairedArrayInChart () S₀),
      E.insertion = e ∧ E.ordinary.toFun = ord ∧
      (∀ sign j ν, ((E.increment sign j).coeff ν).germ = ((inc j) sign).coeff ν) ∧
      ∀ sign ν, (E.apply sign ν).germ = (U₀ sign).coeff ν := by
  let φ : Retest.OrdinaryChartMap
      ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit)
      ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit) :=
    { toFun := ord, analytic := hordA, map_point := hordb }
  let E : TaylorRetest
      (c := ({context := (), dimension := o, point := pt} : Retest.OrdinaryChart Unit))
      (m' := m') (pairedArrayInChart () S₀) :=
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
  have hV : ∀ i sign, germArr (insTransport e φ (incSupp_left inc sign)
      (incSupp_pos inc hinc sign) (fun j => incArr inc sign j)
      (pairedArrayInChart () (S i) sign)) = U i sign := by
    intro i sign
    apply Retest.CoefficientArray.ext
    funext ν
    have h := hU i sign ν
    rw [hTapp i sign ν] at h
    exact h
  have hSc : ∀ sign, polyArr (fun z => chartConstant
      ({context := (), dimension := n, point := b} : Retest.OrdinaryChart Unit) z)
      (fun i => pairedArrayInChart () (S i) sign) p = pairedArrayInChart () S₀ sign := by
    intro sign
    apply germArr_injective
    rw [germArr_polyArr]
    simp only [germArr_pairedArrayInChart]
    apply Retest.CoefficientArray.toHahnSeries_injective
    rw [polyArr_toHahnSeries, hS₀ sign]
  have hfinal : ∀ sign, germArr (insTransport e φ (incSupp_left inc sign)
      (incSupp_pos inc hinc sign) (fun j => incArr inc sign j)
      (pairedArrayInChart () S₀ sign)) = U₀ sign :=
    fun sign => germArr_insTransport_eq e φ (incSupp_left inc sign)
      (incSupp_pos inc hinc sign) (fun j => incArr inc sign j)
      (fun i => pairedArrayInChart () (S i) sign) (pairedArrayInChart () S₀ sign)
      (hSc sign).symm (fun i => U i sign) (fun i => hV i sign) (U₀ sign) (hU₀ sign)
  refine ⟨E, rfl, rfl, fun _ _ _ => rfl, ?_⟩
  intro sign ν
  rw [congrFun (apply_eq_insTransport E sign (incSupp_left inc sign)
    (incSupp_pos inc hinc sign) e φ (fun j => incArr inc sign j) rfl rfl rfl rfl) ν]
  exact congrArg (fun X => X.coeff ν) (hfinal sign)

end Hilbert16.PacketCalculus
