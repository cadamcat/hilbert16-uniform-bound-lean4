import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.RetestApply
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayTransport
import Hilbert16.Retest.ArrayTransportAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.JetProduct
import Hilbert16.Retest.JetSymmetry
import Hilbert16.Retest.OrdinaryGerm
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.ProductFiber
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorAlgebra
import Hilbert16.Retest.WordRegrouping
import Hilbert16.Retest.WordShuffle
/-!
# Multiplicativity of the retest transport
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped BigOperators Pointwise Topology

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

private def chartConstantHom {Context : Type*} (c : Retest.OrdinaryChart Context) : ℂ →+* ComplexChartGerm c where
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

private def constantRealHom {Context : Type*} (c : Retest.OrdinaryChart Context) : ℝ →+* ComplexChartGerm c :=
  (chartConstantHom c).comp Complex.ofRealHom

private theorem coordinateDerivative_mul {Context : Type*} {c : Retest.OrdinaryChart Context}
    (i : Fin c.dimension) (f g : ComplexChartGerm c) :
    ComplexChartGerm.coordinateDerivative i (f * g) =
      ComplexChartGerm.coordinateDerivative i f * g +
        f * ComplexChartGerm.coordinateDerivative i g := by
  apply ComplexChartGerm.ext
  exact ComplexOrdinaryGerm.directionalDerivative_mul _ f.germ g.germ

private theorem complex_directionalDerivative_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (v w : E) (f : ComplexOrdinaryGerm x) :
    ComplexOrdinaryGerm.directionalDerivative v (ComplexOrdinaryGerm.directionalDerivative w f) =
      ComplexOrdinaryGerm.directionalDerivative w (ComplexOrdinaryGerm.directionalDerivative v f) := by
  apply ComplexOrdinaryGerm.ext_parts
  · simp only [ComplexOrdinaryGerm.realPart_derivative, Retest.OrdinaryGerm.directionalDerivative_comm]
  · simp only [ComplexOrdinaryGerm.imagPart_derivative, Retest.OrdinaryGerm.directionalDerivative_comm]

private theorem coordinateDerivative_comm {Context : Type*} {c : Retest.OrdinaryChart Context}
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

private theorem iteratedJet_perm {Context : Type*} {c : Retest.OrdinaryChart Context}
    {word tail : List (Fin c.dimension)} (h : word.Perm tail) (f : ComplexChartGerm c) :
    ComplexChartGerm.iteratedJet word f = ComplexChartGerm.iteratedJet tail f := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
      change ComplexChartGerm.coordinateDerivative x (ComplexChartGerm.iteratedJet _ f) =
        ComplexChartGerm.coordinateDerivative x (ComplexChartGerm.iteratedJet _ f)
      rw [ih]
  | swap x y l =>
      change ComplexChartGerm.coordinateDerivative y (ComplexChartGerm.coordinateDerivative x (ComplexChartGerm.iteratedJet l f)) =
        ComplexChartGerm.coordinateDerivative x (ComplexChartGerm.coordinateDerivative y (ComplexChartGerm.iteratedJet l f))
      rw [coordinateDerivative_comm]
  | trans _ _ ih1 ih2 => exact (ih1).trans (ih2)

private theorem iteratedJet_coordinateDerivative {Context : Type*} {c : Retest.OrdinaryChart Context}
    (word : List (Fin c.dimension)) (i : Fin c.dimension) (f : ComplexChartGerm c) :
    ComplexChartGerm.iteratedJet word (ComplexChartGerm.coordinateDerivative i f) =
      ComplexChartGerm.coordinateDerivative i (ComplexChartGerm.iteratedJet word f) := by
  have hp : (word ++ [i]).Perm ([i] ++ word) := List.perm_append_comm
  have hj := iteratedJet_perm hp f
  rw [iteratedJet_append, iteratedJet_append] at hj
  exact hj

private def complexUnnormalizedTaylorJet {Context : Type*} {c d : Retest.OrdinaryChart Context} {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c)) :
    List (Retest.FlagExponent m) → (ComplexChartGerm d →+ ComplexChartGerm c)
  | [] => ComplexChartMap.pullback φ
  | a :: word =>
      { toFun f := ∑ i : Fin d.dimension, (increment i).coeff a *
          complexUnnormalizedTaylorJet φ increment word (ComplexChartGerm.coordinateDerivativeHom i f)
        map_zero' := by simp
        map_add' f g := by simp only [map_add, mul_add, Finset.sum_add_distrib] }

@[simp]
private theorem complexUnnormalizedTaylorJet_nil {Context : Type*} {c d : Retest.OrdinaryChart Context} {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (f : ComplexChartGerm d) :
    complexUnnormalizedTaylorJet φ increment [] f = ComplexChartMap.pullback φ f := rfl

@[simp]
private theorem complexUnnormalizedTaylorJet_cons {Context : Type*} {c d : Retest.OrdinaryChart Context} {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (a : Retest.FlagExponent m) (word : List (Retest.FlagExponent m)) (f : ComplexChartGerm d) :
    complexUnnormalizedTaylorJet φ increment (a :: word) f =
      ∑ i : Fin d.dimension, (increment i).coeff a *
        complexUnnormalizedTaylorJet φ increment word (ComplexChartGerm.coordinateDerivativeHom i f) := rfl

private theorem sum_list_map {α : Type*} {β : Type*} {R : Type*}
    [Fintype α] [AddCommMonoid R] (l : List β) (F : α → β → R) :
    (∑ i, (l.map (F i)).sum) = (l.map (fun p => ∑ i, F i p)).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp [Finset.sum_add_distrib, ih]

private theorem complexUnnormalizedTaylorJet_mul {Context : Type*} {c d : Retest.OrdinaryChart Context} {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (word : List (Retest.FlagExponent m)) (f g : ComplexChartGerm d) :
    complexUnnormalizedTaylorJet φ increment word (f * g) =
      ((Retest.derivativePartitions word).map (fun p =>
        complexUnnormalizedTaylorJet φ increment p.1 f * complexUnnormalizedTaylorJet φ increment p.2 g)).sum := by
  induction word generalizing f g with
  | nil =>
      simp only [complexUnnormalizedTaylorJet_nil, Retest.derivativePartitions, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, map_mul]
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

private theorem complexUnnormalizedTaylorJet_eq_sum {Context : Type*} {c d : Retest.OrdinaryChart Context} {m : ℕ}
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
          rw [iteratedJet_coordinateDerivative, mul_assoc]

private theorem coordinateTaylorJet_eq_normalization_mul {Context : Type*} {c d : Retest.OrdinaryChart Context} {m : ℕ}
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

private theorem chartConstant_factorial_mul_coordinateTaylorJet {Context : Type*} {c d : Retest.OrdinaryChart Context} {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (word : List (Retest.FlagExponent m)) (f : ComplexChartGerm d) :
    chartConstant c (word.length.factorial : ℂ) * coordinateTaylorJet φ increment word f =
      complexUnnormalizedTaylorJet φ increment word f := by
  rw [coordinateTaylorJet_eq_normalization_mul, ← mul_assoc]
  have hnz : (word.length.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 : chartConstant c (word.length.factorial : ℂ) * chartConstant c ((word.length.factorial : ℂ)⁻¹) = 1 := by
    change chartConstantHom c (word.length.factorial : ℂ) * chartConstantHom c ((word.length.factorial : ℂ)⁻¹) = 1
    rw [← map_mul (chartConstantHom c), mul_inv_cancel₀ hnz, map_one (chartConstantHom c)]
  rw [h1, one_mul]

private theorem coordinateTaylorJet_mul {Context : Type*} {c d : Retest.OrdinaryChart Context} {m : ℕ}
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
  have hreal : constantRealHom c (((p.1.length.factorial : ℝ) * (p.2.length.factorial : ℝ)) / (word.length.factorial : ℝ)) =
      chartConstant c (((p.1.length.factorial : ℂ) * (p.2.length.factorial : ℂ)) / (word.length.factorial : ℂ)) := by
    change chartConstantHom c (Complex.ofRealHom _) = chartConstantHom c _
    congr 1
    simp only [map_div₀, map_mul, map_natCast]
  rw [hreal]
  change (chartConstantHom c) ((word.length.factorial : ℂ)⁻¹) *
    ((chartConstantHom c) (p.1.length.factorial : ℂ) * (coordinateTaylorJet φ increment p.1) f *
      ((chartConstantHom c) (p.2.length.factorial : ℂ) * (coordinateTaylorJet φ increment p.2) g)) =
    (chartConstantHom c) (((p.1.length.factorial : ℂ) * (p.2.length.factorial : ℂ)) / (word.length.factorial : ℂ)) *
      ((coordinateTaylorJet φ increment p.1) f * (coordinateTaylorJet φ increment p.2) g)
  rw [div_eq_mul_inv, map_mul (chartConstantHom c), map_mul (chartConstantHom c)]
  ring

private theorem sum_coordinateTaylorJet_mul {Context : Type*} {c d : Retest.OrdinaryChart Context} {m : ℕ}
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
    (constantRealHom c) (fun p => coordinateTaylorJet φ increment p.1 f * coordinateTaylorJet φ increment p.2 h)

private theorem complexTransport_mul {Context : Type*} {c d : Retest.OrdinaryChart Context} {m : ℕ}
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
    rw [Retest.CoefficientArray.coeff_mul_of_support_subset a b hA hC Set.Subset.rfl Set.Subset.rfl k.1]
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

private theorem coeff_mul_ringEquiv {m : ℕ} {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (a c : Retest.CoefficientArray m R)
    (ha : Retest.CoefficientArray m S) (hc : Retest.CoefficientArray m S)
    (h_a : ha.coeff = fun ν => e (a.coeff ν))
    (h_c : hc.coeff = fun ν => e (c.coeff ν)) (ν : Retest.FlagExponent m) :
    (ha * hc).coeff ν = e ((a * c).coeff ν) := by
  classical
  have hsupp_a : Function.support ha.coeff ⊆ Function.support a.coeff := by
    intro x hx
    simp only [Function.mem_support, h_a, ne_eq] at hx
    intro h0
    apply hx
    rw [h0, map_zero]
  have hsupp_c : Function.support hc.coeff ⊆ Function.support c.coeff := by
    intro x hx
    simp only [Function.mem_support, h_c, ne_eq] at hx
    intro h0
    apply hx
    rw [h0, map_zero]
  rw [Retest.CoefficientArray.coeff_mul_of_support_subset ha hc a.prefixLeftFinite c.prefixLeftFinite
    hsupp_a hsupp_c ν]
  rw [Retest.CoefficientArray.coeff_mul_of_support_subset a c a.prefixLeftFinite c.prefixLeftFinite
    Set.Subset.rfl Set.Subset.rfl ν]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [congrFun h_a p.1, congrFun h_c p.2, map_mul]

private theorem retestTransport_coeff (R : RetestCoordinates D D') (sign : Bool) (a : FlagArray m n b) (ν : Retest.FlagExponent m') :
    (retestTransport R sign a).coeff ν = ((retestTaylor R (fun _ => a)).apply sign ν).germ := by
  let c : Retest.OrdinaryChart Unit := { context := (), dimension := n', point := b' }
  have hz (z : ComplexChartGerm c) : z.germ = 0 ↔ z = 0 := by
    constructor
    · intro h
      apply ComplexChartGerm.ext
      exact h
    · intro h
      subst h
      exact map_zero (ComplexChartGerm.ringEquiv c)
  have hsupp : Function.support (fun μ => ((retestTaylor R (fun _ => a)).apply sign μ).germ) =
      Function.support ((retestTaylor R (fun _ => a)).apply sign) := by
    ext μ
    simp only [Function.mem_support, ne_eq]
    rw [not_iff_not, hz]
  have hfin : Retest.PrefixLeftFinite (Function.support (fun μ => ((retestTaylor R (fun _ => a)).apply sign μ).germ)) := by
    rw [hsupp]
    exact Retest.prefixLeftFinite_coefficientTransport _ _ _ _ _
  change (arrayOfCoeff (fun μ => ((retestTaylor R (fun _ => a)).apply sign μ).germ)).coeff ν = _
  unfold arrayOfCoeff
  rw [dif_pos hfin]

private theorem arrayInChart_mul (a c : FlagArray m n b) (sign : Bool) :
    pairedArrayInChart () (fun _ => a * c) sign =
      pairedArrayInChart () (fun _ => a) sign * pairedArrayInChart () (fun _ => c) sign := by
  let d : Retest.OrdinaryChart Unit := { context := (), dimension := n, point := b }
  let e := (ComplexChartGerm.ringEquiv d).symm
  apply Retest.CoefficientArray.ext
  funext ν
  have h_a : (pairedArrayInChart () (fun _ => a) sign).coeff = fun μ => e (a.coeff μ) := rfl
  have h_c : (pairedArrayInChart () (fun _ => c) sign).coeff = fun μ => e (c.coeff μ) := rfl
  have h_ac : (pairedArrayInChart () (fun _ => a * c) sign).coeff ν = e ((a * c).coeff ν) := rfl
  rw [h_ac]
  exact (coeff_mul_ringEquiv e a c _ _ h_a h_c ν).symm

private theorem refine_mul {m m' : ℕ} {d : Retest.OrdinaryChart Unit} (e : Retest.FlagInsertion m m')
    (u v : Retest.CoefficientArray m (ComplexChartGerm d)) :
    (u * v).refine e = u.refine e * v.refine e := by
  apply Retest.CoefficientArray.toHahnSeries_injective
  simp only [Retest.CoefficientArray.toHahnSeries_refine, Retest.CoefficientArray.toHahnSeries_mul, map_mul]

private theorem apply_eq_transport (R : RetestCoordinates D D') (sign : Bool) (x : FlagArray m n b) :
    (retestTaylor R (fun _ => x)).apply sign =
      (((pairedArrayInChart () (fun _ => x) sign).refine R.insertion).transport
        ((retestTaylor R (fun _ => x)).increment_left_finite sign)
        ((retestTaylor R (fun _ => x)).increment_positive sign)
        (fun p => coordinateTaylorJet (retestTaylor R (fun _ => x)).ordinary
          ((retestTaylor R (fun _ => x)).increment sign) p.2)).coeff := by
  let T := retestTaylor R (fun _ => x)
  have hHahn : (R.insertion.seriesRingHom (pairedArrayInChart () (fun _ => x) sign).toHahnSeries).coeff =
      ((pairedArrayInChart () (fun _ => x) sign).refine R.insertion).coeff :=
    congrArg HahnSeries.coeff (Retest.CoefficientArray.toHahnSeries_refine (pairedArrayInChart () (fun _ => x) sign) R.insertion).symm
  have hraw : Function.support (((pairedArrayInChart () (fun _ => x) sign).refine R.insertion).coeff) ⊆
      T.rawSupport sign := by
    rw [← hHahn]
    exact T.retained_support sign
  have h_ins : T.insertion = R.insertion := rfl
  have htrans := Retest.CoefficientArray.transport_coeff_of_support_subset
    ((pairedArrayInChart () (fun _ => x) sign).refine R.insertion)
    (T.raw_left_finite sign) (T.increment_left_finite sign) (T.increment_positive sign)
    (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2) hraw
  rw [← hHahn, ← h_ins] at htrans
  exact htrans.symm

/- Proof sketch. Coefficientwise (`CoefficientArray.ext`, `retestTaylor_apply_germ`, `CoefficientArray.coeff_mul`). Insertion is a ring map (`FlagInsertion.seriesRingHom`). For the Taylor part: the weighted jet of a product germ along a word is the sum over splittings of the word into two complementary subwords (Leibniz for `ComplexOrdinaryGerm.directionalDerivative`, `Blueprint/ComplexFiniteJet.lean`: `directionalDerivative_mul`), and the factor `1/|w|!` with the sum over ordered slot assignments regroups into the Cauchy product of the two transports (shuffle counting as in the real case `Retest.taylorGermRingHom`, `Retest/TaylorAlgebra.lean`, `Retest/WordShuffle.lean`). All sums are finite fibers (`Retest.finite_coefficientWords`). -/
/-- The retest transport is multiplicative. -/
theorem retestTransport_mul (R : RetestCoordinates D D') (sign : Bool) (a c : FlagArray m n b) :
    retestTransport R sign (a * c) = retestTransport R sign a * retestTransport R sign c := by
  let c_chart : Retest.OrdinaryChart Unit := { context := (), dimension := n', point := b' }
  let d_chart : Retest.OrdinaryChart Unit := { context := (), dimension := n, point := b }
  let φ := (retestTaylor R (fun _ => a)).ordinary
  let inc := (retestTaylor R (fun _ => a)).increment sign
  let hB := (retestTaylor R (fun _ => a)).increment_left_finite sign
  let hpos := (retestTaylor R (fun _ => a)).increment_positive sign
  have h_ord_c : (retestTaylor R (fun _ => c)).ordinary = φ := rfl
  have h_inc_c : (retestTaylor R (fun _ => c)).increment sign = inc := rfl
  have h_hB_c : (retestTaylor R (fun _ => c)).increment_left_finite sign = hB := rfl
  have h_pos_c : (retestTaylor R (fun _ => c)).increment_positive sign = hpos := rfl
  have h_ord_ac : (retestTaylor R (fun _ => a * c)).ordinary = φ := rfl
  have h_inc_ac : (retestTaylor R (fun _ => a * c)).increment sign = inc := rfl
  have h_hB_ac : (retestTaylor R (fun _ => a * c)).increment_left_finite sign = hB := rfl
  have h_pos_ac : (retestTaylor R (fun _ => a * c)).increment_positive sign = hpos := rfl
  let T_arr (u : Retest.CoefficientArray m' (ComplexChartGerm d_chart)) : Retest.CoefficientArray m' (ComplexChartGerm c_chart) :=
    u.transport hB hpos (fun p => coordinateTaylorJet φ inc p.2)
  let e_c := ComplexChartGerm.ringEquiv c_chart
  let u := (pairedArrayInChart () (fun _ => a) sign).refine R.insertion
  let v := (pairedArrayInChart () (fun _ => c) sign).refine R.insertion
  let uv := (pairedArrayInChart () (fun _ => a * c) sign).refine R.insertion
  have huv : uv = u * v := by
    change ((pairedArrayInChart () (fun _ => a * c) sign).refine R.insertion) = _
    rw [arrayInChart_mul, refine_mul]
  have hTuv : T_arr uv = T_arr u * T_arr v := by
    rw [huv]
    exact complexTransport_mul φ inc hB hpos u v
  apply Retest.CoefficientArray.ext
  funext ν
  rw [retestTransport_coeff]
  have h_app_ac : (retestTaylor R (fun _ => a * c)).apply sign ν = (T_arr uv).coeff ν := by
    rw [apply_eq_transport R sign (a * c)]
    rw [h_ord_ac, h_inc_ac, h_hB_ac, h_pos_ac]
    rfl
  rw [h_app_ac, hTuv]
  have h_a : (retestTransport R sign a).coeff = fun μ => e_c ((T_arr u).coeff μ) := by
    funext μ
    rw [retestTransport_coeff, apply_eq_transport R sign a]
    rfl
  have h_c : (retestTransport R sign c).coeff = fun μ => e_c ((T_arr v).coeff μ) := by
    funext μ
    rw [retestTransport_coeff, apply_eq_transport R sign c]
    rw [h_ord_c, h_inc_c, h_hB_c, h_pos_c]
    rfl
  exact (coeff_mul_ringEquiv e_c (T_arr u) (T_arr v) (retestTransport R sign a) (retestTransport R sign c) h_a h_c ν).symm

end Hilbert16.OneRateLayers

