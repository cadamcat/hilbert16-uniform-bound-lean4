import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayTransport
import Hilbert16.Retest.ArrayTransportAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.JetProduct
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.ProductFiber
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorExtraction
import Hilbert16.Retest.WordRegrouping
import Hilbert16.Retest.WordShuffle
/-!
# Multiplicativity of Taylor coefficient transport

Source convolution and target convolution are two finite groupings of the
same product coefficient fiber. The normalized Taylor word product rule
identifies their weights. Thus the existing Taylor extraction is a ring
homomorphism, including for raw supports with negative exponents.
-/

noncomputable section

open scoped BigOperators Pointwise

namespace Hilbert16.Retest

universe u v

variable {n : ℕ}

namespace CoefficientArray

/-- Enclosing raw support bounds compute the same convolution, since all
added terms have a zero coefficient in at least one factor. -/
theorem coeff_mul_of_support_subset {R : Type u} [Ring R]
    (a b : CoefficientArray n R) {A C : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hC : PrefixLeftFinite C)
    (ha : Function.support a.coeff ⊆ A) (hb : Function.support b.coeff ⊆ C)
    (g : FlagExponent n) :
    (a * b).coeff g =
      ∑ p ∈ Finset.antidiagonal hA.isPWO hC.isPWO g, a.coeff p.1 * b.coeff p.2 := by
  classical
  rw [coeff_mul]
  apply Finset.sum_subset
  · intro p hp
    rcases Finset.mem_antidiagonal.mp hp with ⟨hpa, hpb, hsum⟩
    exact Finset.mem_antidiagonal.mpr ⟨ha hpa, hb hpb, hsum⟩
  · intro p hp hnot
    by_cases hz : a.coeff p.1 = 0
    · rw [hz, zero_mul]
    · have hz' : b.coeff p.2 = 0 := by
        by_contra hne
        exact hnot (Finset.mem_antidiagonal.mpr
          ⟨hz, hne, (Finset.mem_antidiagonal.mp hp).2.2⟩)
      rw [hz', mul_zero]

end CoefficientArray

/-- Grouping a product fiber by the combined raw and increment exponents
gives a raw convolution followed by the actual paired word fiber. -/
theorem sum_productCoefficientFiber_raw_grouped {R : Type u} [AddCommMonoid R]
    {A C B : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hC : PrefixLeftFinite C) (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b) (g : FlagExponent n)
    (weight : (FlagExponent n × List (FlagExponent n)) ×
      (FlagExponent n × List (FlagExponent n)) → R) :
    (∑ p ∈ (finite_productCoefficientFiber hA hC hB hpos g).toFinset, weight p) =
      ∑ k ∈ Finset.antidiagonal (hA.add hC).isPWO
          (hB.addSubmonoid_closure hpos).isPWO g,
        ∑ raw ∈ Finset.antidiagonal hA.isPWO hC.isPWO k.1,
          ∑ words ∈ (finite_pairedCoefficientWords hB.isPWO hpos k.2).toFinset,
            weight ((raw.1, words.1), (raw.2, words.2)) := by
  classical
  let P := (finite_productCoefficientFiber hA hC hB hpos g).toFinset
  let K := Finset.antidiagonal (hA.add hC).isPWO (hB.addSubmonoid_closure hpos).isPWO g
  have hmap (p : (FlagExponent n × List (FlagExponent n)) ×
      (FlagExponent n × List (FlagExponent n))) (hp : p ∈ P) :
      (p.1.1 + p.2.1, p.1.2.sum + p.2.2.sum) ∈ K := by
    have hp' : p ∈ productCoefficientFiber A C B g := by simpa [P] using hp
    have hletters : ∀ b ∈ p.1.2 ++ p.2.2, b ∈ B := by
      intro b hb
      rcases List.mem_append.mp hb with hl | hr
      · exact hp'.2.1 b hl
      · exact hp'.2.2.2.1 b hr
    have hinc : p.1.2.sum + p.2.2.sum ∈
        (AddSubmonoid.closure B : Set (FlagExponent n)) := by
      rw [← List.sum_append, AddSubmonoid.closure_eq_image_sum]
      exact ⟨p.1.2 ++ p.2.2, hletters, rfl⟩
    refine Finset.mem_antidiagonal.mpr
      ⟨⟨p.1.1, hp'.1, p.2.1, hp'.2.2.1, rfl⟩, hinc, ?_⟩
    calc
      (p.1.1 + p.2.1) + (p.1.2.sum + p.2.2.sum) =
          (p.1.1 + p.1.2.sum) + (p.2.1 + p.2.2.sum) := by ac_rfl
      _ = g := hp'.2.2.2.2
  change (∑ p ∈ P, weight p) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmap weight]
  apply Finset.sum_congr rfl
  intro k hk
  have hkg : k.1 + k.2 = g := (Finset.mem_antidiagonal.mp hk).2.2
  let V := Finset.antidiagonal hA.isPWO hC.isPWO k.1
  let Q := (finite_pairedCoefficientWords hB.isPWO hpos k.2).toFinset
  calc
    _ = ∑ q ∈ V ×ˢ Q, weight ((q.1.1, q.2.1), (q.1.2, q.2.2)) := by
      apply Finset.sum_bij (fun p _ => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      · intro p hp
        have hp' : p ∈ productCoefficientFiber A C B g := by
          simpa [P] using (Finset.mem_filter.mp hp).1
        have heq := (Finset.mem_filter.mp hp).2
        apply Finset.mem_product.mpr
        refine ⟨Finset.mem_antidiagonal.mpr ⟨hp'.1, hp'.2.2.1, congrArg Prod.fst heq⟩, ?_⟩
        have hw : (p.1.2, p.2.2) ∈ pairedCoefficientWords B k.2 :=
          ⟨hp'.2.1, hp'.2.2.2.1, congrArg Prod.snd heq⟩
        simpa [Q] using hw
      · intro p hp q hq heq
        exact Prod.ext
          (Prod.ext (congrArg (fun r => r.1.1) heq) (congrArg (fun r => r.2.1) heq))
          (Prod.ext (congrArg (fun r => r.1.2) heq) (congrArg (fun r => r.2.2) heq))
      · intro q hq
        have hr := Finset.mem_antidiagonal.mp (Finset.mem_product.mp hq).1
        have hw : q.2 ∈ pairedCoefficientWords B k.2 := by
          simpa [Q] using (Finset.mem_product.mp hq).2
        have hp' : ((q.1.1, q.2.1), (q.1.2, q.2.2)) ∈ productCoefficientFiber A C B g := by
          refine ⟨hr.1, hw.1, hr.2.1, hw.2.1, ?_⟩
          calc
            (q.1.1 + q.2.1.sum) + (q.1.2 + q.2.2.sum) =
                (q.1.1 + q.1.2) + (q.2.1.sum + q.2.2.sum) := by ac_rfl
            _ = k.1 + k.2 := by rw [hr.2.2, hw.2.2]
            _ = g := hkg
        refine ⟨((q.1.1, q.2.1), (q.1.2, q.2.2)),
          Finset.mem_filter.mpr ⟨?_, Prod.ext hr.2.2 hw.2.2⟩, rfl⟩
        simpa [P] using hp'
      · intro p _
        rfl
    _ = _ := by rw [Finset.sum_product]

namespace OrdinaryChartMap

variable {Context : Type v} {c d : OrdinaryChart Context}

/-- Normalized Taylor transport respects the full finite convolution of
coefficient arrays, including arbitrary negative raw exponents. -/
theorem taylorTransportHom_mul (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d)
    (a b : CoefficientArray n (ChartGerm d)) :
    φ.taylorTransportHom Δ (a * b) = φ.taylorTransportHom Δ a * φ.taylorTransportHom Δ b := by
  classical
  let A := Function.support a.coeff
  let C := Function.support b.coeff
  have hA : PrefixLeftFinite A := a.prefixLeftFinite
  have hC : PrefixLeftFinite C := b.prefixLeftFinite
  have hS := Δ.prefixLeftFinite.addSubmonoid_closure Δ.support_positive
  let weight (p : (FlagExponent n × List (FlagExponent n)) ×
      (FlagExponent n × List (FlagExponent n))) : ChartGerm c :=
    φ.taylorJet Δ p.1.2 (a.coeff p.1.1) * φ.taylorJet Δ p.2.2 (b.coeff p.2.1)
  apply CoefficientArray.ext
  funext g
  have hsource : (φ.taylorTransportHom Δ (a * b)).coeff g =
      ∑ p ∈ (finite_productCoefficientFiber hA hC Δ.prefixLeftFinite Δ.support_positive g).toFinset,
        weight p := by
    have hbound := CoefficientArray.transport_coeff_of_support_subset (a * b)
      (hA.add hC) Δ.prefixLeftFinite Δ.support_positive (fun p => φ.taylorJet Δ p.2)
      (CoefficientArray.support_mul_subset a b)
    change ((a * b).transport Δ.prefixLeftFinite Δ.support_positive
      (fun p => φ.taylorJet Δ p.2)).coeff g = _
    rw [congrFun hbound g]
    change extractTaylorCoefficient (hA.add hC) Δ.prefixLeftFinite Δ.support_positive
      (fun p => φ.taylorJet Δ p.2 ((a * b).coeff p.1)) g = _
    rw [extractTaylorCoefficient_grouped (hA.add hC) Δ.prefixLeftFinite Δ.support_positive
      (fun p => φ.taylorJet Δ p.2 ((a * b).coeff p.1)) g,
      sum_productCoefficientFiber_raw_grouped hA hC Δ.prefixLeftFinite Δ.support_positive g weight]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only
    rw [CoefficientArray.coeff_mul_of_support_subset a b hA hC Set.Subset.rfl Set.Subset.rfl k.1]
    simp only [map_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro raw _
    exact φ.sum_taylorJet_mul Δ k.2 (a.coeff raw.1) (b.coeff raw.2)
  have htarget : (φ.taylorTransportHom Δ a * φ.taylorTransportHom Δ b).coeff g =
      ∑ p ∈ (finite_productCoefficientFiber hA hC Δ.prefixLeftFinite Δ.support_positive g).toFinset,
        weight p := by
    rw [CoefficientArray.coeff_mul_of_support_subset (φ.taylorTransportHom Δ a)
      (φ.taylorTransportHom Δ b) (hA.add hS) (hC.add hS)
      (φ.support_taylorTransportHom_subset Δ a) (φ.support_taylorTransportHom_subset Δ b) g]
    rw [sum_productCoefficientFiber_grouped hA hC Δ.prefixLeftFinite Δ.support_positive g weight]
    apply Finset.sum_congr rfl
    intro k _
    change extractTaylorCoefficient hA Δ.prefixLeftFinite Δ.support_positive
        (fun p => φ.taylorJet Δ p.2 (a.coeff p.1)) k.1 *
      extractTaylorCoefficient hC Δ.prefixLeftFinite Δ.support_positive
        (fun p => φ.taylorJet Δ p.2 (b.coeff p.1)) k.2 = _
    unfold extractTaylorCoefficient
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, weight]
  exact hsource.trans htarget.symm

/-- The existing finite Taylor extraction, with its proved algebra laws. -/
def taylorTransportRingHom (φ : OrdinaryChartMap c d) (Δ : PositiveChartIncrements n c d) :
    CoefficientArray n (ChartGerm d) →+* CoefficientArray n (ChartGerm c) where
  toFun := φ.taylorTransportHom Δ
  map_zero' := map_zero _
  map_one' := taylorTransportHom_one φ Δ
  map_add' := map_add _
  map_mul' := taylorTransportHom_mul φ Δ

@[simp]
theorem taylorTransportRingHom_apply (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (a : CoefficientArray n (ChartGerm d)) :
    φ.taylorTransportRingHom Δ a = φ.taylorTransportHom Δ a := rfl

end OrdinaryChartMap

#print axioms CoefficientArray.coeff_mul_of_support_subset
#print axioms sum_productCoefficientFiber_raw_grouped
#print axioms OrdinaryChartMap.taylorTransportHom_mul
#print axioms OrdinaryChartMap.taylorTransportRingHom

end Hilbert16.Retest
