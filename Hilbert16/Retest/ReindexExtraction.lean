import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayTransport
import Hilbert16.Retest.ArrayTransportAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.RewriteCoherence
import Hilbert16.Retest.TaylorAlgebra
import Hilbert16.Retest.TaylorExtraction
import Hilbert16.Retest.TaylorWordProduct
import Hilbert16.Retest.TriangularRewrite
/-!
# Taylor extraction under exponent reindexing

An additive exponent equivalence acts on a raw exponent and every position
of its increment word. It bijects the actual coefficient fibers, so their
finite sums agree. Positive triangular changes therefore intertwine array
extraction and the normalized ambient Taylor rules on the entire arrays.
-/

noncomputable section

open scoped BigOperators

namespace Hilbert16.Retest

universe u v w

variable {n : ℕ}

/-- Reindex one raw exponent and all ordered increment positions. -/
def taylorIndexEquiv (e : FlagExponent n ≃+ FlagExponent n) :
    (FlagExponent n × List (FlagExponent n)) ≃ (FlagExponent n × List (FlagExponent n)) where
  toFun p := (e p.1, p.2.map e)
  invFun p := (e.symm p.1, p.2.map e.symm)
  left_inv p := by
    rcases p with ⟨raw, word⟩
    simp [List.map_map]
  right_inv p := by
    rcases p with ⟨raw, word⟩
    simp [List.map_map]

/-- Exact fiber membership is preserved in both directions, including
the empty word and raw exponents of either sign. -/
theorem mem_taylorCoefficientFiber_reindex_iff (e : FlagExponent n ≃+ FlagExponent n)
    {A B : Set (FlagExponent n)} {g : FlagExponent n}
    (p : FlagExponent n × List (FlagExponent n)) :
    taylorIndexEquiv e p ∈ taylorCoefficientFiber (e '' A) (e '' B) (e g) ↔
      p ∈ taylorCoefficientFiber A B g := by
  constructor
  · intro hp
    refine ⟨?_, ?_, ?_⟩
    · rcases hp.1 with ⟨raw, hraw, heq⟩
      have hraw' : raw = p.1 := e.injective heq
      simpa only [hraw'] using hraw
    · intro b hb
      have hmem := hp.2.1 (e b) (List.mem_map.mpr ⟨b, hb, rfl⟩)
      rcases hmem with ⟨old, hold, heq⟩
      have hold' : old = b := e.injective heq
      simpa only [hold'] using hold
    · apply e.injective
      rw [map_add, map_list_sum]
      exact hp.2.2
  · intro hp
    refine ⟨⟨p.1, hp.1, rfl⟩, ?_, ?_⟩
    · intro b hb
      rcases List.mem_map.mp hb with ⟨old, hold, rfl⟩
      exact ⟨old, hp.2.1 old hold, rfl⟩
    · change e p.1 + (p.2.map e).sum = e g
      rw [← map_list_sum, ← map_add, hp.2.2]

namespace TriangularExponentChange

/-- The exact image alphabet still consists entirely of strict positives. -/
theorem positive_image (e : TriangularExponentChange n) {B : Set (FlagExponent n)}
    (hpos : ∀ b ∈ B, 0 < b) : ∀ b ∈ e.addEquiv '' B, 0 < b := by
  rintro b ⟨old, hold, rfl⟩
  exact e.positive (hpos old hold)

end TriangularExponentChange

/-- The full finite collision sum is invariant under exponent reindexing.
The target weight may be arbitrary; its source weight is the actual
raw/word reindexing, not an assumed compatibility field. -/
theorem extractTaylorCoefficient_reindex {R : Type u} [AddCommMonoid R]
    (e : TriangularExponentChange n) {A B : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (weight : FlagExponent n × List (FlagExponent n) → R) (g : FlagExponent n) :
    extractTaylorCoefficient (e.prefixLeftFinite hA) (e.prefixLeftFinite hB)
        (e.positive_image hpos) weight (e.addEquiv g) =
      extractTaylorCoefficient hA hB hpos (fun p => weight (taylorIndexEquiv e.addEquiv p)) g := by
  classical
  unfold extractTaylorCoefficient
  apply Finset.sum_equiv (taylorIndexEquiv e.addEquiv).symm
  · intro p
    simpa only [Set.Finite.mem_toFinset, Equiv.apply_symm_apply] using
      (mem_taylorCoefficientFiber_reindex_iff e.addEquiv (A := A) (B := B) (g := g)
        ((taylorIndexEquiv e.addEquiv).symm p))
  · intro p _
    simp only [Equiv.apply_symm_apply]

namespace CoefficientArray

variable {R : Type u} {S : Type v} [AddCommMonoid R] [AddCommMonoid S]

/-- Actual support-based additive array extraction intertwines with the
constructed reindexing. All finite collision fibers are reindexed exactly. -/
theorem transport_reindex (a : CoefficientArray n R) (e : TriangularExponentChange n)
    {B : Set (FlagExponent n)} (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (jet : FlagExponent n × List (FlagExponent n) → R →+ S) :
    (a.reindex e).transport (e.prefixLeftFinite hB) (e.positive_image hpos)
        (fun p => jet ((taylorIndexEquiv e.addEquiv).symm p)) =
      (a.transport hB hpos jet).reindex e := by
  classical
  have ha : Function.support (a.reindex e).coeff ⊆ e.addEquiv '' Function.support a.coeff := by
    rw [support_reindex]
  apply ext
  funext g
  obtain ⟨h, rfl⟩ := e.addEquiv.surjective g
  rw [coeff_reindex_map]
  rw [congrFun (transport_coeff_of_support_subset (a.reindex e)
    (e.prefixLeftFinite a.prefixLeftFinite) (e.prefixLeftFinite hB)
    (e.positive_image hpos) (fun p => jet ((taylorIndexEquiv e.addEquiv).symm p)) ha)
    (e.addEquiv h)]
  change extractTaylorCoefficient (e.prefixLeftFinite a.prefixLeftFinite)
      (e.prefixLeftFinite hB) (e.positive_image hpos)
      (fun p => jet ((taylorIndexEquiv e.addEquiv).symm p) ((a.reindex e).coeff p.1))
      (e.addEquiv h) =
    extractTaylorCoefficient a.prefixLeftFinite hB hpos (fun p => jet p (a.coeff p.1)) h
  rw [extractTaylorCoefficient_reindex e a.prefixLeftFinite hB hpos]
  simp only [Equiv.symm_apply_apply]
  change extractTaylorCoefficient a.prefixLeftFinite hB hpos
      (fun p => jet p ((a.reindex e).coeff (e.addEquiv p.1))) h = _
  simp only [coeff_reindex_map]

end CoefficientArray

variable {Context : Type w} {c d : OrdinaryChart Context}

namespace PositiveChartIncrements

/-- Reindex each actual coordinate increment, retaining its ambient charts. -/
def reindex (Δ : PositiveChartIncrements n c d) (e : TriangularExponentChange n) :
    PositiveChartIncrements n c d where
  value i := (Δ.value i).reindex e
  positive := by
    intro i g hg
    have hsrc : (Δ.value i).coeff (e.addEquiv.symm g) ≠ 0 := hg
    simpa only [e.addEquiv.apply_symm_apply] using e.positive (Δ.positive i _ hsrc)

@[simp]
theorem value_reindex (Δ : PositiveChartIncrements n c d) (e : TriangularExponentChange n)
    (i : Fin d.dimension) : (Δ.reindex e).value i = (Δ.value i).reindex e := rfl

/-- The increment alphabet is the exact image of the original alphabet. -/
theorem support_reindex (Δ : PositiveChartIncrements n c d) (e : TriangularExponentChange n) :
    (Δ.reindex e).support = e.addEquiv '' Δ.support := by
  change (⋃ i, Function.support ((Δ.value i).reindex e).coeff) =
    e.addEquiv '' (⋃ i, Function.support (Δ.value i).coeff)
  simp only [CoefficientArray.support_reindex, Set.image_iUnion]

end PositiveChartIncrements

namespace OrdinaryChartMap

/-- The recursive ambient contraction is unchanged on mapped exponent
words, since every increment coefficient is retained exactly. -/
theorem unnormalizedTaylorJet_reindex (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (e : TriangularExponentChange n)
    (word : List (FlagExponent n)) (f : ChartGerm d) :
    φ.unnormalizedTaylorJet (Δ.reindex e) (word.map e.addEquiv) f =
      φ.unnormalizedTaylorJet Δ word f := by
  induction word generalizing f with
  | nil => rfl
  | cons a word ih =>
    simp only [List.map_cons, unnormalizedTaylorJet_cons,
      PositiveChartIncrements.value_reindex, CoefficientArray.coeff_reindex_map, ih]

/-- Exponent reindexing does not change normalized ambient Taylor words
or any of their coordinate-assignment multiplicities. -/
theorem taylorJet_reindex (φ : OrdinaryChartMap c d) (Δ : PositiveChartIncrements n c d)
    (e : TriangularExponentChange n) (word : List (FlagExponent n)) (f : ChartGerm d) :
    φ.taylorJet (Δ.reindex e) (word.map e.addEquiv) f = φ.taylorJet Δ word f := by
  simp only [taylorJet_eq_normalization_mul, List.length_map, unnormalizedTaylorJet_reindex]

/-- The corresponding inverse-word formula holds for every target word. -/
theorem taylorJet_reindex_inverse (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (e : TriangularExponentChange n)
    (word : List (FlagExponent n)) (f : ChartGerm d) :
    φ.taylorJet (Δ.reindex e) word f =
      φ.taylorJet Δ (word.map e.addEquiv.symm) f := by
  simpa [List.map_map] using
    taylorJet_reindex φ Δ e (word.map e.addEquiv.symm) f

/-- The whole actual Taylor array, including negative raw exponents,
is independent of the intermediate triangular exponent coordinates. -/
theorem taylorTransportHom_reindex (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (e : TriangularExponentChange n)
    (a : CoefficientArray n (ChartGerm d)) :
    φ.taylorTransportHom (Δ.reindex e) (a.reindex e) =
      (φ.taylorTransportHom Δ a).reindex e := by
  have hjet : (fun p : FlagExponent n × List (FlagExponent n) =>
      φ.taylorJet (Δ.reindex e) p.2) =
      (fun p => φ.taylorJet Δ ((taylorIndexEquiv e.addEquiv).symm p).2) := by
    funext p
    apply AddMonoidHom.ext
    intro f
    exact taylorJet_reindex_inverse φ Δ e p.2 f
  change (a.reindex e).transport (Δ.reindex e).prefixLeftFinite
      (Δ.reindex e).support_positive (fun p => φ.taylorJet (Δ.reindex e) p.2) =
    (a.transport Δ.prefixLeftFinite Δ.support_positive (fun p => φ.taylorJet Δ p.2)).reindex e
  rw [hjet]
  simpa only [PositiveChartIncrements.support_reindex] using
    a.transport_reindex e Δ.prefixLeftFinite Δ.support_positive (fun p => φ.taylorJet Δ p.2)

/-- The same exact diagram holds for the proved Taylor ring maps. -/
theorem taylorTransportRingHom_reindex (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (e : TriangularExponentChange n)
    (a : CoefficientArray n (ChartGerm d)) :
    φ.taylorTransportRingHom (Δ.reindex e) (a.reindex e) =
      (φ.taylorTransportRingHom Δ a).reindex e :=
  taylorTransportHom_reindex φ Δ e a

/-- A fixed signed translation commutes with Taylor extraction after the
same triangular exponent reindexing. -/
theorem taylorTransportRingHom_affineReindex (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (e : TriangularExponentChange n)
    (a : CoefficientArray n (ChartGerm d)) (b : FlagExponent n) :
    φ.taylorTransportRingHom (Δ.reindex e) (a.affineReindex e b) =
      (φ.taylorTransportRingHom Δ a).affineReindex e b := by
  simp only [CoefficientArray.affineReindex, taylorTransportRingHom_shift,
    taylorTransportRingHom_reindex]

end OrdinaryChartMap

#print axioms taylorIndexEquiv
#print axioms mem_taylorCoefficientFiber_reindex_iff
#print axioms extractTaylorCoefficient_reindex
#print axioms CoefficientArray.transport_reindex
#print axioms PositiveChartIncrements.reindex
#print axioms PositiveChartIncrements.support_reindex
#print axioms OrdinaryChartMap.unnormalizedTaylorJet_reindex
#print axioms OrdinaryChartMap.taylorJet_reindex
#print axioms OrdinaryChartMap.taylorTransportHom_reindex
#print axioms OrdinaryChartMap.taylorTransportRingHom_reindex
#print axioms OrdinaryChartMap.taylorTransportRingHom_affineReindex

end Hilbert16.Retest
