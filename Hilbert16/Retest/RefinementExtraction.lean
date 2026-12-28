import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayTransport
import Hilbert16.Retest.ArrayTransportAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.InsertionTransport
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.ReindexExtraction
import Hilbert16.Retest.TaylorAlgebra
import Hilbert16.Retest.TaylorExtraction
import Hilbert16.Retest.TaylorWordProduct
/-!
# Taylor extraction across unused exponent levels

An unused-level insertion embeds the old raw/word coefficient fibers and
creates no others. Fibers outside its exponent image are empty. Extension
by zero therefore intertwines the actual normalized ambient Taylor rules
on complete coefficient arrays, including their omitted zero leaves.
-/

noncomputable section

open scoped BigOperators

namespace Hilbert16.Retest

universe u v w

variable {m n : ℕ}

namespace FlagInsertion

/-- The unchanged raw exponent and all increment positions gain the same
unused zero coordinates. -/
def taylorIndexMap (e : FlagInsertion m n) (p : FlagExponent m × List (FlagExponent m)) :
    FlagExponent n × List (FlagExponent n) := (e.map p.1, p.2.map e.map)

theorem taylorIndexMap_injective (e : FlagInsertion m n) : Function.Injective e.taylorIndexMap := by
  intro p q hpq
  exact Prod.ext (e.orderEmbedding.injective (congrArg Prod.fst hpq))
    ((List.map_injective_iff.mpr e.orderEmbedding.injective) (congrArg Prod.snd hpq))

/-- Every word whose letters lie in an image alphabet lifts to an old
word with all alphabet memberships retained. -/
theorem lift_word (e : FlagInsertion m n) (B : Set (FlagExponent m))
    (word : List (FlagExponent n)) :
    (∀ b ∈ word, b ∈ e.map '' B) →
      ∃ old : List (FlagExponent m), (∀ b ∈ old, b ∈ B) ∧ old.map e.map = word := by
  induction word with
  | nil => exact fun _ => ⟨[], by simp, rfl⟩
  | cons b word ih =>
    intro hword
    obtain ⟨a, ha, hab⟩ := hword b List.mem_cons_self
    obtain ⟨old, hold, heq⟩ := ih (fun c hc => hword c (List.mem_cons_of_mem _ hc))
    refine ⟨a :: old, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ha
      · exact hold c hc
    · simp only [List.map_cons, hab, heq]

/-- The actual fiber at an old exponent is exactly the image of its old
fiber, with every ordered multiplicity retained. -/
theorem taylorCoefficientFiber_image (e : FlagInsertion m n)
    (A B : Set (FlagExponent m)) (g : FlagExponent m) :
    taylorCoefficientFiber (e.map '' A) (e.map '' B) (e.map g) =
      e.taylorIndexMap '' taylorCoefficientFiber A B g := by
  ext p
  constructor
  · intro hp
    obtain ⟨raw, hraw, hrawmap⟩ := hp.1
    obtain ⟨word, hword, hwordmap⟩ := e.lift_word B p.2 hp.2.1
    refine ⟨(raw, word), ⟨hraw, hword, ?_⟩, Prod.ext hrawmap hwordmap⟩
    apply e.orderEmbedding.injective
    change e.addMonoidHom (raw + word.sum) = e.map g
    rw [map_add, map_list_sum]
    change e.map raw + (word.map e.map).sum = e.map g
    rw [hrawmap, hwordmap]
    exact hp.2.2
  · rintro ⟨q, hq, rfl⟩
    refine ⟨⟨q.1, hq.1, rfl⟩, ?_, ?_⟩
    · intro b hb
      rcases List.mem_map.mp hb with ⟨old, hold, rfl⟩
      exact ⟨old, hq.2.1 old hold, rfl⟩
    · change e.addMonoidHom q.1 + (q.2.map e.addMonoidHom).sum = e.addMonoidHom g
      rw [← map_list_sum, ← map_add, hq.2.2]

/-- No coefficient fiber can have an output outside the old exponent
image: the image is closed under the required finite sums. -/
theorem taylorCoefficientFiber_eq_empty_of_notMem_range (e : FlagInsertion m n)
    (A B : Set (FlagExponent m)) {g : FlagExponent n} (hg : g ∉ Set.range e.map) :
    taylorCoefficientFiber (e.map '' A) (e.map '' B) g = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨raw, _, hrawmap⟩ := hp.1
  obtain ⟨word, _, hwordmap⟩ := e.lift_word B p.2 hp.2.1
  apply hg
  refine ⟨raw + word.sum, ?_⟩
  change e.addMonoidHom (raw + word.sum) = g
  rw [map_add, map_list_sum]
  change e.map raw + (word.map e.map).sum = g
  rw [hrawmap, hwordmap]
  exact hp.2.2

/-- Strict-positive old increments remain strict positive after insertion. -/
theorem positive (e : FlagInsertion m n) {g : FlagExponent m} (hg : 0 < g) :
    0 < e.map g := by
  have h : e.addMonoidHom 0 < e.addMonoidHom g := e.orderEmbedding.strictMono hg
  change 0 < e.addMonoidHom g
  simpa only [map_zero] using h

theorem positive_image (e : FlagInsertion m n) {B : Set (FlagExponent m)}
    (hpos : ∀ b ∈ B, 0 < b) : ∀ b ∈ e.map '' B, 0 < b := by
  rintro b ⟨old, hold, rfl⟩
  exact e.positive (hpos old hold)

/-- Actual finite Taylor collision sums at old exponents are reindexed
by the proved injective and surjective map of the two finite fibers. -/
theorem extractTaylorCoefficient_image {R : Type u} [AddCommMonoid R]
    (e : FlagInsertion m n) {A B : Set (FlagExponent m)}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (weight : FlagExponent n × List (FlagExponent n) → R) (g : FlagExponent m) :
    extractTaylorCoefficient (e.prefixLeftFinite hA) (e.prefixLeftFinite hB)
        (e.positive_image hpos) weight (e.map g) =
      extractTaylorCoefficient hA hB hpos (fun p => weight (e.taylorIndexMap p)) g := by
  classical
  unfold extractTaylorCoefficient
  symm
  apply Finset.sum_bij (fun p _ => e.taylorIndexMap p)
  · intro p hp
    have hmem : e.taylorIndexMap p ∈
        taylorCoefficientFiber (e.map '' A) (e.map '' B) (e.map g) := by
      rw [e.taylorCoefficientFiber_image]
      exact ⟨p, by simpa using hp, rfl⟩
    simpa using hmem
  · intro p _ q _ hpq
    exact e.taylorIndexMap_injective hpq
  · intro p hp
    have hmem : p ∈ taylorCoefficientFiber (e.map '' A) (e.map '' B) (e.map g) := by
      simpa using hp
    rw [e.taylorCoefficientFiber_image] at hmem
    obtain ⟨q, hq, heq⟩ := hmem
    exact ⟨q, by simpa using hq, heq⟩
  · intro _ _
    rfl

/-- Outputs outside the insertion image have zero extraction coefficient,
independently of the weights. -/
theorem extractTaylorCoefficient_of_notMem_range {R : Type u} [AddCommMonoid R]
    (e : FlagInsertion m n) {A B : Set (FlagExponent m)}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (weight : FlagExponent n × List (FlagExponent n) → R) {g : FlagExponent n}
    (hg : g ∉ Set.range e.map) :
    extractTaylorCoefficient (e.prefixLeftFinite hA) (e.prefixLeftFinite hB)
      (e.positive_image hpos) weight g = 0 := by
  classical
  unfold extractTaylorCoefficient
  apply Finset.sum_eq_zero
  intro p hp
  have hmem : p ∈ taylorCoefficientFiber (e.map '' A) (e.map '' B) g := by simpa using hp
  rw [e.taylorCoefficientFiber_eq_empty_of_notMem_range A B hg] at hmem
  exact False.elim hmem

end FlagInsertion

namespace CoefficientArray

variable {R : Type u} {S : Type v}

/-- The actual support of an inserted array is its exact old image. -/
theorem support_refine [AddCommMonoid R] (a : CoefficientArray m R) (e : FlagInsertion m n) :
    Function.support (a.refine e).coeff = e.map '' Function.support a.coeff :=
  e.support_extendCoefficients a.coeff

/-- Every leaf outside the old exponent image is identically zero. -/
theorem coeff_refine_of_notMem_range [AddCommMonoid R] (a : CoefficientArray m R)
    (e : FlagInsertion m n) {g : FlagExponent n} (hg : g ∉ Set.range e.map) :
    (a.refine e).coeff g = 0 := by
  by_contra hne
  have hmem : g ∈ Function.support (a.refine e).coeff := hne
  rw [support_refine] at hmem
  obtain ⟨old, _, heq⟩ := hmem
  exact hg ⟨old, heq⟩

variable [Ring R] [Ring S]

/-- Support-based array extraction commutes with unused-level refinement
when the actual source and target jets agree on mapped raw/word indices. -/
theorem transport_refine (a : CoefficientArray m R) (e : FlagInsertion m n)
    {B : Set (FlagExponent m)} (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (jet : FlagExponent m × List (FlagExponent m) → R →+ S)
    (targetJet : FlagExponent n × List (FlagExponent n) → R →+ S)
    (hjet : ∀ p, targetJet (e.taylorIndexMap p) = jet p) :
    (a.refine e).transport (e.prefixLeftFinite hB) (e.positive_image hpos) targetJet =
      (a.transport hB hpos jet).refine e := by
  have ha : Function.support (a.refine e).coeff ⊆ e.map '' Function.support a.coeff := by
    rw [support_refine]
  have hc := transport_coeff_of_support_subset (a.refine e)
    (e.prefixLeftFinite a.prefixLeftFinite) (e.prefixLeftFinite hB)
    (e.positive_image hpos) targetJet ha
  apply ext
  funext g
  rw [congrFun hc g]
  change extractTaylorCoefficient (e.prefixLeftFinite a.prefixLeftFinite)
      (e.prefixLeftFinite hB) (e.positive_image hpos)
      (fun p => targetJet p ((a.refine e).coeff p.1)) g =
    ((a.transport hB hpos jet).refine e).coeff g
  by_cases hg : g ∈ Set.range e.map
  · obtain ⟨old, rfl⟩ := hg
    rw [coeff_refine_map, e.extractTaylorCoefficient_image a.prefixLeftFinite hB hpos]
    change extractTaylorCoefficient a.prefixLeftFinite hB hpos
      (fun p => targetJet (e.taylorIndexMap p) ((a.refine e).coeff (e.map p.1))) old =
      extractTaylorCoefficient a.prefixLeftFinite hB hpos (fun p => jet p (a.coeff p.1)) old
    simp only [coeff_refine_map, hjet]
  · rw [coeff_refine_of_notMem_range _ e hg]
    exact e.extractTaylorCoefficient_of_notMem_range a.prefixLeftFinite hB hpos _ hg

/-- A single old monomial is inserted at exactly its zero-extended exponent. -/
theorem refine_single (e : FlagInsertion m n) (g : FlagExponent m) (r : R) :
    (single g r).refine e = single (e.map g) r := by
  apply toHahnSeries_injective
  rw [toHahnSeries_refine, toHahnSeries_single, toHahnSeries_single]
  exact HahnSeries.embDomain_single

theorem refine_monomial (e : FlagInsertion m n) (g : FlagExponent m) :
    (monomial g : CoefficientArray m R).refine e = monomial (e.map g) :=
  refine_single e g 1

/-- Every fixed signed raw translation is inserted by the same exponent map. -/
theorem refine_shift (a : CoefficientArray m R) (e : FlagInsertion m n) (g : FlagExponent m) :
    (shift g a).refine e = shift (e.map g) (a.refine e) := by
  change e.arrayRingHom (monomial g * a) = _
  rw [map_mul]
  change (monomial g : CoefficientArray m R).refine e * a.refine e = _
  rw [refine_monomial]
  rfl

end CoefficientArray

variable {Context : Type w} {c d : OrdinaryChart Context}

namespace PositiveChartIncrements

/-- Insert the unused exponent coordinates in every actual slot array. -/
def refine (Δ : PositiveChartIncrements m c d) (e : FlagInsertion m n) :
    PositiveChartIncrements n c d where
  value i := (Δ.value i).refine e
  positive := by
    intro i g hg
    have hmem : g ∈ Function.support ((Δ.value i).refine e).coeff := hg
    rw [CoefficientArray.support_refine] at hmem
    obtain ⟨old, hold, rfl⟩ := hmem
    exact e.positive (Δ.positive i old hold)

@[simp]
theorem value_refine (Δ : PositiveChartIncrements m c d) (e : FlagInsertion m n)
    (i : Fin d.dimension) : (Δ.refine e).value i = (Δ.value i).refine e := rfl

theorem support_refine (Δ : PositiveChartIncrements m c d) (e : FlagInsertion m n) :
    (Δ.refine e).support = e.map '' Δ.support := by
  change (⋃ i, Function.support ((Δ.value i).refine e).coeff) =
    e.map '' (⋃ i, Function.support (Δ.value i).coeff)
  simp only [CoefficientArray.support_refine, Set.image_iUnion]

end PositiveChartIncrements

namespace OrdinaryChartMap

/-- Actual ambient coordinate contractions retain all old increment
coefficients and all derivative slots after insertion of unused levels. -/
theorem unnormalizedTaylorJet_refine (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements m c d) (e : FlagInsertion m n)
    (word : List (FlagExponent m)) (f : ChartGerm d) :
    φ.unnormalizedTaylorJet (Δ.refine e) (word.map e.map) f =
      φ.unnormalizedTaylorJet Δ word f := by
  induction word generalizing f with
  | nil => rfl
  | cons a word ih =>
    simp only [List.map_cons, unnormalizedTaylorJet_cons,
      PositiveChartIncrements.value_refine, CoefficientArray.coeff_refine_map, ih]

theorem taylorJet_refine (φ : OrdinaryChartMap c d) (Δ : PositiveChartIncrements m c d)
    (e : FlagInsertion m n) (word : List (FlagExponent m)) (f : ChartGerm d) :
    φ.taylorJet (Δ.refine e) (word.map e.map) f = φ.taylorJet Δ word f := by
  simp only [taylorJet_eq_normalization_mul, List.length_map, unnormalizedTaylorJet_refine]

/-- Full Taylor extraction intertwines unused-level extension by zero.
Both mapped coefficients and every off-image zero coefficient are included. -/
theorem taylorTransportHom_refine (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements m c d) (e : FlagInsertion m n)
    (a : CoefficientArray m (ChartGerm d)) :
    φ.taylorTransportHom (Δ.refine e) (a.refine e) =
      (φ.taylorTransportHom Δ a).refine e := by
  have hjet (p : FlagExponent m × List (FlagExponent m)) :
      φ.taylorJet (Δ.refine e) (e.taylorIndexMap p).2 = φ.taylorJet Δ p.2 := by
    apply AddMonoidHom.ext
    intro f
    exact taylorJet_refine φ Δ e p.2 f
  change (a.refine e).transport (Δ.refine e).prefixLeftFinite
      (Δ.refine e).support_positive (fun p => φ.taylorJet (Δ.refine e) p.2) =
    (a.transport Δ.prefixLeftFinite Δ.support_positive (fun p => φ.taylorJet Δ p.2)).refine e
  simpa only [PositiveChartIncrements.support_refine] using
    a.transport_refine e Δ.prefixLeftFinite Δ.support_positive
      (fun p => φ.taylorJet Δ p.2) (fun p => φ.taylorJet (Δ.refine e) p.2) hjet

/-- The proved normalized Taylor ring maps satisfy the same exact diagram. -/
theorem taylorTransportRingHom_refine (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements m c d) (e : FlagInsertion m n)
    (a : CoefficientArray m (ChartGerm d)) :
    φ.taylorTransportRingHom (Δ.refine e) (a.refine e) =
      (φ.taylorTransportRingHom Δ a).refine e := taylorTransportHom_refine φ Δ e a

/-- The unused-level diagram also retains arbitrary signed monomial shifts. -/
theorem taylorTransportRingHom_refine_shift (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements m c d) (e : FlagInsertion m n)
    (a : CoefficientArray m (ChartGerm d)) (g : FlagExponent m) :
    φ.taylorTransportRingHom (Δ.refine e) ((CoefficientArray.shift g a).refine e) =
      (CoefficientArray.shift g (φ.taylorTransportRingHom Δ a)).refine e := by
  rw [taylorTransportRingHom_refine, taylorTransportRingHom_shift]

end OrdinaryChartMap

#print axioms FlagInsertion.taylorIndexMap_injective
#print axioms FlagInsertion.lift_word
#print axioms FlagInsertion.taylorCoefficientFiber_image
#print axioms FlagInsertion.taylorCoefficientFiber_eq_empty_of_notMem_range
#print axioms FlagInsertion.extractTaylorCoefficient_image
#print axioms FlagInsertion.extractTaylorCoefficient_of_notMem_range
#print axioms CoefficientArray.transport_refine
#print axioms CoefficientArray.refine_shift
#print axioms PositiveChartIncrements.refine
#print axioms PositiveChartIncrements.support_refine
#print axioms OrdinaryChartMap.taylorJet_refine
#print axioms OrdinaryChartMap.taylorTransportHom_refine
#print axioms OrdinaryChartMap.taylorTransportRingHom_refine
#print axioms OrdinaryChartMap.taylorTransportRingHom_refine_shift

end Hilbert16.Retest
