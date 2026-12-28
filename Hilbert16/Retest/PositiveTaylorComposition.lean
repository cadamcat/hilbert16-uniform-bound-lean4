import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.ChartComposition
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.CompositeIncrements
import Hilbert16.Retest.DerivativeSupport
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.HomogeneousReplay
import Hilbert16.Retest.HomogeneousTaylor
import Hilbert16.Retest.IncrementAlphabet
import Hilbert16.Retest.MixedTaylorCoefficients
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.TaylorAlgebra
import Hilbert16.Retest.TaylorExtraction
import Hilbert16.Retest.TaylorGerm
import Hilbert16.Retest.TaylorIncrementAddition
import Hilbert16.Retest.TupleRegrouping
import Hilbert16.Retest.WordSeries
/-!
# Composition of two positive analytic Taylor substitutions

Each requested coefficient admits one finite homogeneous replay through
the second extraction. Finite convolution identifies the transported
polynomial with the mixed Taylor formula at the composite increments.
This proves the actual analytic germ diagram for two nonzero increment
families, rather than assuming a continuity principle for formal arrays.
-/

noncomputable section

open scoped BigOperators Pointwise

namespace Hilbert16.Retest

universe u

variable {Context : Type u} {b c d : OrdinaryChart Context} {n : ℕ}

namespace OrdinaryChartMap

/-- Extract each old increment array, preserving strict positivity of
every surviving coefficient. -/
def transportTaylorIncrements (ψ : OrdinaryChartMap b c)
    (Δ : PositiveChartIncrements n b c) (Θ : PositiveChartIncrements n c d) :
    PositiveChartIncrements n b d where
  value i := ψ.taylorTransportHom Δ (Θ.value i)
  positive i := ψ.taylorTransportHom_support_positive Δ (Θ.value i) (Θ.positive i)

/-- The extracted old increments belong to the common nonzero semigroup
of the two original increment alphabets. -/
theorem support_transportTaylorIncrements_subset (ψ : OrdinaryChartMap b c)
    (Δ : PositiveChartIncrements n b c) (Θ : PositiveChartIncrements n c d) :
    (ψ.transportTaylorIncrements Δ Θ).support ⊆
      positiveClosureAlphabet (Δ.support ∪ Θ.support) := by
  intro g hg
  have hpos := (ψ.transportTaylorIncrements Δ Θ).support_positive g hg
  refine ⟨?_, ne_of_gt hpos⟩
  rcases Set.mem_iUnion.mp hg with ⟨i, hi⟩
  rcases ψ.support_taylorTransportHom_subset Δ (Θ.value i) hi with
    ⟨raw, hr, inc, hinc, rfl⟩
  apply (AddSubmonoid.closure (Δ.support ∪ Θ.support)).add_mem
  · exact AddSubmonoid.subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨i, hr⟩))
  · exact AddSubmonoid.closure_mono Set.subset_union_left hinc

/-- The previously constructed composite increments are exactly the
induced ordinary increments plus the extracted old increments. -/
theorem composeTaylorIncrements_eq_add (ψ : OrdinaryChartMap b c)
    (Δ : PositiveChartIncrements n b c) (φ : OrdinaryChartMap c d)
    (Θ : PositiveChartIncrements n c d) :
    ψ.composeTaylorIncrements Δ φ Θ =
      (ψ.taylorIncrements Δ φ).add (ψ.transportTaylorIncrements Δ Θ) := by
  apply PositiveChartIncrements.ext
  rfl

/-- The degree-k polynomial in right increments whose ambient derivative
coefficients are evaluated at the complete left increments. -/
def mixedHomogeneousTaylor (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) (k : ℕ) (f : ChartGerm d) :
    CoefficientArray n (ChartGerm c) :=
  ∑ assignment : Fin k → Fin d.dimension,
    CoefficientArray.constantHom n (ChartGerm c) (ChartGerm.taylorNormalization c k) *
      φ.taylorGermRingHom Δ (ChartGerm.iteratedJet (List.ofFn assignment) f) *
      ∏ j, Γ.value (assignment j)

/-- The actual mixed polynomial coefficient is the complete finite
convolution with its right word fiber restricted to its exact degree. -/
theorem mixedHomogeneousTaylor_coeff (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) {H : Set (FlagExponent n)}
    (hH : PrefixLeftFinite H) (hpos : ∀ a ∈ H, 0 < a)
    (hΔ : Δ.support ⊆ H) (hΓ : Γ.support ⊆ H)
    (k : ℕ) (f : ChartGerm d) (g : FlagExponent n) :
    (φ.mixedHomogeneousTaylor Δ Γ k f).coeff g =
      ∑ p ∈ Finset.antidiagonal (hH.addSubmonoid_closure hpos).isPWO
          (hH.addSubmonoid_closure hpos).isPWO g,
        ∑ right ∈ (finite_coefficientWords hH.isPWO hpos p.2).toFinset
            with right.length = k,
          ∑ assignment : Fin right.length → Fin d.dimension,
            Γ.slotWeight right assignment *
              (φ.taylorGermRingHom Δ
                (ChartGerm.iteratedJet (List.ofFn assignment) f)).coeff p.1 := by
  classical
  have hslot (assignment : Fin k → Fin d.dimension) (j : Fin k) :
      Function.support (Γ.value (assignment j)).coeff ⊆ H :=
    fun _ hg => hΓ (Set.mem_iUnion.mpr ⟨assignment j, hg⟩)
  have heval (assignment : Fin k → Fin d.dimension) :
      Function.support
          (φ.taylorGermRingHom Δ (ChartGerm.iteratedJet (List.ofFn assignment) f)).coeff ⊆
        AddSubmonoid.closure H :=
    (φ.support_taylorGermRingHom_subset Δ _).trans (AddSubmonoid.closure_mono hΔ)
  have hprod (assignment : Fin k → Fin d.dimension) :
      Function.support (∏ j, Γ.value (assignment j)).coeff ⊆ AddSubmonoid.closure H :=
    CoefficientArray.support_prod_fin_submonoid (AddSubmonoid.closure H)
      (fun j => Γ.value (assignment j))
      (fun j _ hg => AddSubmonoid.subset_closure (hslot assignment j hg))
  have hcoeff (assignment : Fin k → Fin d.dimension) :
      (CoefficientArray.constantHom n (ChartGerm c) (ChartGerm.taylorNormalization c k) *
        φ.taylorGermRingHom Δ (ChartGerm.iteratedJet (List.ofFn assignment) f) *
        ∏ j, Γ.value (assignment j)).coeff g =
      ∑ p ∈ Finset.antidiagonal (hH.addSubmonoid_closure hpos).isPWO
          (hH.addSubmonoid_closure hpos).isPWO g,
        ∑ tuple ∈ (finite_coefficientTuples hH.isPWO hpos k p.2).toFinset,
          ChartGerm.taylorNormalization c k *
            (∏ j, (Γ.value (assignment j)).coeff (tuple j)) *
            (φ.taylorGermRingHom Δ
              (ChartGerm.iteratedJet (List.ofFn assignment) f)).coeff p.1 := by
    rw [mul_assoc, CoefficientArray.coeff_constantHom_mul,
      CoefficientArray.coeff_mul_of_support_subset _ _
        (hH.addSubmonoid_closure hpos) (hH.addSubmonoid_closure hpos)
        (heval assignment) (hprod assignment) g]
    simp_rw [CoefficientArray.coeff_prod_fin hH hpos _ (hslot assignment), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro tuple _
    ac_rfl
  rw [mixedHomogeneousTaylor, CoefficientArray.coeff_sum]
  simp_rw [hcoeff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  let F := fun (degree : ℕ) (tuple : Fin degree → FlagExponent n) =>
    ∑ assignment : Fin degree → Fin d.dimension,
      ChartGerm.taylorNormalization c degree *
        (∏ j, (Γ.value (assignment j)).coeff (tuple j)) *
        (φ.taylorGermRingHom Δ
          (ChartGerm.iteratedJet (List.ofFn assignment) f)).coeff p.1
  simpa only [tupleWordWeight, PositiveChartIncrements.slotWeight] using
    (sum_coefficientWords_length_eq_tuples hH.isPWO hpos p.2 k F).symm

/-- One output word bound suffices for the complete mixed expansion:
every antidiagonal's left exponent also has an actual support word. -/
theorem taylorGermRingHom_add_coeff_eq_mixed_sum (φ : OrdinaryChartMap c d)
    (Δ Γ : PositiveChartIncrements n c d) {H : Set (FlagExponent n)}
    (hH : PrefixLeftFinite H) (hpos : ∀ a ∈ H, 0 < a)
    (hΔ : Δ.support ⊆ H) (hΓ : Γ.support ⊆ H)
    (f : ChartGerm d) (g : FlagExponent n) :
    (φ.taylorGermRingHom (Δ.add Γ) f).coeff g =
      (∑ k ∈ Finset.range (coefficientDegreeBound hH hpos g),
        φ.mixedHomogeneousTaylor Δ Γ k f).coeff g := by
  classical
  rw [φ.taylorGermRingHom_add_coeff_grouped Δ Γ hH hpos hΔ hΓ f g,
    CoefficientArray.coeff_sum]
  simp_rw [φ.mixedHomogeneousTaylor_coeff Δ Γ hH hpos hΔ hΓ]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_antidiagonal.mp hp
  have hleft : p.1 ∈ (AddSubmonoid.closure H : Set (FlagExponent n)) := hp'.1
  rw [AddSubmonoid.closure_eq_image_sum] at hleft
  rcases hleft with ⟨left, hletters, hsum⟩
  have hfiber : (p.2, left) ∈ taylorCoefficientFiber (AddSubmonoid.closure H) H g :=
    ⟨hp'.2.1, hletters, by rw [hsum, add_comm]; exact hp'.2.2⟩
  have hmap (right : List (FlagExponent n))
      (hr : right ∈ (finite_coefficientWords hH.isPWO hpos p.2).toFinset) :
      right.length ∈ Finset.range (coefficientDegreeBound hH hpos g) :=
    Finset.mem_range.mpr (coefficientWord_length_lt_of_taylorFiber hH hpos hfiber
      (by simpa using hr))
  exact (Finset.sum_fiberwise_of_maps_to hmap
    (fun right => ∑ assignment : Fin right.length → Fin d.dimension,
      Γ.slotWeight right assignment *
        (φ.taylorGermRingHom Δ
          (ChartGerm.iteratedJet (List.ofFn assignment) f)).coeff p.1)).symm

/-- Each extracted homogeneous polynomial is precisely its mixed
polynomial on the composed chart and the two constructed increments. -/
theorem taylorTransportHom_homogeneousTaylor_eq_mixed (ψ : OrdinaryChartMap b c)
    (Δ : PositiveChartIncrements n b c) (φ : OrdinaryChartMap c d)
    (Θ : PositiveChartIncrements n c d) (k : ℕ) (f : ChartGerm d) :
    ψ.taylorTransportHom Δ (φ.homogeneousTaylor Θ k f) =
      (φ.comp ψ).mixedHomogeneousTaylor (ψ.taylorIncrements Δ φ)
        (ψ.transportTaylorIncrements Δ Θ) k f :=
  ψ.taylorTransportHom_homogeneousTaylor Δ φ Θ k f

/-- Actual analytic germ evaluation composes for two nonzero positive
Taylor substitutions. All rearrangements are on proved finite fibers. -/
theorem taylorGermRingHom_comp_positive_apply (ψ : OrdinaryChartMap b c)
    (Δ : PositiveChartIncrements n b c) (φ : OrdinaryChartMap c d)
    (Θ : PositiveChartIncrements n c d) (f : ChartGerm d) :
    (φ.comp ψ).taylorGermRingHom (ψ.composeTaylorIncrements Δ φ Θ) f =
      ψ.taylorTransportHom Δ (φ.taylorGermRingHom Θ f) := by
  classical
  let H := positiveClosureAlphabet (Δ.support ∪ Θ.support)
  obtain ⟨hΔ, hΘ, _, hH, hpos⟩ := ψ.composeTaylorIncrements_commonAlphabet Δ φ Θ
  have hU : (ψ.taylorIncrements Δ φ).support ⊆ H := by
    intro a ha
    have hs := ψ.support_taylorIncrements_subset Δ φ ha
    exact ⟨AddSubmonoid.closure_mono Set.subset_union_left hs.1, hs.2⟩
  have hV : (ψ.transportTaylorIncrements Δ Θ).support ⊆ H :=
    ψ.support_transportTaylorIncrements_subset Δ Θ
  apply CoefficientArray.ext
  funext g
  rw [composeTaylorIncrements_eq_add,
    (φ.comp ψ).taylorGermRingHom_add_coeff_eq_mixed_sum
      (ψ.taylorIncrements Δ φ) (ψ.transportTaylorIncrements Δ Θ)
      hH hpos hU hV f g,
    CoefficientArray.coeff_sum,
    ψ.taylorTransportHom_coeff_homogeneous_sum Δ φ Θ hH hpos hΔ hΘ f g]
  apply Finset.sum_congr rfl
  intro k _
  rw [ψ.taylorTransportHom_homogeneousTaylor_eq_mixed Δ φ Θ]

/-- The full ordinary-germ diagram is an equality of the actual ring
maps defined by finite coefficient extraction. -/
theorem taylorGermRingHom_comp_positive (ψ : OrdinaryChartMap b c)
    (Δ : PositiveChartIncrements n b c) (φ : OrdinaryChartMap c d)
    (Θ : PositiveChartIncrements n c d) :
    (φ.comp ψ).taylorGermRingHom (ψ.composeTaylorIncrements Δ φ Θ) =
      (ψ.taylorTransportRingHom Δ).comp (φ.taylorGermRingHom Θ) := by
  apply RingHom.ext
  intro f
  exact ψ.taylorGermRingHom_comp_positive_apply Δ φ Θ f

/-- Equality of already extracted source germ arrays descends through
the actual composite analytic substitution. -/
theorem taylorGermRingHom_comp_positive_congr (ψ : OrdinaryChartMap b c)
    (Δ : PositiveChartIncrements n b c) (φ : OrdinaryChartMap c d)
    (Θ : PositiveChartIncrements n c d) {f h : ChartGerm d}
    (hfh : φ.taylorGermRingHom Θ f = φ.taylorGermRingHom Θ h) :
    (φ.comp ψ).taylorGermRingHom (ψ.composeTaylorIncrements Δ φ Θ) f =
      (φ.comp ψ).taylorGermRingHom (ψ.composeTaylorIncrements Δ φ Θ) h := by
  rw [ψ.taylorGermRingHom_comp_positive_apply Δ φ Θ f,
    ψ.taylorGermRingHom_comp_positive_apply Δ φ Θ h, hfh]

end OrdinaryChartMap

#print axioms OrdinaryChartMap.transportTaylorIncrements
#print axioms OrdinaryChartMap.support_transportTaylorIncrements_subset
#print axioms OrdinaryChartMap.composeTaylorIncrements_eq_add
#print axioms OrdinaryChartMap.mixedHomogeneousTaylor
#print axioms OrdinaryChartMap.mixedHomogeneousTaylor_coeff
#print axioms OrdinaryChartMap.taylorGermRingHom_add_coeff_eq_mixed_sum
#print axioms OrdinaryChartMap.taylorTransportHom_homogeneousTaylor_eq_mixed
#print axioms OrdinaryChartMap.taylorGermRingHom_comp_positive_apply
#print axioms OrdinaryChartMap.taylorGermRingHom_comp_positive
#print axioms OrdinaryChartMap.taylorGermRingHom_comp_positive_congr

end Hilbert16.Retest
