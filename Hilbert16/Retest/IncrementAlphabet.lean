import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.ChartComposition
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.SymmetricSeries
import Hilbert16.Retest.TaylorExtraction
import Hilbert16.Retest.TaylorGerm
import Hilbert16.Retest.TaylorMultilinear
import Hilbert16.Retest.WordSeries
/-!
# Enlarging strict-positive increment alphabets

A common alphabet is the positive part of the additive closure of the
original increment support. Words containing a letter outside the actual
support have zero Taylor weight. Enlarging to a prefix-left-finite positive
alphabet therefore changes neither raw-array extraction nor ordinary
analytic Taylor coefficients.
-/

noncomputable section

open Filter
open scoped Topology BigOperators

namespace Hilbert16.Retest

universe u v

/-- The nonzero exponents in the additive closure of an alphabet. -/
def positiveClosureAlphabet {Γ : Type u} [AddCommMonoid Γ] (B : Set Γ) : Set Γ :=
  (AddSubmonoid.closure B : Set Γ) \ {0}

/-- A strict-positive alphabet embeds in its nonzero additive closure. -/
theorem subset_positiveClosureAlphabet {Γ : Type u} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B : Set Γ} (hpos : ∀ b ∈ B, 0 < b) :
    B ⊆ positiveClosureAlphabet B := by
  intro b hb
  exact ⟨AddSubmonoid.subset_closure hb, ne_of_gt (hpos b hb)⟩

/-- Every exponent in the nonzero closure is strict positive. -/
theorem positiveClosureAlphabet_positive {Γ : Type u} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B : Set Γ} (hpos : ∀ b ∈ B, 0 < b) :
    ∀ g ∈ positiveClosureAlphabet B, 0 < g := by
  intro g hg
  have hn : g ≠ 0 := hg.2
  exact lt_of_le_of_ne (nonneg_of_mem_positiveClosure hpos hg.1) hn.symm

variable {n : ℕ}

/-- The common positive closure retains all successive-prefix finiteness
conditions, including for an infinite original alphabet. -/
theorem PrefixLeftFinite.positiveClosureAlphabet {B : Set (FlagExponent n)}
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b) :
    PrefixLeftFinite (positiveClosureAlphabet B) :=
  (hB.addSubmonoid_closure hpos).mono Set.diff_subset

/-- Enlarging the increment alphabet changes no finite extraction when
every word outside the old alphabet has zero weight. The raw support may
contain negative exponents. -/
theorem extractTaylorCoefficient_enlarge_increment {R : Type u} [AddCommMonoid R]
    {A B H : Set (FlagExponent n)} (hA : PrefixLeftFinite A)
    (hB : PrefixLeftFinite B) (hposB : ∀ b ∈ B, 0 < b)
    (hH : PrefixLeftFinite H) (hposH : ∀ b ∈ H, 0 < b) (hBH : B ⊆ H)
    (weight : FlagExponent n × List (FlagExponent n) → R)
    (hzero : ∀ p, ¬ (∀ b ∈ p.2, b ∈ B) → weight p = 0) (g : FlagExponent n) :
    extractTaylorCoefficient hA hB hposB weight g =
      extractTaylorCoefficient hA hH hposH weight g := by
  classical
  unfold extractTaylorCoefficient
  apply Finset.sum_subset
  · intro p hp
    have hp' : p ∈ taylorCoefficientFiber A B g := by simpa using hp
    have hpH : p ∈ taylorCoefficientFiber A H g :=
      ⟨hp'.1, fun b hb => hBH (hp'.2.1 b hb), hp'.2.2⟩
    simpa using hpH
  · intro p hp hnot
    have hp' : p ∈ taylorCoefficientFiber A H g := by simpa using hp
    apply hzero p
    intro hletters
    apply hnot
    have hpB : p ∈ taylorCoefficientFiber A B g := ⟨hp'.1, hletters, hp'.2.2⟩
    simpa using hpB

variable {Context : Type v} {c d e : OrdinaryChart Context}

namespace PositiveChartIncrements

/-- Outside the actual union of increment supports, every coordinate
coefficient is the zero germ. -/
theorem coeff_zero_of_not_mem_support (Δ : PositiveChartIncrements n c d)
    (a : FlagExponent n) (ha : a ∉ Δ.support) (i : Fin d.dimension) :
    (Δ.value i).coeff a = 0 := by
  by_contra hn
  exact ha (Set.mem_iUnion.mpr ⟨i, hn⟩)

/-- Any unsupported letter makes every finite coordinate-assignment
weight vanish, including all repeated occurrences of that letter. -/
theorem slotWeight_zero_of_letter (Δ : PositiveChartIncrements n c d)
    (word : List (FlagExponent n)) (a : FlagExponent n) (hmem : a ∈ word)
    (ha : a ∉ Δ.support) (assignment : Fin word.length → Fin d.dimension) :
    Δ.slotWeight word assignment = 0 := by
  classical
  rcases List.mem_iff_get.mp hmem with ⟨j, hj⟩
  have hz : (∏ k, (Δ.value (assignment k)).coeff (word.get k)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j)
      (by rw [hj]; exact Δ.coeff_zero_of_not_mem_support a ha (assignment j))
  simp only [slotWeight, hz, mul_zero]

end PositiveChartIncrements

namespace OrdinaryChartMap

/-- A Taylor word with an unsupported letter contributes exactly zero
for every ordinary input germ. -/
theorem taylorJet_zero_of_letter (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (word : List (FlagExponent n))
    (a : FlagExponent n) (hmem : a ∈ word) (ha : a ∉ Δ.support) (f : ChartGerm d) :
    φ.taylorJet Δ word f = 0 := by
  change (∑ assignment : Fin word.length → Fin d.dimension,
    Δ.slotWeight word assignment *
      φ.pullback (ChartGerm.iteratedJet (List.ofFn assignment) f)) = 0
  apply Finset.sum_eq_zero
  intro assignment _
  rw [Δ.slotWeight_zero_of_letter word a hmem ha assignment, zero_mul]

/-- Unsupported words vanish without requiring a chosen occurrence of
their missing-support exponent. -/
theorem taylorJet_zero_of_not_supported (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (word : List (FlagExponent n))
    (hnot : ¬ (∀ b ∈ word, b ∈ Δ.support)) (f : ChartGerm d) :
    φ.taylorJet Δ word f = 0 := by
  classical
  rcases not_forall.mp hnot with ⟨a, ha⟩
  rcases not_imp.mp ha with ⟨hmem, hsupport⟩
  exact φ.taylorJet_zero_of_letter Δ word a hmem hsupport f

/-- Raw-array Taylor extraction can use any proved positive upper
alphabet. Its actual coefficient collisions and jets are unchanged. -/
theorem taylorTransportHom_coeff_upperAlphabet (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) {H : Set (FlagExponent n)}
    (hH : PrefixLeftFinite H) (hposH : ∀ b ∈ H, 0 < b) (hsub : Δ.support ⊆ H)
    (a : CoefficientArray n (ChartGerm d)) (g : FlagExponent n) :
    (φ.taylorTransportHom Δ a).coeff g =
      extractTaylorCoefficient a.prefixLeftFinite hH hposH
        (fun p => φ.taylorJet Δ p.2 (a.coeff p.1)) g := by
  change extractTaylorCoefficient a.prefixLeftFinite Δ.prefixLeftFinite Δ.support_positive
    (fun p => φ.taylorJet Δ p.2 (a.coeff p.1)) g = _
  exact extractTaylorCoefficient_enlarge_increment a.prefixLeftFinite Δ.prefixLeftFinite
    Δ.support_positive hH hposH hsub _
    (fun p hnot => φ.taylorJet_zero_of_not_supported Δ p.2 hnot (a.coeff p.1)) g

/-- Ordinary-germ Taylor coefficients can likewise be summed over any
positive upper alphabet; all additional words have proved zero weight. -/
theorem taylorGermRingHom_coeff_upperAlphabet (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) {H : Set (FlagExponent n)}
    (hH : PrefixLeftFinite H) (hposH : ∀ b ∈ H, 0 < b) (hsub : Δ.support ⊆ H)
    (f : ChartGerm d) (g : FlagExponent n) :
    (φ.taylorGermRingHom Δ f).coeff g =
      ∑ word ∈ (finite_coefficientWords hH.isPWO hposH g).toFinset,
        φ.taylorJet Δ word f := by
  classical
  rw [taylorGermRingHom_coeff]
  apply Finset.sum_subset
  · intro word hw
    have hw' : word ∈ coefficientWords Δ.support g := by simpa using hw
    have hwH : word ∈ coefficientWords H g :=
      ⟨fun b hb => hsub (hw'.1 b hb), hw'.2⟩
    simpa using hwH
  · intro word hw hnot
    have hw' : word ∈ coefficientWords H g := by simpa using hw
    apply φ.taylorJet_zero_of_not_supported Δ word
    intro hletters
    apply hnot
    have hwB : word ∈ coefficientWords Δ.support g := ⟨hletters, hw'.2⟩
    simpa using hwB

/-- The raw analytic-series formula is valid over the same positive upper
alphabet, with a complete finite word sum at every output exponent. -/
theorem taylorGermRingHom_coeff_of_series_upperAlphabet (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) {H : Set (FlagExponent n)}
    (hH : PrefixLeftFinite H) (hposH : ∀ b ∈ H, 0 < b) (hsub : Δ.support ⊆ H)
    (f : (Fin d.dimension → ℝ) → ℝ) (hf : AnalyticAt ℝ f d.point)
    (p : (Fin d.dimension → ℝ) → FormalMultilinearSeries ℝ (Fin d.dimension → ℝ) ℝ)
    (hp : ∀ᶠ y in 𝓝 d.point, HasFPowerSeriesAt f (p y) y) (g : FlagExponent n) :
    ChartGerm.germHom c ((φ.taylorGermRingHom Δ (ChartGerm.ofFun f hf)).coeff g) =
      ((fun z => ∑ word ∈ (finite_coefficientWords hH.isPWO hposH g).toFinset,
        p (φ.toFun z) word.length (fun j => Δ.coefficientVector (word.get j) z)) :
          Germ (𝓝 c.point) ℝ) := by
  classical
  rw [φ.taylorGermRingHom_coeff_upperAlphabet Δ hH hposH hsub, map_sum]
  have hword (word : List (FlagExponent n)) :=
    φ.taylorJet_eq_symmetrized_of_series Δ word f hf p hp
  simp_rw [hword]
  rw [← Germ.coe_sum]
  apply Germ.coe_eq.mpr
  filter_upwards [] with z
  simp only [Finset.sum_apply]
  exact sum_coefficientWords_symmetrized hH.isPWO hposH g
    (p (φ.toFun z)) (fun a => Δ.coefficientVector a z)

/-- The original and induced increment alphabets have one common
prefix-left-finite strict-positive upper alphabet. Its two properties are
proved independently of the later composition identity. -/
theorem taylorIncrements_commonAlphabet (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (χ : OrdinaryChartMap d e) :
    Δ.support ⊆ positiveClosureAlphabet Δ.support ∧
      (φ.taylorIncrements Δ χ).support ⊆ positiveClosureAlphabet Δ.support ∧
      PrefixLeftFinite (positiveClosureAlphabet Δ.support) ∧
      (∀ b ∈ positiveClosureAlphabet Δ.support, 0 < b) :=
  ⟨subset_positiveClosureAlphabet Δ.support_positive,
    φ.support_taylorIncrements_subset Δ χ,
    Δ.prefixLeftFinite.positiveClosureAlphabet Δ.support_positive,
    positiveClosureAlphabet_positive Δ.support_positive⟩

#print axioms subset_positiveClosureAlphabet
#print axioms positiveClosureAlphabet_positive
#print axioms PrefixLeftFinite.positiveClosureAlphabet
#print axioms extractTaylorCoefficient_enlarge_increment
#print axioms PositiveChartIncrements.slotWeight_zero_of_letter
#print axioms taylorJet_zero_of_not_supported
#print axioms taylorTransportHom_coeff_upperAlphabet
#print axioms taylorGermRingHom_coeff_upperAlphabet
#print axioms taylorGermRingHom_coeff_of_series_upperAlphabet
#print axioms taylorIncrements_commonAlphabet

end OrdinaryChartMap
end Hilbert16.Retest
