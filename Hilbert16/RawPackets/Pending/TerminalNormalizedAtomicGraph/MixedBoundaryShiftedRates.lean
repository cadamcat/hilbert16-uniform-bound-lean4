import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryRationalSlope
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedClockConeLimits
/-! # Signed affine rate normalization at a rational boundary slope -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def mixedBoundaryRates (R : MixedRateList) (q ε : ℚ) : MixedRateList where
  count := R.count
  intercept := fun j => R.intercept j+R.slope j*q
  slope := fun j => ε*R.slope j
  fast := R.fast

theorem mixedBoundaryRates_intercept (R : MixedRateList) (q ε : ℚ) (j : Fin R.count) :
    ((mixedBoundaryRates R q ε).intercept j : ℝ) = R.rate (q : ℝ) j := by
  simp [mixedBoundaryRates,MixedRateList.rate]

/-- Signed clock subtraction preserves every affine exponent with all
coefficient copies independent. Source: 08-mixed.tex:18–39;
10-terminal.tex:890–945; 11-counting.tex:838–871. -/
theorem mixedBoundaryRates_affine (R : MixedRateList) (q ε : ℚ) (hε : ε = 1 ∨ ε = -1)
    (L W : ℝ) (j : Fin R.count) :
    ((mixedBoundaryRates R q ε).intercept j : ℝ)*L+
      ((mixedBoundaryRates R q ε).slope j : ℝ)*((ε : ℝ)*(W-(q : ℝ)*L)) =
        (R.intercept j : ℝ)*L+(R.slope j : ℝ)*W := by
  rcases hε with rfl | rfl <;> simp only [mixedBoundaryRates,Rat.cast_add,Rat.cast_mul,Rat.cast_one,
    Rat.cast_neg,one_mul,neg_one_mul] <;> ring

theorem mixedBoundaryRates_rate (R : MixedRateList) (q ε : ℚ) (hε : ε = 1 ∨ ε = -1)
    (c : ℝ) (j : Fin R.count) :
    (mixedBoundaryRates R q ε).rate ((ε : ℝ)*(c-(q : ℝ))) j = R.rate c j := by
  simpa only [MixedRateList.rate,mul_one] using mixedBoundaryRates_affine R q ε hε 1 c j

/-- Original independent admission supplies all zero-slope rate data
for the shifted list. The designated fast subset is unchanged and keeps
half of the original limiting fast margin.
Source: 08-mixed.tex:18–39; 10-terminal.tex:973–1029. -/
theorem mixed_boundary_shifted_rates {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) {sequence : ℕ → Space a}
    (admitted : ∀ n, sequence n ∈ K.domain) (q ε : ℚ) (hε : ε = 1 ∨ ε = -1)
    (ratio : Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 (q : ℝ)))
    (side : ∀ x ∈ K.domain, 0 < (ε : ℝ)*((C.layout x).2.1/(C.layout x).1-(q : ℝ))) :
    (∀ j, 0 ≤ (mixedBoundaryRates S.left q ε).intercept j ∧
      ((mixedBoundaryRates S.left q ε).intercept j = 0 → 0 < (mixedBoundaryRates S.left q ε).slope j)) ∧
    (∀ j, 0 ≤ (mixedBoundaryRates S.right q ε).intercept j ∧
      ((mixedBoundaryRates S.right q ε).intercept j = 0 → 0 < (mixedBoundaryRates S.right q ε).slope j)) ∧
    (∀ j ∈ S.left.fast, S.fastLower/2 ≤ ((mixedBoundaryRates S.left q ε).intercept j : ℝ)) ∧
    (∀ j ∈ S.right.fast, S.fastLower/2 ≤ ((mixedBoundaryRates S.right q ε).intercept j : ℝ)) := by
  obtain ⟨_,hl,hr,hfl,hfr⟩ := mixed_original_finite_ratio_rates C sequence admitted (q : ℝ) ratio
  have classify (R : MixedRateList) (hn : ∀ j, 0 ≤ R.rate (q : ℝ) j)
      (hp : ∀ j, 0 < R.rate ((C.layout (sequence 0)).2.1/(C.layout (sequence 0)).1) j) (j : Fin R.count) :
      0 ≤ (mixedBoundaryRates R q ε).intercept j ∧
        ((mixedBoundaryRates R q ε).intercept j = 0 → 0 < (mixedBoundaryRates R q ε).slope j) := by
    have hi : (0 : ℝ) ≤ ((mixedBoundaryRates R q ε).intercept j : ℝ) := by
      rw [mixedBoundaryRates_intercept]
      exact hn j
    refine ⟨by exact_mod_cast hi,?_⟩
    intro hz
    have hnew := (mixedBoundaryRates_rate R q ε hε
      ((C.layout (sequence 0)).2.1/(C.layout (sequence 0)).1) j).symm ▸ hp j
    have hzero : ((mixedBoundaryRates R q ε).intercept j : ℝ) = 0 := by exact_mod_cast hz
    have hproduct : 0 < ((mixedBoundaryRates R q ε).slope j : ℝ)*
        ((ε : ℝ)*((C.layout (sequence 0)).2.1/(C.layout (sequence 0)).1-(q : ℝ))) := by
      simpa only [MixedRateList.rate,hzero,zero_add] using hnew
    have hslope : (0 : ℝ) < ((mixedBoundaryRates R q ε).slope j : ℝ) :=
      pos_of_mul_pos_left hproduct (side _ (admitted 0)).le
    exact_mod_cast hslope
  refine ⟨classify S.left hl (fun j => ((C.admitted _).mp (admitted 0)).2.2.2.1 j),
    classify S.right hr (fun j => ((C.admitted _).mp (admitted 0)).2.2.2.2.1 j),?_,?_⟩
  · intro j hj
    rw [mixedBoundaryRates_intercept]
    exact hfl j hj
  · intro j hj
    rw [mixedBoundaryRates_intercept]
    exact hfr j hj

end Hilbert16.RawPackets
