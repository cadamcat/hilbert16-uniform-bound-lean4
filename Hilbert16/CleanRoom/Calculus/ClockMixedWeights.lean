import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.RealPathFrameWeights
import Hilbert16.CleanRoom.Calculus.SampledJetWeightPayment
/-! # The common clock modulus for weighted free derivatives -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped BigOperators Topology

/-- All logarithms are at least the smallest logarithm on the common ordered
room. The smallest logarithm is the same function of the clock on every path.
Source: `02-flags.tex:288–304`; `04-calculus.tex:46–77,588–605`. -/
theorem smallestClock_le_referenceLog {m k : ℕ} {F : FlagSignature m k} (path : FreePath F)
    {u : ℝ} (after : path.start < u) (ordered : Antitone (fun j => path.referenceLog j u))
    (j : Fin m) : Real.exp u ≤ path.referenceLog j u := by
  have last : j ≤ path.smallestNode := by
    have smallest := path.smallest_last
    have inside := j.isLt
    exact Fin.le_iff_val_le_val.mpr (by omega)
  rw [← path.smallest_log u after]
  exact ordered last

/-- One additional free logarithm power yields a common vanishing modulus in
the real clock. The ordinary factors keep their given sampled modulus.
Source: `02-flags.tex:288–295`; `04-calculus.tex:588–605,683–687`. -/
def mixedClockModulus (ordinary : VanishingModulus) : VanishingModulus where
  value := fun u => ordinary.value u + Real.exp (-Real.exp u)
  nonnegative := fun u => add_nonneg (ordinary.nonnegative u) (Real.exp_nonneg _)
  tends_zero := by
    simpa only [add_zero, Function.comp_apply] using ordinary.tends_zero.add
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp Real.tendsto_exp_atTop)

private theorem spareFreePower {u f W x : ℝ} {d : ℕ} (floor : Real.exp u ≤ f)
    (paid : Real.exp (((d : ℝ) * W + 1) * f) * x ≤ 1) :
    Real.exp ((d : ℝ) * (W * f)) * x ≤ Real.exp (-Real.exp u) := by
  have factors : Real.exp ((d : ℝ) * (W * f)) =
      Real.exp (-f) * Real.exp (((d : ℝ) * W + 1) * f) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [factors, mul_assoc]
  calc
    _ ≤ Real.exp (-f) * 1 := mul_le_mul_of_nonneg_left paid (Real.exp_nonneg _)
    _ = Real.exp (-f) := mul_one _
    _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg floor)

/-- The weighted old derivative word is bounded by the fixed ordinary factors
times a single common modulus. The prerequisite free derivative estimate is
requested at the earliest free index with one spare logarithm power.
Source: `04-calculus.tex:588–605,683–687,856–869`. -/
theorem sampledJetWeight_payment_at_clock {N k a d : ℕ} (word : Fin a → Fin N) (order : a ≤ d)
    (ordinarySource : Set (Fin N)) (free : Fin k ↪ Fin N)
    (marked : ∃ e, word e ∈ ordinarySource ∪ range free)
    (weight : Fin N → ℝ) (logarithm : Fin k → ℝ) (ordered : Antitone logarithm)
    (u : ℝ) (floor : ∀ l, Real.exp u ≤ logarithm l) (slow : VanishingModulus)
    {M W C derivative : ℝ} (one : 1 ≤ M) (hW : 0 ≤ W) (hderivative : 0 ≤ derivative)
    (nonnegative : ∀ j, 0 ≤ weight j)
    (ordinary : ∀ j, j ∉ range free → weight j ≤ M)
    (smallOrdinary : ∀ j ∈ ordinarySource, weight j ≤ slow.value u)
    (freeGrowth : ∀ l, weight (free l) ≤ Real.exp (W * logarithm l))
    (ordinaryDerivative : (∀ j, word j ∉ range free) → derivative ≤ C)
    (freeDerivative : ∀ l, (∃ j, word j = free l) →
      (∀ r j, word j = free r → l ≤ r) →
      Real.exp (((d : ℝ) * W + 1) * logarithm l) * derivative ≤ 1) :
    (∏ j, weight (word j)) * derivative ≤ M ^ d * max C 1 * (mixedClockModulus slow).value u :=
  sampledJetWeight_payment word order ordinarySource free marked weight logarithm ordered
    (fun l => (Real.exp_pos u).le.trans (floor l)) one hW ((mixedClockModulus slow).nonnegative u)
    hderivative nonnegative ordinary
    (fun j hj => (smallOrdinary j hj).trans (le_add_of_nonneg_right (Real.exp_nonneg _)))
    freeGrowth ordinaryDerivative (fun l hit first =>
      (spareFreePower (floor l) (freeDerivative l hit first)).trans
        (le_add_of_nonneg_left (slow.nonnegative u)))

/-- At the same paid old sample the bound on a weighted word without a
distinguished time slot only uses fixed constants.
Source: `04-calculus.tex:46–77,540–605,683–687`. -/
theorem sampledJetWeight_uniform_at_clock {N k a d : ℕ} (word : Fin a → Fin N)
    (positive : 0 < a) (order : a ≤ d) (free : Fin k ↪ Fin N)
    (weight : Fin N → ℝ) (logarithm : Fin k → ℝ) (ordered : Antitone logarithm)
    (u : ℝ) (floor : ∀ l, Real.exp u ≤ logarithm l)
    {M W C derivative : ℝ} (one : 1 ≤ M) (hW : 0 ≤ W) (hderivative : 0 ≤ derivative)
    (nonnegative : ∀ j, 0 ≤ weight j)
    (ordinary : ∀ j, j ∉ range free → weight j ≤ M)
    (freeGrowth : ∀ l, weight (free l) ≤ Real.exp (W * logarithm l))
    (ordinaryDerivative : (∀ j, word j ∉ range free) → derivative ≤ C)
    (freeDerivative : ∀ l, (∃ j, word j = free l) →
      (∀ r j, word j = free r → l ≤ r) →
      Real.exp (((d : ℝ) * W + 1) * logarithm l) * derivative ≤ 1) :
    (∏ j, weight (word j)) * derivative ≤ M ^ d * max C 1 * M := by
  classical
  have every : ∃ j, word j ∈ (range free)ᶜ ∪ range free := by
    let j : Fin a := ⟨0, positive⟩
    refine ⟨j, ?_⟩
    by_cases h : word j ∈ range free
    · exact Or.inr h
    · exact Or.inl h
  have clock : Real.exp (-Real.exp u) ≤ M :=
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_nonneg u))).trans one
  exact sampledJetWeight_payment word order (range free)ᶜ free every weight logarithm ordered
    (fun l => (Real.exp_pos u).le.trans (floor l)) one hW (zero_le_one.trans one) hderivative
    nonnegative ordinary ordinary freeGrowth ordinaryDerivative
    (fun l hit first => (spareFreePower (floor l) (freeDerivative l hit first)).trans clock)

#print axioms smallestClock_le_referenceLog
#print axioms mixedClockModulus
#print axioms sampledJetWeight_payment_at_clock
#print axioms sampledJetWeight_uniform_at_clock

end Hilbert16.CleanRoom
