import Hilbert16.Blueprint.Elimination.CommonDomains.RootCenter
import Hilbert16.Blueprint.Elimination.CommonDomains.RootPerturbation
import Hilbert16.Blueprint.Elimination.CommonDomains.RootReplay
import Hilbert16.Blueprint.Elimination.CommonDomains.RootTube
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationNumerics.Replay
/-! # Root replay for one center with exponents fixed before it

The common-domain root replay chooses its source and tube exponents and its
needed accuracy for a whole family of centers. Taking the family of all
centers with given dimensions, powers and width, each with one perturbation
per accuracy, fixes these choices before any particular center. A single
perturbation at one accuracy is extended to all accuracies: weakened below
it, and by the center itself above it.
Source: `05-elimination.tex:475–571`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

variable {n p k a e c : ℕ} {b d : ℕ → ℕ} {r : NumericalWidth}

/-- The center itself as a perturbation at every accuracy. -/
def selfPerturbation (C : RootCenter n p k a e c b d r) (T : ℕ) :
    RootPerturbation C T where
  field := C.field
  domain := C.domain
  domain_open := C.domain_open
  field_analytic := C.field_analytic
  sourceConstant := C.sourceConstant
  sourceConstant_positive := C.sourceConstant_positive
  unknownConstant := C.unknownConstant
  unknownConstant_positive := C.unknownConstant_positive
  constant := 1
  constant_positive := one_pos
  estimates := Eventually.of_forall fun q z hz => by
    refine ⟨C.tube_inside q ?_, fun j _ => ?_⟩
    · simpa only [min_self] using hz
    · have zero : (fun y => C.field q y - C.field q y) = fun _ => (0 : Space p) := by
        funext y
        exact sub_self _
      rw [zero, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, one_mul]
      exact pow_nonneg (r.positive q).le T

/-- A perturbation at one accuracy is one at every lower accuracy. -/
def weakenPerturbation {C : RootCenter n p k a e c b d r} {T₀ : ℕ}
    (P : RootPerturbation C T₀) {T : ℕ} (h : T ≤ T₀) : RootPerturbation C T where
  field := P.field
  domain := P.domain
  domain_open := P.domain_open
  field_analytic := P.field_analytic
  sourceConstant := P.sourceConstant
  sourceConstant_positive := P.sourceConstant_positive
  unknownConstant := P.unknownConstant
  unknownConstant_positive := P.unknownConstant_positive
  constant := P.constant
  constant_positive := P.constant_positive
  estimates := P.estimates.mono fun q hq z hz => by
    obtain ⟨dom, bound⟩ := hq z hz
    refine ⟨dom, fun j hj => (bound j hj).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (r.positive q).le (r.small q) h) P.constant_positive.le

/-- One perturbation at every accuracy: the given one weakened at and below
its accuracy, the center itself above it. -/
def widenPerturbation {C : RootCenter n p k a e c b d r} {T₀ : ℕ}
    (P : RootPerturbation C T₀) (T : ℕ) : RootPerturbation C T :=
  if h : T ≤ T₀ then weakenPerturbation P h else selfPerturbation C T

theorem widenPerturbation_self {C : RootCenter n p k a e c b d r} {T₀ : ℕ}
    (P : RootPerturbation C T₀) : widenPerturbation P T₀ = weakenPerturbation P le_rfl := by
  simp only [widenPerturbation, le_refl, dite_true]

theorem weakenPerturbation_field {C : RootCenter n p k a e c b d r} {T₀ T : ℕ}
    (P : RootPerturbation C T₀) (h : T ≤ T₀) : (weakenPerturbation P h).field = P.field := rfl

theorem weakenPerturbation_domain {C : RootCenter n p k a e c b d r} {T₀ T : ℕ}
    (P : RootPerturbation C T₀) (h : T ≤ T₀) : (weakenPerturbation P h).domain = P.domain := rfl

/-- The family of all centers with given dimensions, powers and width, each
with one perturbation per accuracy. -/
abbrev CenterFamily (n p k a e c : ℕ) (b d : ℕ → ℕ) (r : NumericalWidth) : Type :=
  Σ C : RootCenter n p k a e c b d r, ∀ T, RootPerturbation C T

/-- Root replay for one center and one perturbation, with the source and
tube exponents and the needed accuracy fixed before the center. -/
theorem replay_one_center (n p k a e c : ℕ) (b d : ℕ → ℕ) (r : NumericalWidth) :
    ∃ (sourceExponent trialExponent : ℕ) (derivativeExponent : ℕ → ℕ)
      (neededAccuracy : ℕ → ℕ),
      a < sourceExponent ∧ e < trialExponent ∧
      ∀ (C : RootCenter n p k a e c b d r) (T₀ : ℕ) (P : RootPerturbation C T₀)
        (accuracy : ℕ), neededAccuracy accuracy ≤ T₀ →
        ∃ (sourceConstant trialConstant constant : ℝ),
          0 < sourceConstant ∧ 0 < trialConstant ∧ 0 < constant ∧
          ∀ᶠ q in atTop,
            Metric.ball (C.anchor q) (sourceConstant * r.value q ^ sourceExponent) ⊆
              Metric.ball (C.anchor q)
                (min C.sourceConstant P.sourceConstant * r.value q ^ a) ∧
            trialConstant * r.value q ^ trialExponent ≤
              min C.unknownConstant P.unknownConstant * r.value q ^ e ∧
            Nonempty (RootReplay C (weakenPerturbation P le_rfl) q
              (sourceConstant * r.value q ^ sourceExponent)
              (trialConstant * r.value q ^ trialExponent) constant accuracy
                derivativeExponent) := by
  obtain ⟨sE, tE, dE, needed, ha, he, h⟩ :=
    Packages.regular_replay_common_domains_proof (ι := CenterFamily n p k a e c b d r) r
      (fun i => i.1) (fun i T => i.2 T)
  refine ⟨sE, tE, dE, needed, ha, he, fun C T₀ P acc hacc => ?_⟩
  obtain ⟨sC, tC, K, hsC, htC, hK, ev⟩ := h acc ⟨C, widenPerturbation P⟩ T₀ hacc
  refine ⟨sC, tC, K, hsC, htC, hK, ?_⟩
  have e := widenPerturbation_self P
  simp only at ev
  rw [e] at ev
  exact ev

#print axioms selfPerturbation
#print axioms widenPerturbation
#print axioms replay_one_center

end Hilbert16.CleanRoom
