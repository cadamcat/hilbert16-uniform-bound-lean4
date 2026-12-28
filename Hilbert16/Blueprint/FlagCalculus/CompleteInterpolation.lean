import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationDecay
import Hilbert16.ImplicitRoots.InterpolationFunctions
/-! # Later ordinary requests on the same actual interpolant -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}
  {D : OrdinaryInterpolationDatum Q} {c c₀ C : ℝ}

/-- The actual finite tanh formula has slow positive-order real jets at
EVERY fixed order, beyond the order used in its original request. This
concerns the same constructed interpolant, not arbitrary finite-order tests.
Source: 04-calculus.tex:711–727,751–786. -/
theorem LowerJetInterpolant.all_slow_jets (I : LowerJetInterpolant Q D c c₀ C)
    (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hcW : c * Q.width ≤ Real.pi / 8)
    (j : Fin n) (a : ℕ) (ha : 0 < a) :
    Tendsto (realJet a (fun u => (I.test.real_reference u j : ℂ))) atTop (𝓝 0) := by
  have heq : (fun u : ℝ => (I.test.real_reference u j : ℂ)) =
      (fun u : ℝ => (Hilbert16.ImplicitRoots.iRef D c c₀ I.coefficient
        I.evenCorrection I.oddCorrection u j : ℂ)) := by
    funext u
    have hdom : (u : ℂ) ∈ I.test.domain := by
      rw [I.domain]
      simpa only [interpolationStrip, mem_ofPred_eq, Complex.ofReal_im, abs_zero] using Q.width_positive
    calc
      _ = I.test.value u j := (congrFun (I.test.real_agreement u hdom) j).symm
      _ = Hilbert16.ImplicitRoots.iFun D c c₀ I.coefficient I.evenCorrection I.oddCorrection u j :=
        I.formula u j
      _ = _ := congrFun (Hilbert16.ImplicitRoots.iFun_ofReal D c c₀ I.coefficient
        I.evenCorrection I.oddCorrection u) j
  rw [heq]
  exact Hilbert16.ImplicitRoots.iFun_slow_jets D hc₀ hc Q.width_positive hcW
    I.coefficient I.evenCorrection I.oddCorrection j ha

/-- Every later finite ordinary request can retain the entire original
interpolated function, real reference, full strip and target. Constants for
later requests can be chosen separately; no common return time is asserted.
Source: 03-separation.tex:78–112; 04-calculus.tex:751–786. -/
def LowerJetInterpolant.completeTest (I : LowerJetInterpolant Q D c c₀ C)
    (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hcW : c * Q.width ≤ Real.pi / 8) (N : ℕ) :
    OrdinaryTest n b N where
  domain := I.test.domain
  domain_open := I.test.domain_open
  value := I.test.value
  holomorphic := I.test.holomorphic
  real_symmetric := I.test.real_symmetric
  start := I.test.start
  halfWidth := I.test.halfWidth
  halfWidth_positive := I.test.halfWidth_positive
  forward_domain := I.test.forward_domain
  real_reference := I.test.real_reference
  real_agreement := I.test.real_agreement
  return_to_germ := I.test.return_to_germ
  slow_jets := fun j a ha _ => I.all_slow_jets hc₀ hc hcW j a ha

/-- Later-order access preserves the exact original complex trial target. -/
theorem LowerJetInterpolant.completeTest_target (I : LowerJetInterpolant Q D c c₀ C)
    (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hcW : c * Q.width ≤ Real.pi / 8) (N : ℕ) :
    (I.completeTest hc₀ hc hcW N).value (interpolationPoint D) = D.target := I.target

/-- Every pair of later ordinary requests uses literally the same functions
and complete domains. Source: 04-calculus.tex:751–786. -/
theorem LowerJetInterpolant.completeTest_same (I : LowerJetInterpolant Q D c c₀ C)
    (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hcW : c * Q.width ≤ Real.pi / 8) (N M : ℕ) :
    (I.completeTest hc₀ hc hcW N).value = (I.completeTest hc₀ hc hcW M).value ∧
    (I.completeTest hc₀ hc hcW N).real_reference =
      (I.completeTest hc₀ hc hcW M).real_reference ∧
    (I.completeTest hc₀ hc hcW N).domain = (I.completeTest hc₀ hc hcW M).domain :=
  ⟨rfl, rfl, rfl⟩

/-- Every selected member of a controlled interpolation family supports
all later individual requests without changing its complex function.
Source: 04-calculus.tex:751–786. -/
def ControlledOrdinaryInterpolants.completeTest {S : OrdinaryInterpolationScheme Q}
    {ι : Type} {inputs : OrdinaryInterpolationFamilyInput S ι}
    (U : ControlledOrdinaryInterpolants inputs) (i : ι) (N : ℕ) : OrdinaryTest n b N :=
  (U.selected i).completeTest (inputs.bump_positive i) (inputs.bump_le i)
    (by have h := S.pole_margin; linarith) N

/-- The actual original source functions, real references and complete
domains are retained in the selected higher-order tests. -/
theorem ControlledOrdinaryInterpolants.completeTest_original {S : OrdinaryInterpolationScheme Q}
    {ι : Type} {inputs : OrdinaryInterpolationFamilyInput S ι}
    (U : ControlledOrdinaryInterpolants inputs) (i : ι) (N : ℕ) :
    (U.completeTest i N).value = (U.family.test i).value ∧
    (U.completeTest i N).real_reference = (U.family.test i).real_reference ∧
    (U.completeTest i N).domain = (U.family.test i).domain := by
  rw [U.actual_test i]
  exact ⟨rfl, rfl, rfl⟩

/-- Higher-order access still passes through each prescribed original
trial input exactly. -/
theorem ControlledOrdinaryInterpolants.completeTest_target {S : OrdinaryInterpolationScheme Q}
    {ι : Type} {inputs : OrdinaryInterpolationFamilyInput S ι}
    (U : ControlledOrdinaryInterpolants inputs) (i : ι) (N : ℕ) :
    (U.completeTest i N).value (interpolationPoint (inputs.datum i)) = (inputs.datum i).target :=
  (U.selected i).target

#print axioms ControlledOrdinaryInterpolants.completeTest
#print axioms ControlledOrdinaryInterpolants.completeTest_original
#print axioms ControlledOrdinaryInterpolants.completeTest_target

#print axioms LowerJetInterpolant.all_slow_jets
#print axioms LowerJetInterpolant.completeTest
#print axioms LowerJetInterpolant.completeTest_target
#print axioms LowerJetInterpolant.completeTest_same

end Hilbert16.Blueprint
