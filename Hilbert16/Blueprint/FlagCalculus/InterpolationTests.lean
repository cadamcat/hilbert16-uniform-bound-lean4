import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
/-!
# Lower-jet interpolation and sheet comparison inputs

The constructed ordinary test supplies exactly the ordinary target and
real-jet equalities used by intrinsic sheet coherence. Keeping the free
path then supplies the full packet-test equivalence.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {n : ℕ} {b : Space n}

/-- The ordinary part of finite-jet sheet identification, without any
angular-geometry assumption. Source: 04-calculus.tex:663–671,927–939. -/
def OrdinaryTestsJetEquivalentAt {N M : ℕ} (r : ℕ) (T : OrdinaryTest n b N)
    (U : OrdinaryTest n b M) (z : ℂ) : Prop :=
  T.value z = U.value z ∧ ∀ a, a ≤ r → ∀ j,
    realJet a (fun u => (T.real_reference u j : ℂ)) z.re =
      realJet a (fun u => (U.real_reference u j : ℂ)) z.re

end Hilbert16.Blueprint
