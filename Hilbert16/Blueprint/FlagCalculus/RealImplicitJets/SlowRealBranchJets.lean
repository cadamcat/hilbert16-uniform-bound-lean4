import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `SlowRealBranchJets`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RealImplicitJets`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {p q : ℕ}

namespace Packages

end Packages

/-- Actual real solution jets in the form needed by lower-jet trial-input
interpolation. Individual paths return to the same root; positive jets
have one common vanishing modulus on the full real tail.
Source: 04-calculus.tex:683–709,847–855. -/
structure SlowRealBranchJets {P : RealRegularImplicitProblem p q}
    (B : RealOrdinaryBranch P) {d : ℕ} {M : ℝ} {ι : Type}
    (T : RealImplicitPathFamily P d M ι) where
  small : VanishingModulus
  positive_jet : ∀ i j a, 0 < a → a ≤ d → ∀ u, T.start i < u →
    ‖realJet a (fun v => (B.value (T.path i v) j : ℂ)) u‖ ≤ small.value u
  return_to_root : ∀ i, Tendsto (fun u => B.value (T.path i u)) atTop (𝓝 P.root)
