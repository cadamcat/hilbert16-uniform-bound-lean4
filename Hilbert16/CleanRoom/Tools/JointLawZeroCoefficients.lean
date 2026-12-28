import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.HolomorphicRealUniqueness
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ProbeFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-! # The zero coefficients of the two sides of a packet with one zero germ

When the two sides of a packet have one zero germ (for a positive packet this is the first-leaf comparison
`first_leaf_lateral_germs`: its zero exponent is the first paired one unless both sides vanish there), their holomorphic
zero coefficients are determined by their real restrictions, so they agree on a complex neighbourhood of the ordinary
point. Source: `03-separation.tex:1128–1166`; `04-calculus.tex:561–615`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The two sides of a packet have one zero germ. -/
def ZeroGermsAgree (C : PacketCore Tag F n b) : Prop :=
  (C.tree.array true).coeff (exponentOfCoordinates m 0) = (C.tree.array false).coeff (exponentOfCoordinates m 0)

/-- The holomorphic zero coefficients of the two sides of a packet with one zero germ are defined and agree near the
ordinary point. -/
theorem zeroCoefficients_eventually (germs : ZeroGermsAgree C) :
    ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)), z ∈ (C.coefficient true 0).domain ∧ z ∈ (C.coefficient false 0).domain ∧
      (C.coefficient true 0).value z = (C.coefficient false 0).value z := by
  have agree : (C.tree.array true).coeff (exponentOfCoordinates m 0) =
      (C.tree.array false).coeff (exponentOfCoordinates m 0) := germs
  have germ : ((fun t : Space n => (C.coefficient true 0).value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) =
      ((fun t : Space n => (C.coefficient false 0).value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) :=
    ((C.coefficient true 0).coefficient_germ.trans
      (congrArg (fun c : ComplexOrdinaryGerm b => (c : Germ (𝓝 b) ℂ)) agree)).trans
      (C.coefficient false 0).coefficient_germ.symm
  have real : ∀ᶠ t : Space n in 𝓝 b, (C.coefficient true 0).value (fun i => (t i : ℂ)) =
      (C.coefficient false 0).value (fun i => (t i : ℂ)) :=
    Germ.coe_eq.mp germ
  have same := Hilbert16.AnalyticOperations.holomorphic_eventuallyEq_of_real b _ _
    ((C.coefficient true 0).analytic _ (C.coefficient true 0).contains_germ)
    ((C.coefficient false 0).analytic _ (C.coefficient false 0).contains_germ) real
  filter_upwards [(C.coefficient true 0).domain_open.mem_nhds (C.coefficient true 0).contains_germ,
    (C.coefficient false 0).domain_open.mem_nhds (C.coefficient false 0).contains_germ, same] with z inTrue inFalse
    equal
  exact ⟨inTrue, inFalse, equal⟩

#print axioms zeroCoefficients_eventually

end Hilbert16.CleanRoom.JointGrowth
