import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RetainedSourceProduct
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.MonomialSkeleton
import Hilbert16.ExponentialMonomial.Pending.DisplayedRawSourceAssembly
import Hilbert16.PacketCalculus.FormalRateTranslation
/-!
# Raw sources of the displayed monomial
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section RawInputLeaves

variable (F) (C : PacketCore Tag F n b) (γ : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
  {R Q : PacketRequest m n k b}
  (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
  (ι : Type) (A_base : ControlledPacketTests F b Q ι)
  (E_base : ∀ i, PacketEvaluation C (A_base.test i))
  (B_base : DifferentiatedPacketBounds A_base E_base)
  (K : ℝ)


/- Task sheet. Source: 04-calculus.tex:407–452 (Lemma calculus-source-pullback: chain rule for
anti-holomorphic defects, factors of size exp (o(U)) only lower the precision).
Idea: each displayed raw is a finite polynomial-exponential expression in the base atoms (background-atlas
raws, backgrounds, current scales) at the same lifts. Its defect in a direction is, by the chain rule,
a finite sum over base atoms of (partial derivative of the expression at the atoms) × (defect of the atom);
every base atom defect has the source decomposition of `B_base`. At cutoff sources use `hL`;
at join sources apply `hLJ` to `B_base.join_factor_loss` and restrict to the output active set.
Output sources are the base sources multiplied by the chain-rule factor, with count bounded by
the finite number of atoms times the base count. Use `PacketSource.retainedProduct` with
r_input < r_out < 1 and r_input/r_out < λ < 1; enlarge the threshold so that the vanishing
factor loss fits the retained precision λ. Cutoff costs are unchanged; the join comparison
uses the enlarged reserve and retained precision.
Constants: κ, κ' from `hL` and `hLJ`, finite source count, retained fraction λ, enlarged reserve.
-/
/-- Leaf: supported sources of the displayed raw defects, pulled back through
the actual chain rule from the base background sources (each raw cutoff source
is a chain-rule factor times a base cutoff source, with the same cost), with
their loss conditions.
Source: 04-calculus.tex:407–452. -/
theorem displayedRawSourceInput_exists {κ κ' : ℝ}
    (hL : DisplayedRawLoss F C γ scaleCoeff scaleRep h_src A_base E_base B_base κ κ')
    (hLJ : DisplayedRawJoinLoss F C γ scaleCoeff scaleRep h_src A_base E_base B_base κ κ')
    (_hG : PacketLabelGrowth A_base E_base
      (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (_hside : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight) :
    Nonempty (DisplayedRawSourceInput F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base
      κ κ' hL) := by
  exact displayedRawSourceInput_indexed F C γ scaleCoeff scaleRep h_src ι
    A_base E_base B_base K hL hLJ _hG _hside

end RawInputLeaves

end Hilbert16.ExponentialMonomial
