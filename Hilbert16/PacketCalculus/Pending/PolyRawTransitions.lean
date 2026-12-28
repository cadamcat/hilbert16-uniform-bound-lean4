import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.SourceGapMargin
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.SourceControlRootTransitions
import Hilbert16.PacketCalculus.Pending.SourceRemainderInduction
import Hilbert16.PacketCalculus.PolyAssembly
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.SourceRemainders
/-!
# Transition remainders of the polynomial raws
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

section Leaves

variable (A : LooseSourceTuple C s) (p : PacketPolynomial s)

/- Task sheet. Source: 04-calculus.tex:245–313 (products and sums of transitions on a common fringe:
|R_F G| ≤ e^{-(M_F - C) Re Z}, choose truncations deep enough, then narrow), 02-flags.tex:735–775.
Idea: the polynomial raw at (band d, prefix α) is the polynomial `p` of the input raws (polyEvalOfBase);
each input has its own differentiated transition (the input bounds transported by `A.evaluationMap`
from `B_base`, at the inputs' truncations), with remainder O(exp (-M Re Z_{d,d})) and jets of the inputs
bounded by their growth `exp (C Re Z_{d,d})` on the fringe (`polyRawGrowth_exists`, this file). Induct on
`p` (constant, input, add, mul): for `mul`, expand both truncated expansions, keep the products of
children with exponent ≤ budget (they are children of the source truncation by the retained-term
bound), and bound the rest by input growth × remainder; jets by Leibniz (SubJetBounds.lean). The weights
`W_d^a` of the children enter differentiated: their jets are bounded through the logarithm jets, which are
polynomial in the scales once background jets are bounded (`B_base.background_jets`, Tr287).
Constants: Kt from the input growth constants, the base constant and the budget; `H` from the base
threshold plus fringe smallness of `W_d`. Large: split by the constructors of `p` in this file.
-/
/-- Leaf: differentiated transition remainders of the polynomial raws at the
source truncation. The input remainders are taken at the inputs' own
truncations; by the retained-term bound every retained input child is a child of
the requested source truncation, so the products of truncated input expansions
differ from the truncated product by finitely many requested children, each
bounded by the input growth on the fringe. Open contract question: the weights of
those children enter differentiated, and their jets need bounded background jets,
which the bounds of the packet data control only up to exponential growth.
Source: 04-calculus.tex:245–313; 02-flags.tex:735–775. -/
theorem polyRawTransitions_exists {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (_hG : PacketLabelGrowth A_base E_base (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (_hside : polySideNeed A p R K ≤ R.minimumSideWeight) :
    ∃ (H : RateThreshold m) (Kt : ℝ),
      (∀ e ∈ H.comparisons, ∃ t ∈ A_base.threshold.comparisons, e.1 = t.1) ∧
      ∀ (t : TransitionRequest m) (_ht : t ∈ R.transitions) (i : ι)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ (R.overlay Q).derivatives →
        ∀ z : ℂ, z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        ((A_base.test i).InWindow B_base.threshold z.re ∧
          PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q h_src (E_base i) z) →
        H.Ready (A_base.test i).path z.re →
        ‖transitionRemainderJet (polyEvalOfBase A.toPacketTuple A.evaluationMap p h_src (E_base i))
          t (sourcePrefixTruncation ((polyOrdinaryTerminalCore A.toPacketTuple p).tree) t.sign
            t.band t.prefixValues t.budget).terms
          word z‖ ≤
          Kt * Real.exp (-t.budget *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  rcases SourceAlgebra.polySourceRemainderControl_exists A p h_src A_base E_base B_base K _hG
      _hside p with ⟨Cp⟩
  exact SourceAlgebra.polyRawTransitions_of_sourceControl A p h_src ι A_base E_base B_base Cp

end Leaves

end Hilbert16.PacketCalculus
