import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.SourceRemainders
/-! # From actual root source control to the original polynomial transition -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:291–313.
Return Cp.threshold and Cp.constant with Cp.exponents. For the actual root
source use polyTransitionSources_self. The ordinary-terminal core retains
the exact original tree. Split t.band.val+1<m versus equality, and rewrite
with polyNonterminalTransitionRemainderJet_eq_source or its terminal version.
Then use the matching Cp field at the root prefix/budget. Overlay preserves
R.derivatives definitionally. This consumes a PRODUCED control and does not
repeat the polynomial induction or ask an original caller for new data.
-/
/-- A control already produced at the original polynomial's root supplies
its original differentiated transition remainder estimate.
Source: 04-calculus.tex:291–313. -/
theorem polyRawTransitions_of_sourceControl
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (Cp : PolySourceRemainderControl A p h_src A_base E_base B_base p) :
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
  refine ⟨Cp.threshold, Cp.constant, Cp.exponents, ?_⟩
  intro t ht i word hword z hz hB hH
  have hwordR : word ∈ R.derivatives := by
    simpa [PacketRequest.overlay] using hword
  have hband : t.band.val + 1 ≤ m := by omega
  rcases Nat.lt_or_eq_of_le hband with hnonterminal | hterminal
  · have hrem := polyNonterminalTransitionRemainderJet_eq_source
      A.toPacketTuple A.evaluationMap p R Q h_src (E_base i) t ht hnonterminal
      word hz hB.2
    have hbound := Cp.nonterminal t ht hnonterminal t.prefixValues t.budget
      (polyTransitionSources_self A.toPacketTuple p t.sign t.band
        t.prefixValues t.budget) i word hwordR z hz hB hH
    rw [show (polyOrdinaryTerminalCore A.toPacketTuple p).tree =
        (polyRawFamily A.toPacketTuple p).tree from rfl]
    change _ ≤ _ at hbound
    rw [hrem]
    exact hbound
  · have hrem := polyTerminalTransitionRemainderJet_eq_source
      A.toPacketTuple A.evaluationMap p R Q h_src (E_base i) t ht hterminal
      word hz hB.2
    have hbound := Cp.terminal t ht hterminal t.prefixValues t.budget
      (polyTransitionSources_self A.toPacketTuple p t.sign t.band
        t.prefixValues t.budget) i word hwordR z hz hB hH
    rw [show (polyOrdinaryTerminalCore A.toPacketTuple p).tree =
        (polyRawFamily A.toPacketTuple p).tree from rfl]
    change _ ≤ _ at hbound
    rw [hrem]
    exact hbound

end Hilbert16.PacketCalculus.SourceAlgebra
