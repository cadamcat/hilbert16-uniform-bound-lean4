import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Side-weight invariance of the finite source margin demand -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:292–304; 03-separation.tex:142–147.
Unfold the side demand and finite child coefficients. Use the existing
polyInputGrowth_raiseSideWeight and polyGrowthTransport_raiseSideWeight;
all child labels, transition budgets, gaps and derivative words are unchanged.
The remaining request fields in the input side sum use the existing invariance.
-/
/-- Raising the requested side weight does not change its computed demand.
Source: 04-calculus.tex:292–304; 03-separation.tex:142–147. -/
theorem polySideNeed_raiseSideWeight (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) (W K : ℝ) :
    polySideNeed A p (R.raiseSideWeight W) K = polySideNeed A p R K := by
  unfold polySideNeed
  rw [polyGrowthTransport_raiseSideWeight]
  have hchild :
      polySourceChildGrowth A p (R.raiseSideWeight W) K = polySourceChildGrowth A p R K := by
    unfold polySourceChildGrowth
    rw [polyInputGrowth_raiseSideWeight]
    rfl
  have hmargin :
      polySourceMargin A.toPacketTuple p (R.raiseSideWeight W) =
        polySourceMargin A.toPacketTuple p R := rfl
  unfold polyFringeSideNeed
  rw [hchild, hmargin]
  have hsum :
      (∑ e, |(A.evaluationMap e).sideNeed
        (polyOrdinarySourceRequest A.toPacketTuple p
          (polyTransitionClosure A.toPacketTuple p (R.raiseSideWeight W))) K|) =
      (∑ e, |(A.evaluationMap e).sideNeed
        (polyOrdinarySourceRequest A.toPacketTuple p
          (polyTransitionClosure A.toPacketTuple p R)) K|) := by
    apply Finset.sum_congr rfl
    intro e he
    rw [polyTransitionClosure_raiseSideWeight, polyOrdinarySourceRequest_raiseSideWeight,
      (A.evaluationMap e).sideNeed_raiseSideWeight]
  rw [hsum]

end Hilbert16.PacketCalculus
