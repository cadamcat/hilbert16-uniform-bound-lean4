import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.PlannedBackgroundTerms
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.RaisedOverlay
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
import Hilbert16.PacketCalculus.SourceDemand.Pending.RestrictCapsRefines
import Hilbert16.PacketCalculus.SourceDemand.Pending.RestrictCapsSelf
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
/-!
# The polynomial plan at a captured base demand

The base packet is asked for the captured prepared demand with the actual
cap restriction. Its comparisons and background truncations and the
captured polynomial control plan determine one output plan.
Source: 04-calculus.tex:34–54,288–310.
-/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- An actual polynomial plan whose base request has captured cap-free
demand, retaining the selected base comparisons and background truncations. -/
def polyCapturedPreparedPlan (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C) (R : PacketRequest m n k b) :
    PlannedPacketRequest (polyOrdinaryTerminalCore A p) R :=
  let U := withUniformCaps R 1 zero_lt_one
  let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
  let P₀ := polyCapturedControlPlan A p D R
  let P_C := D.plan (polyCapturedBaseRequest A evalMap p D R)
  let h_src : (polyControlPlan A p D U).working.Refines (polyBaseRequest A evalMap p D U) :=
    (M.refines _).trans (polyPrepared_growthExtension_base A evalMap p D U).refines
  let h_ref : P₀.working.Refines P_C.working :=
    (restrictCaps_refines h_src R.maximumJoinEpsilon R.maximumJoinEpsilon_positive).trans
      P_C.refines
  { overlayBasePlan P₀ P_C h_ref
      (polyPrepared_controlsLoose A evalMap p D U).angularBufferPowers
      (polyPrepared_controlsLoose A evalMap p D U).safeIntervalLength
      (polyPrepared_controlsLoose A evalMap p D U).collarWindowConstant with
    backgroundTruncation := fun l sign j t ht =>
      P_C.backgroundTruncation l sign j t (h_ref.2.2.2.2.2.2.1 t ht)
    backgroundTruncation_terms := fun l sign j t ht =>
      P_C.backgroundTruncation_terms l sign j t (h_ref.2.2.2.2.2.2.1 t ht)
    background_child_use := fun l sign j t ht hmt a ha =>
      P₀.background_child_use l sign j t ht hmt a
        (Hilbert16.OrdinaryPacketPackages.plannedBackgroundTerm_mem_source P_C l sign j t
          (h_ref.2.2.2.2.2.2.1 t ht) hmt (P_C.backgroundTruncation_terms l sign j t _ hmt) ha) }

end Hilbert16.PacketCalculus.SourceDemand
