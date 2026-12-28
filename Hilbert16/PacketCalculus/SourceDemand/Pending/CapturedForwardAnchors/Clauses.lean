import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Family
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Probes
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Rebase
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.SourceDemand.Pending.CapturedForwardAnchors.Adapter
import Hilbert16.PacketCalculus.SourceDemand.Pending.CapturedForwardAnchors.Aimed
import Hilbert16.PacketCalculus.SourceDemand.PolynomialAvailability
import Hilbert16.PacketCalculus.SourceDemand.PolynomialGrowth
import Hilbert16.PacketCalculus.SourceDemand.PolynomialPlan
/-!
# Forward family clauses of the captured polynomial plan

Rebase and probe families are the ordinary polynomial families, copied onto
the captured availability with the same histories. Aimed families are produced
at the captured base. The successor clause is the rebase with the room fixed.
Source: 03-separation.tex:91–105,1148–1166,1211–1299,1335–1374; 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint Hilbert16.PacketCalculus.PolyForwardFamilies Set Filter

open scoped Topology

set_option maxHeartbeats 1600000

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

theorem rebase (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare) :
    CertifiedRebaseClause (polyCapturedAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant (polyCapturedGrowthBound A evalMap p D)
      (capturedCertified A evalMap p D reads) := by
  intro R S hcert R' hext held hvals hfits hbackground
  obtain ⟨R'', href, hext_out, hfit, hjoins, hcollar, minShift, hmin, hback, hshift⟩ :=
    PolyForwardFamilies.rebase A evalMap p D reads R (toOrdinary A evalMap p D reads S)
      (certified_toOrdinary A evalMap p D reads hcert) R' hext held hvals hfits hbackground
  refine ⟨R'', href, hext_out, hfit, hjoins, hcollar, minShift, hmin, hback, fun shift hs => ?_⟩
  obtain ⟨S', he, hf, hsucc, hexpr, hclock, hphase, hc, hg⟩ := hshift shift hs
  exact ⟨toCaptured A evalMap p D reads S', he, hf, hsucc, hexpr, hclock, hphase,
    capturedCertified_toCaptured A evalMap p D reads hc, hg⟩

theorem probes (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    CertifiedRequestProbeGrowthClause (polyCapturedAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant (polyCapturedGrowthBound A evalMap p D)
      (capturedCertified A evalMap p D reads) K := by
  intro W pd Mc R₀ hR₀
  obtain ⟨room, hopen, hb, hroom⟩ :=
    PolyForwardFamilies.probes A evalMap p D reads K hK hKb W pd Mc R₀ hR₀
  refine ⟨room, hopen, hb, fun t ht hMc => ?_⟩
  obtain ⟨R₁, R, S, targets, lead, hpack⟩ := hroom t ht hMc
  exact ⟨R₁, R, toCaptured A evalMap p D reads S, targets, lead, hpack⟩

/-- Successor, probe, aimed and rebase clauses at the captured growth constant. -/
theorem capturedForwardFamilies (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare) :
    ForwardFamilyClauses (polyCapturedAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant (polyCapturedGrowthBound A evalMap p D)
      (capturedCertified A evalMap p D reads) := by
  exact ⟨CertifiedRebaseClause.toCertifiedSuccessorGrowthClause _ _ _ _
      (rebase A evalMap p D reads),
    probes A evalMap p D reads,
    aimed A evalMap p D reads,
    rebase A evalMap p D reads⟩

end Hilbert16.PacketCalculus.SourceDemand
