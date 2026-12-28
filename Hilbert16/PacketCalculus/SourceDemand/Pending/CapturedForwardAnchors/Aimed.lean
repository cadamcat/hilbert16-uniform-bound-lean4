import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Family
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Properties
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
import Hilbert16.PacketCalculus.SourceDemand.Pending.CapturedForwardAnchors.Adapter
import Hilbert16.PacketCalculus.SourceDemand.Pending.CapturedForwardAnchors.Caps
import Hilbert16.PacketCalculus.SourceDemand.Pending.CapturedForwardAnchors.Growth
import Hilbert16.PacketCalculus.SourceDemand.PolynomialAvailability
import Hilbert16.PacketCalculus.SourceDemand.PolynomialGrowth
import Hilbert16.PacketCalculus.SourceDemand.PolynomialPlan
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
/-!
# Aimed families at the captured base request

The base production aims through the targets of the cap-restricted base.
The same histories are lifted by the polynomial map at the unit-cap raised
demand, whose preparation refines that base.
Source: 03-separation.tex:1148–1166,1211–1299,1335–1374; 04-calculus.tex:704–794.
-/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint Hilbert16.PacketCalculus.PolyForwardFamilies Set Filter

open scoped Topology

set_option maxHeartbeats 1600000

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

theorem aimed (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare) :
    CertifiedAimedGrowthClause (polyCapturedAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant (polyCapturedGrowthBound A evalMap p D)
      (capturedCertified A evalMap p D reads) := by
  intro pd Mc R T hT
  let M := map (A := A) (evalMap := evalMap) (p := p)
  let P := (polyOrdinaryCentralOperation A p).restriction
  let U := withUniformCaps R 1 zero_lt_one
  let K := polyDemandCapture A p D R
  let base := polyCapturedBaseRequest A evalMap p D R
  let Y := (D.plan base).working
  let T_base := T.ofRestrictionSmaller P
    (show (polyCapturedPreparedPlan A evalMap p D R).working.ordinary.smaller ⊆
      Y.ordinary.smaller from Subset.rfl)
  obtain ⟨σ, lead, S, hσ, hlead, hleadTendsto, hanchor, hinput, hlift, hslow,
      hconstraint, hc, hg, hprof⟩ :=
    D.uniform_forward_anchors.forward_families.aimed pd Mc base T_base hT
  have hRaw : (M.prepare (polyDemand A evalMap p D K)).Refines
      (polyBaseRequest A evalMap p D U) := by
    rw [polyDemandPrep_eq]
    exact PacketRequest.refines_refl _
  have hPZ : (M.prepare (polyDemand A evalMap p D K)).Refines base :=
    hRaw.trans (cap_refines_self _ R.maximumJoinEpsilon R.maximumJoinEpsilon_positive)
  have hPY : (M.prepare (polyDemand A evalMap p D K)).Refines Y :=
    hPZ.trans (D.plan base).refines
  have hjoins : Y.retainedJoins = K.retainedJoins :=
    (D.availability.initial_joins base).trans
      ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).controlsLoose K).retainedJoins
  have zeros : ListsFixedZeros C K :=
    listsFixedZeros_polyControlWorking A p D (withUniformCaps R 1 zero_lt_one)
  let S_out := family reads zeros hPY hPZ hjoins S hg
  have hgrowth : S_out.GrowthAt R (polyCapturedGrowthBound A evalMap p D) := by
    intro L hL
    refine ⟨capturedOverlayGrowth A evalMap p D R hPY (fun L₀ hL₀ => (hg L₀ hL₀).1) L hL,
      fun q => capturedOverlayGrowth A evalMap p D R (S_out.history q).prep_refines
        (fun L₀ hL₀ => (hg L₀ hL₀).2 q) L hL⟩
  refine ⟨σ, lead, toCaptured A evalMap p D reads S_out, hσ, hlead, hleadTendsto, hanchor, hinput, ?_,
      hslow, hconstraint, capturedCertified_toCaptured A evalMap p D reads
        (certificate reads zeros hPY hPZ hjoins S hg hc), hgrowth,
      slowValueOffsetProfile reads zeros hPY hPZ hjoins S hg _ _ hprof⟩
  · intro q
    change (M.evaluateOverlay hPY (S.evaluation q)).lift true _ = _
    rw [M.evaluateOverlay_lift]
    have hband : (polyOrdinaryTerminalCore A p).firstBand = C.firstBand :=
      Fin.ext ((polyOrdinaryTerminalCore A p).firstBand_zero.trans C.firstBand_zero.symm)
    rw [hband]
    exact hlift q

end Hilbert16.PacketCalculus.SourceDemand
