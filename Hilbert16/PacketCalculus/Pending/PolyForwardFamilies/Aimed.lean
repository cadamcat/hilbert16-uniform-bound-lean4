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
/-! # Aimed polynomial families -/

noncomputable section

namespace Hilbert16.PacketCalculus.PolyForwardFamilies

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

theorem aimed (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare) :
    CertifiedAimedGrowthClause (polyOrdinaryAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant (growth (A := A) (evalMap := evalMap) (p := p) (D := D))
      (certified (A := A) (evalMap := evalMap) (p := p) (D := D) reads) := by
  intro pd Mc R T hT
  let M := map (A := A) (evalMap := evalMap) (p := p)
  let P := (polyOrdinaryCentralOperation A p).restriction
  let K := polySrc A p D R
  let base := polyBaseRequest A evalMap p D R
  let Y := (D.plan base).working
  let T_base := T.ofRestrictionSmaller P
    (show (polyPreparedPlan A evalMap p D R).working.ordinary.smaller ⊆ Y.ordinary.smaller
      from Set.Subset.rfl)
  obtain ⟨σ, lead, S, hσ, hlead, hleadTendsto, hanchor, hinput, hlift, hslow,
    hconstraint, hc, hg, hprof⟩ :=
    D.uniform_forward_anchors.forward_families.aimed pd Mc base T_base hT
  have hPZ : (M.prepare (polyDemand A evalMap p D K)).Refines base := by
    rw [polyDemandPrep_eq]
    exact PacketRequest.refines_refl _
  have hPY : (M.prepare (polyDemand A evalMap p D K)).Refines Y := hPZ.trans (D.plan base).refines
  have hjoins : Y.retainedJoins = K.retainedJoins :=
    (D.availability.initial_joins base).trans
      ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).controlsLoose K).retainedJoins
  have zeros : ListsFixedZeros C K := polySrc_zeros A p D R
  let S_out := family reads zeros hPY hPZ hjoins S hg
  refine ⟨σ, lead, S_out, hσ, hlead, hleadTendsto, hanchor, hinput, ?_, hslow,
    hconstraint, certificate reads zeros hPY hPZ hjoins S hg hc, ?_, slowValueOffsetProfile reads zeros hPY hPZ hjoins S hg _ _ hprof⟩
  · intro q
    change (M.evaluateOverlay hPY (S.evaluation q)).lift true _ = _
    rw [M.evaluateOverlay_lift]
    have hband : (polyOrdinaryTerminalCore A p).firstBand = C.firstBand :=
      Fin.ext ((polyOrdinaryTerminalCore A p).firstBand_zero.trans C.firstBand_zero.symm)
    rw [hband]
    exact hlift q
  · exact growthAt reads zeros hPY hPZ hjoins S hg (polyRaised_growthExtension R)

end Hilbert16.PacketCalculus.PolyForwardFamilies
