import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCoherence
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.DisplayedRegime
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.MonomialOutputBounds
import Hilbert16.ExponentialMonomial.MonomialPacket
import Hilbert16.ExponentialMonomial.Pending.DisplayedPlannedEstimates
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.FrameMaps.Pending.DisplayedMapScaleAssembly
import Hilbert16.FramePolynomial.PreparationDomainPullbacks
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Canonical exponential monomials retaining their actual preparation

Source: 03-separation.tex:91–112,174–204; 04-calculus.tex:315–354,407–429.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FrameMaps
open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest Hilbert16.ExponentialMonomial
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Construct one displayed monomial with its canonical Taylor unit, full
evaluation map and actual source preparation. Fixed payload-domain lists pull
back through that same map; the full room, transport and cutoff data remain
attached to the chosen coefficients.
Source: 03-separation.tex:91–112,174–204; 04-calculus.tex:315–354,407–429. -/
theorem exists_canonicalMonomialPacket_with_domainPullbacks_and_formula (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m) :
    ∃ M : MonomialPacket C γ, M.core.realDomain = C.realDomain ∧
      M.formalUnit = taylorUnit C γ ∧
      PreparedScaleLossTransport M.evaluationMap ∧
      ((∀ c r s, (C.cutoff c).value r = (C.cutoff c).value s) →
        ∀ c r s, (M.core.cutoff c).value r = (M.core.cutoff c).value s) ∧
      Hilbert16.FramePolynomial.PreparationDomainPullbacks C M.evaluationMap.prepare ∧
      ∃ (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
        (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)),
        MonomialScaleFormula C scaleCoeff scaleRep ∧
        M.core = displayedCore F C γ scaleCoeff scaleRep ∧
        HEq M.evaluationMap (displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep) ∧
        M.evaluationMap.prepare = displayedSourceRequest F C γ scaleCoeff scaleRep := by
  obtain ⟨scaleCoeff, scaleRep, formula⟩ := monomialScaleData_with_formula C γ
  let hav := monomialAvailability C D γ scaleCoeff scaleRep
  have hind := monomialIndependentTests C D D.availability γ scaleCoeff scaleRep
  obtain ⟨resp, hresp_tr, hresp_bg, hresp_gr⟩ :=
    displayedPlannedEstimates_exists C D γ scaleCoeff scaleRep
  have hdata : PacketData (displayedCore F C γ scaleCoeff scaleRep) :=
    { regime := displayedRegime F C γ scaleCoeff scaleRep D.regime,
      plan := displayedPlan F C γ scaleCoeff scaleRep D,
      coherenceOrder := 0,
      coherence := displayedCoherence F C γ scaleCoeff scaleRep D,
      familyRooms := displayedFamilyRooms C D γ scaleCoeff scaleRep,
      carrier := D.carrier.transfer _ (fun _ hx => hx) (fun _ _ => rfl) fun _ _ => rfl,
      familyReserve := fun R => D.familyReserve (displayedBaseRequest F C γ scaleCoeff scaleRep D R),
      familyReserve_nonnegative := fun R => D.familyReserve_nonnegative (displayedBaseRequest F C γ scaleCoeff scaleRep D R),
      familyRooms_angular := displayedFamilyRooms_angular C D γ scaleCoeff scaleRep,
      availability := hav,
      uniform_forward_anchors :=
        monomialUniformForwardAnchors C D γ scaleCoeff scaleRep,
      ordinary_room := fun R t ht =>
        displayedPlan_ordinary F C γ scaleCoeff scaleRep D R t ht,
      independent_tests := fun R targets => hind R targets
      planned_response := resp
      planned_transition := hresp_tr
      planned_background := hresp_bg
      planned_growth := hresp_gr }
  exact ⟨⟨displayedCore F C γ scaleCoeff scaleRep, hdata, hdata.pathSupply,
    displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep,
    displayedCore_freeDomain F C γ scaleCoeff scaleRep,
    displayedLateralCentralFormula F C γ scaleCoeff scaleRep,
    (fun x hx => displayedCore_real_identity F C γ scaleCoeff scaleRep x hx),
    taylorUnit C γ,
    taylorUnit_positive C γ,
    (fun sign => taylorUnit_constant C γ sign),
    (fun sign => displayedCore_formal F C γ scaleCoeff scaleRep sign)⟩, rfl, rfl,
    displayedMap_scaleTransport C γ scaleCoeff scaleRep, (fun h c r s => h c r s),
    Hilbert16.FramePolynomial.preparationDomainPullbacks_displayedMonomial C γ scaleCoeff scaleRep,
    scaleCoeff, scaleRep, formula, rfl, HEq.rfl, rfl⟩

/-- The canonical monomial retains the original preparation certificate. -/
theorem exists_canonicalMonomialPacket_with_domainPullbacks (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m) :
    ∃ M : MonomialPacket C γ, M.core.realDomain = C.realDomain ∧
      M.formalUnit = taylorUnit C γ ∧
      PreparedScaleLossTransport M.evaluationMap ∧
      ((∀ c r s, (C.cutoff c).value r = (C.cutoff c).value s) →
        ∀ c r s, (M.core.cutoff c).value r = (M.core.cutoff c).value s) ∧
      Hilbert16.FramePolynomial.PreparationDomainPullbacks C M.evaluationMap.prepare ∧
      ∃ (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
        (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)),
        M.core = displayedCore F C γ scaleCoeff scaleRep ∧
        HEq M.evaluationMap (displayedPreparedEvaluationMap F C γ scaleCoeff scaleRep) ∧
        M.evaluationMap.prepare = displayedSourceRequest F C γ scaleCoeff scaleRep := by
  obtain ⟨M, room, unit, transport, cutoff, pullback, coeff, rep, _, core, map, prepare⟩ :=
    exists_canonicalMonomialPacket_with_domainPullbacks_and_formula C D γ
  exact ⟨M, room, unit, transport, cutoff, pullback, coeff, rep, core, map, prepare⟩

end Hilbert16.FrameMaps
