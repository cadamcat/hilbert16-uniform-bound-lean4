import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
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
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # The current monomial with both its Taylor unit and factor transport -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

/- Proof sketch. Use the literal displayed construction in
`FrameMaps.exists_scaledMonomialPacket`, with its SAME scale data, availability,
response and PacketData witness. Its MonomialPacket record already assigns
`formalUnit := taylorUnit C exponent`; retain that rfl equality in the result
alongside its existing room, scale-loss transport and cutoff clauses. Do not
combine independently chosen monomial witnesses from two existence theorems.
Source: `04-calculus.tex:315–354,407–429,1107–1118`; `11-counting.tex:872–894`. -/
/-- The same selected monomial carries the canonical Taylor unit needed for
retesting and the factor-transport sidecar needed by frame normalization. -/
theorem exists_canonicalScaledMonomialPacket {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (D : PacketData C) (exponent : Space m) :
    ∃ M : MonomialPacket C exponent,
      M.core.realDomain = C.realDomain ∧
      M.formalUnit = taylorUnit C exponent ∧
      PreparedScaleLossTransport M.evaluationMap ∧
      ((∀ c r s, (C.cutoff c).value r = (C.cutoff c).value s) →
        ∀ c r s, (M.core.cutoff c).value r = (M.core.cutoff c).value s) := by
  obtain ⟨scaleCoeff, scaleRep, _⟩ := monomialScaleData C exponent
  let hav := monomialAvailability C D exponent scaleCoeff scaleRep
  have hind := monomialIndependentTests C D D.availability exponent scaleCoeff scaleRep
  obtain ⟨resp, hresp_tr, hresp_bg, hresp_gr⟩ :=
    displayedPlannedEstimates_exists C D exponent scaleCoeff scaleRep
  have hdata : PacketData (displayedCore F C exponent scaleCoeff scaleRep) :=
    { regime := displayedRegime F C exponent scaleCoeff scaleRep D.regime,
      plan := displayedPlan F C exponent scaleCoeff scaleRep D,
      coherenceOrder := 0,
      coherence := displayedCoherence F C exponent scaleCoeff scaleRep D,
      familyRooms := displayedFamilyRooms C D exponent scaleCoeff scaleRep,
      carrier := D.carrier.transfer _ (fun _ hx => hx) (fun _ _ => rfl) fun _ _ => rfl,
      familyReserve := fun R => D.familyReserve (displayedBaseRequest F C exponent scaleCoeff scaleRep D R),
      familyReserve_nonnegative := fun R => D.familyReserve_nonnegative (displayedBaseRequest F C exponent scaleCoeff scaleRep D R),
      familyRooms_angular := displayedFamilyRooms_angular C D exponent scaleCoeff scaleRep,
      availability := hav,
      uniform_forward_anchors :=
        monomialUniformForwardAnchors C D exponent scaleCoeff scaleRep,
      ordinary_room := fun R t ht =>
        displayedPlan_ordinary F C exponent scaleCoeff scaleRep D R t ht,
      independent_tests := fun R targets => hind R targets,
      planned_response := resp,
      planned_transition := hresp_tr,
      planned_background := hresp_bg,
      planned_growth := hresp_gr }
  exact ⟨⟨displayedCore F C exponent scaleCoeff scaleRep, hdata, hdata.pathSupply,
    displayedPreparedEvaluationMap F C exponent scaleCoeff scaleRep,
    displayedCore_freeDomain F C exponent scaleCoeff scaleRep,
    displayedLateralCentralFormula F C exponent scaleCoeff scaleRep,
    (fun x hx => displayedCore_real_identity F C exponent scaleCoeff scaleRep x hx),
    taylorUnit C exponent,
    taylorUnit_positive C exponent,
    (fun sign => taylorUnit_constant C exponent sign),
    (fun sign => displayedCore_formal F C exponent scaleCoeff scaleRep sign)⟩, rfl, rfl,
    Hilbert16.FrameMaps.displayedMap_scaleTransport C exponent scaleCoeff scaleRep,
    fun h c r s => h c r s⟩

end Hilbert16.TerminalModels.TerminalRecipe
