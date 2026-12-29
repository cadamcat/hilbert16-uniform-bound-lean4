import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.FrameMaps.Pending.DisplayedMapScaleAssembly
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.DisplayedMapSamples
import Hilbert16.TerminalModels.Pending.TerminalRecipe.CanonicalMonomialSource
/-! # A canonical monomial source with its local sample transport -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial
  Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Construct the full-room monomial with the actual displayed evaluation
before selecting its Taylor unit and sample transport.
Source: `04-calculus.tex:95–109,223–241,315–354`. -/
theorem exists_monomialPacket_with_samples (C : PacketCore Tag F n b)
    (D : PacketData C) (γ : Space m) :
    ∃ M : MonomialPacket C γ, M.core.realDomain = C.realDomain ∧
      M.formalUnit = taylorUnit C γ ∧ PreparedScaleLossTransport M.evaluationMap ∧
      Nonempty (MapSampleTransport M.evaluationMap.toLoose) := by
  obtain ⟨scaleCoeff, scaleRep, _⟩ := monomialScaleData C γ
  let hav := monomialAvailability C D γ scaleCoeff scaleRep
  have hind := monomialIndependentTests C D D.availability γ scaleCoeff scaleRep
  obtain ⟨resp, hresp_tr, hresp_bg, hresp_gr⟩ :=
    displayedPlannedEstimates_exists C D γ scaleCoeff scaleRep
  have hdata : PacketData (displayedCore F C γ scaleCoeff scaleRep) :=
    { regime := displayedRegime F C γ scaleCoeff scaleRep D.regime,
      plan := displayedPlan F C γ scaleCoeff scaleRep D,
      familyRooms := displayedFamilyRooms C D γ scaleCoeff scaleRep,
      carrier := D.carrier.transfer _ (fun _ hx => hx) (fun _ _ => rfl) fun _ _ => rfl,
      familyReserve := fun R => D.familyReserve (displayedBaseRequest F C γ scaleCoeff scaleRep D R),
      familyReserve_nonnegative := fun R => D.familyReserve_nonnegative (displayedBaseRequest F C γ scaleCoeff scaleRep D R),
      familyRooms_angular := displayedFamilyRooms_angular C D γ scaleCoeff scaleRep,
      coherenceOrder := 0,
      coherence := displayedCoherence F C γ scaleCoeff scaleRep D,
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
    Hilbert16.FrameMaps.displayedMap_scaleTransport C γ scaleCoeff scaleRep,
    ⟨displayedMapSamples C γ scaleCoeff scaleRep⟩⟩

/-- Retain the same monomial and its map when assembling the real field. -/
def canonicalMonomialSourceWithSamples (P : RealPacketField Tag F n b) (γ : Space m) :
    {M : CanonicalMonomialSource P γ // Nonempty (MapSampleTransport M.packet.evaluationMap.toLoose)} := by
  let selected := exists_monomialPacket_with_samples P.core P.data γ
  let M := selected.choose
  have data := selected.choose_spec
  exact ⟨⟨M,data.1,data.2.1,canonicalMonomialConstruction P γ M data.2.1⟩,data.2.2.2⟩

end Hilbert16.TerminalModels.TerminalRecipe
