import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagCalculus.Symbols.PacketExponentialMonomialStatement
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
import Hilbert16.ExponentialMonomial.Pending.DisplayedPlannedEstimates
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.PacketCalculus.FormalRateTranslation
/-!
# The exponential monomial packet

Assembly of the displayed monomial data into the exponential monomial packet.
Source: 04-calculus.tex:315–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The displayed monomial data assemble into an exponential monomial packet
that keeps the whole real room of the base core.
Source: 04-calculus.tex:315–354. -/
theorem monomialPacket_full_room (C : PacketCore Tag F n b)
    (D : PacketData C) (γ : Space m) :
    ∃ M : MonomialPacket C γ, M.core.realDomain = C.realDomain := by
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
      familyReserve R := D.familyReserve (displayedBaseRequest F C γ scaleCoeff scaleRep D R),
      familyReserve_nonnegative R := D.familyReserve_nonnegative (displayedBaseRequest F C γ scaleCoeff scaleRep D R),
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
    (fun sign => displayedCore_formal F C γ scaleCoeff scaleRep sign)⟩, rfl⟩

/-- The full-room monomial packet with its explicit Taylor unit (the same
construction as `monomialPacket_full_room`; retests read the unit).
Source: 04-calculus.tex:315–354,1107–1118. -/
theorem monomialPacket_full_room_taylorUnit (C : PacketCore Tag F n b)
    (D : PacketData C) (γ : Space m) :
    ∃ M : MonomialPacket C γ, M.core.realDomain = C.realDomain ∧
      M.formalUnit = taylorUnit C γ := by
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
      familyReserve R := D.familyReserve (displayedBaseRequest F C γ scaleCoeff scaleRep D R),
      familyReserve_nonnegative R := D.familyReserve_nonnegative (displayedBaseRequest F C γ scaleCoeff scaleRep D R),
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
    (fun sign => displayedCore_formal F C γ scaleCoeff scaleRep sign)⟩, rfl, rfl⟩

/-- The full-room monomial packet with its explicit Taylor unit, on its displayed core for
some displayed scale coefficients (the same construction as
`monomialPacket_full_room_taylorUnit`). Source: 04-calculus.tex:315–354,1107–1118. -/
theorem monomialPacket_full_room_displayed (C : PacketCore Tag F n b)
    (D : PacketData C) (γ : Space m) :
    ∃ M : MonomialPacket C γ, M.formalUnit = taylorUnit C γ ∧
      ∃ scaleCoeff scaleRep, M.core = displayedCore F C γ scaleCoeff scaleRep := by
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
      familyReserve R := D.familyReserve (displayedBaseRequest F C γ scaleCoeff scaleRep D R),
      familyReserve_nonnegative R := D.familyReserve_nonnegative (displayedBaseRequest F C γ scaleCoeff scaleRep D R),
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
    (fun sign => displayedCore_formal F C γ scaleCoeff scaleRep sign)⟩, rfl, scaleCoeff,
    scaleRep, rfl⟩

/-- The displayed monomial data assemble into the exponential monomial packet.
Source: 04-calculus.tex:315–354. -/
theorem monomialPacket_of_displayed (C : PacketCore Tag F n b)
    (D : PacketData C) (_V : PacketPathSupply C D) (γ : Space m) :
    Nonempty (MonomialPacket C γ) :=
  ⟨(monomialPacket_full_room C D γ).choose⟩

end Hilbert16.ExponentialMonomial

namespace Hilbert16.Blueprint.Packages

/-- Translate only strictly later dependent rates, reduce their powers by
the exact triangular flag equations, and use finite Taylor coefficients to
construct the raw monomial's differentiated packet tree.
Source: 04-calculus.tex:315–354. -/
theorem packet_exponential_monomial_proof :
    delta% @_root_.Hilbert16.Blueprint.Packages.packet_exponential_monomial_wiredStatement :=
  Hilbert16.ExponentialMonomial.monomialPacket_of_displayed

#print axioms Hilbert16.ExponentialMonomial.baseNonterminalOnPathTransitionRemainderJet_eq_factored
#print axioms Hilbert16.ExponentialMonomial.expScaleJetAt
#print axioms Hilbert16.ExponentialMonomial.bandScaleEvaluation_jet_eq
#print axioms Hilbert16.ExponentialMonomial.bandMonomialClosedJet
#print axioms Hilbert16.ExponentialMonomial.bandMonomialEvaluation_jet_eq_closedJet
#print axioms Hilbert16.ExponentialMonomial.bandMonomialEvaluation_jet_norm_le
#print axioms Hilbert16.ExponentialMonomial.retained_scale_re_pos
#print axioms Hilbert16.ExponentialMonomial.bandMonomialEvaluation_tailExponent_jet_norm_le
#print axioms Hilbert16.ExponentialMonomial.exists_baseNonterminalOnPathTransitionRemainderJet_factored
#print axioms Hilbert16.ExponentialMonomial.retained_scale_norm_le
#print axioms Hilbert16.ExponentialMonomial.fringe_later_scale_sum_le
#print axioms Hilbert16.ExponentialMonomial.fringe_later_scale_sum_le_half
#print axioms Hilbert16.ExponentialMonomial.fringe_retained_scale_re_le
#print axioms Hilbert16.ExponentialMonomial.tailExponent_sum_split
#print axioms Hilbert16.ExponentialMonomial.fringe_tailExponent_sum_le
#print axioms Hilbert16.ExponentialMonomial.bandMonomialEvaluation_tailExponent_fringe_jet_norm_le
#print axioms Hilbert16.ExponentialMonomial.baseLaterScaleDifferenceExponent
#print axioms Hilbert16.ExponentialMonomial.baseNonterminalOnPathTransitionRemainderJet_empty_eq
#print axioms Hilbert16.ExponentialMonomial.baseNonterminalOnPathTransitionRemainderJet_empty_norm_le
#print axioms Hilbert16.ExponentialMonomial.fringe_determination_scale_gap_le
#print axioms Hilbert16.ExponentialMonomial.baseLaterScaleDifferenceExponent_norm_le
#print axioms Hilbert16.ExponentialMonomial.exists_first_diff_of_not_labelAgrees
#print axioms Hilbert16.ExponentialMonomial.displayedDifferentiatedBoundsOfBase
#print axioms Hilbert16.ExponentialMonomial.monomialIndependentTests
#print axioms Hilbert16.Blueprint.Packages.packet_exponential_monomial_proof

end Hilbert16.Blueprint.Packages
