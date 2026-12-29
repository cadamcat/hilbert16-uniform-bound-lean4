import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.CleanRoom.FactorForward
/-! # The source datum after finite preparation for the mixed derivative -/

noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.LocalElimination
open Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))

/-- The extra labels and uses precede all later path and room
choices. The unmodified source working plan at that larger request
fixes the evaluation, both cut lists and every growth constant.
Source: `03-separation.tex:91–112,132–147`, `04-calculus.tex:223–241,
356–402`. -/
def factorDatum : PacketData C where
  regime := law.choose.regime
  plan := factorPlan C law i
  coherenceOrder := law.choose.coherenceOrder
  coherence := factorCoherence C law i
  availability := factorAvailability C law i
  uniform_forward_anchors := factorForward C law i
  ordinary_room R := law.choose.ordinary_room (factorRequest C law i R)
  independent_tests R := law.choose.independent_tests (factorRequest C law i R)
  familyRooms R := law.choose.familyRooms (factorRequest C law i R)
  planned_response R := law.choose.planned_response (factorRequest C law i R)
  planned_transition R := law.choose.planned_transition (factorRequest C law i R)
  planned_background R := law.choose.planned_background (factorRequest C law i R)
  planned_growth R ι A cover room seed L h :=
    law.choose.planned_growth (factorRequest C law i R) ι A cover room seed L
      (h.trans (factorRequest_growth C law i R))
  carrier := law.choose.carrier
  familyReserve R := law.choose.familyReserve (factorRequest C law i R)
  familyReserve_nonnegative R := law.choose.familyReserve_nonnegative (factorRequest C law i R)
  familyRooms_angular R := law.choose.familyRooms_angular (factorRequest C law i R)

theorem factorDatum_starts :
    CertifiedFamilyStartRestrictions (factorDatum C law i).uniform_forward_anchors := by
  intro R S s a cert hs ha hsa
  obtain ⟨U,h⟩ := law.choose_spec.2.1 R (originalFamily C law i S) s a cert hs ha hsa
  exact ⟨factorFamily C law i U,h⟩

theorem factorDatum_rebase :
    CertifiedFamilyRebaseDomains (factorDatum C law i).uniform_forward_anchors := by
  intro R S cert Q later held inside room background
  obtain ⟨O,a,b,c,d,e,l,f,g,step⟩ :=
    law.choose_spec.2.2.1 R (originalFamily C law i S) cert Q later held inside room background
  refine ⟨O,a,b,c,d,e,l,f,g,fun x hx => ?_⟩
  obtain ⟨U,hu⟩ := step x hx
  exact ⟨factorFamily C law i U,hu⟩

theorem factorDatum_growth :
    AvailabilityLabelGrowth (factorDatum C law i).availability
      (factorDatum C law i).uniform_forward_anchors.growthBound :=
  law.choose_spec.2.2.2

def factorRooms : SupplyRooms C (factorDatum C law i) where
  holds R := law.choose_spec.1.some.rooms.holds (factorRequest C law i R)
  family_of R := law.choose_spec.1.some.rooms.family_of (factorRequest C law i R)
  selected_angular R := law.choose_spec.1.some.rooms.selected_angular (factorRequest C law i R)

def factorEvaluations : DatumEvaluationRooms C (factorDatum C law i) where
  accepts R := law.choose_spec.1.some.evaluations.accepts (factorRequest C law i R)

end Hilbert16.CleanRoom.Calculation
