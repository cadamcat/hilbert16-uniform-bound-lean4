import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FactorPlan
import Hilbert16.CleanRoom.FactorRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # Forward control at the enlarged derivative requests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.LocalElimination
open Hilbert16.OneRateLayers.PathSupply

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))

/-- The selected histories and their successors are unchanged.
At an aimed request the extra labels enter before selection, so
the old growth clause also covers the smaller original request.
Source: `03-separation.tex:91–112,1211–1287`,
`04-calculus.tex:46–77,223–241,663–694`. -/
theorem factorClauses :
    ForwardFamilyClauses (factorAvailability C law i)
      law.choose.uniform_forward_anchors.rateConstant
      law.choose.uniform_forward_anchors.growthBound (factorCertificate C law i) := by
  let old := law.choose.uniform_forward_anchors.forward_families
  constructor
  · intro R S cert Q later kept same room background
    obtain ⟨O,a,b,c,d,e,l,f,g,step⟩ :=
      old.successors R (originalFamily C law i S) cert Q later kept same room background
    refine ⟨O,a,b,c,d,e,l,f,g,fun x hx => ?_⟩
    obtain ⟨U,hu⟩ := step x hx
    exact ⟨factorFamily C law i U,hu⟩
  · intro K compact near A p M R joins
    obtain ⟨room,op,base,produce⟩ := old.probes K compact near A p M R joins
    refine ⟨room,op,base,fun t ht constraint => ?_⟩
    obtain ⟨W,O,U,targets,lead,h⟩ := produce t ht constraint
    exact ⟨W,O,factorFamily C law i U,targets,lead,h⟩
  · intro p M R targets constraint
    obtain ⟨σ,lead,U,a,b,c,d,e,f,g,h,cert,growth,profile⟩ :=
      old.aimed p M (factorRequest C law i R) targets constraint
    exact ⟨σ,lead,factorFamily C law i U,a,b,c,d,e,f,g,h,cert,
      fun L le => growth L (le.trans (factorRequest_growth C law i R)),profile⟩
  · intro R S cert Q later kept inside room background
    obtain ⟨O,a,b,c,d,e,l,f,g,step⟩ :=
      old.rebase R (originalFamily C law i S) cert Q later kept inside room background
    refine ⟨O,a,b,c,d,e,l,f,g,fun x hx => ?_⟩
    obtain ⟨U,hu⟩ := step x hx
    exact ⟨factorFamily C law i U,hu⟩

/-- All rates, common bounds and the entire history tree are
retained. Only the initial finite plan has been enlarged.
Source: `03-separation.tex:91–112,1211–1287`. -/
def factorForward :
    UniformForwardAnchorProduction C (factorPlan C law i) (factorAvailability C law i) where
  targets R := law.choose.uniform_forward_anchors.targets (factorRequest C law i R)
  growthBound := law.choose.uniform_forward_anchors.growthBound
  growthBound_sameShape := law.choose.uniform_forward_anchors.growthBound_sameShape
  rateConstant := law.choose.uniform_forward_anchors.rateConstant
  rateConstant_positive := law.choose.uniform_forward_anchors.rateConstant_positive
  produce R targets := by
    obtain ⟨I,hb,hg,forward,rate,growth,tree,state⟩ :=
      law.choose.uniform_forward_anchors.produce (factorRequest C law i R) targets
    have grow := factorRequest_growth C law i R
    refine ⟨I,hb,hg,forward,rate,fun L h => growth L (h.trans grow),tree,fun q => ?_⟩
    obtain ⟨a,b,c,d⟩ := state q
    exact ⟨a,b,c,fun L h => d L (h.trans grow)⟩
  next_growth := law.choose.uniform_forward_anchors.next_growth
  subspace_produce p M R targets onSpace := by
    obtain ⟨I,profile,fixed,hb,hg,forward,rate,growth,tree,state⟩ :=
      law.choose.uniform_forward_anchors.subspace_produce p M (factorRequest C law i R)
        targets onSpace
    have grow := factorRequest_growth C law i R
    refine ⟨I,profile,fixed,hb,hg,forward,rate,fun L h => growth L (h.trans grow),tree,fun q => ?_⟩
    obtain ⟨a,b,c,d⟩ := state q
    exact ⟨a,b,c,fun L h => d L (h.trans grow)⟩
  certified := factorCertificate C law i
  certified_background R S cert :=
    law.choose.uniform_forward_anchors.certified_background R (originalFamily C law i S) cert
  certified_background_later R S cert :=
    law.choose.uniform_forward_anchors.certified_background_later R (originalFamily C law i S) cert
  certified_growth R S cert :=
    law.choose.uniform_forward_anchors.certified_growth R (originalFamily C law i S) cert
  forward_families := factorClauses C law i

#print axioms factorClauses
#print axioms factorForward

end Hilbert16.CleanRoom.Calculation
