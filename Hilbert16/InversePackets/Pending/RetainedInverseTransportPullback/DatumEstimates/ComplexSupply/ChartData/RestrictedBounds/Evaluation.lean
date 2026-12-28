import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.EvaluationRestriction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FamilyCertificate
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Geometry
/-! # Retained full evaluations on smaller chart rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.ControlledResponse

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {B : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (B.test i)}
  {rs : FlagPacketResponse B seed}

/-- Restrict the response's full evaluation to the native narrowed chart
family. All independent jet maps and lifted determinations are retained.
Source: 03-separation.tex:91–112; 04-calculus.tex:93–122. -/
def NarrowedResponse.restrictedEvaluation (W : NarrowedResponse rs) (i : ι) :
    PacketEvaluation C (W.family.test i) :=
  restrictPacketEvaluation (rs.evaluation i) (W.input_eq i) (W.domains i)
    (W.collars i) (W.fringes i)
    (fun sign j l z _ => determination_background (W.path i) (W.determination i) sign j l z)
    (fun sign j l z _ => determination_logarithm (W.path i) (W.determination i) sign j l z)
    (W.path i) (W.anchor_response i) (W.side i)

/-- Restriction changes only the band-dependent domains, so the old full
evaluation and every atom keep their global jets and tags.
Source: 03-separation.tex:106–112; 04-calculus.tex:101–122. -/
theorem NarrowedResponse.evaluationAgreement (W : NarrowedResponse rs) (i : ι) :
    PacketStartEvaluationAgreement (rs.evaluation i) (W.restrictedEvaluation i) where
  domains := rfl
  backgroundRawDomains := rfl
  cutoffDomains := rfl
  lifts := rfl
  atom_lifts := by intro a; cases a <;> rfl
  atom_jets := by intro a; cases a <;> rfl

/-- Requested source atoms keep coverage on the smaller band. Background
source atoms belong to that very band; ambient raw domains are unchanged.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127. -/
theorem NarrowedResponse.source_atom_domain (W : NarrowedResponse rs) (i : ι)
    (sign : Bool) (j : Fin m) (atom : PacketAtom C)
    (ha : RequestedSourceObject R sign j atom) {H : RateThreshold m}
    (hdom : (rs.family.test i).sourceRegion H sign j atom ⊆
      atom.domain (rs.evaluation i)) :
    (W.family.test i).sourceRegion H sign j atom ⊆
      atom.domain (W.restrictedEvaluation i) := by
  have hsrc : (W.family.test i).sourceRegion H sign j atom ⊆
      (rs.family.test i).sourceRegion H sign j atom :=
    PacketTest.sourceRegion_mono (W.ownerRegion_subset i) (W.anchor_response i)
      (fun u h => by rwa [W.path i] at h)
  rcases ha with hraw | hbackground | hbackgroundRaw
  · rcases hraw with ⟨α, rfl, hα⟩
    exact hsrc.trans hdom
  · rcases hbackground with ⟨l, rfl⟩
    exact fun z hz => (W.family.test i).admittedRegion_subset_domain _ _ _ _ hz.1
  · rcases hbackgroundRaw with ⟨l, α, rfl, hα⟩
    exact hsrc.trans hdom

end Hilbert16.InversePackets.DatumEstimates.ControlledResponse
