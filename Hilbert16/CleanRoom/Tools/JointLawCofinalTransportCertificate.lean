import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
/-! # Transport certificates that retain their original source family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Filter

variable {Tag Tag' : Type} {m n n' k k' : ℕ}
  {F : FlagSignature m k} {F' : FlagSignature m k'} {b : Space n} {b' : Space n'}
  {C : PacketCore Tag F n b} {C' : PacketCore Tag' F' n' b'}
  {plan : ∀ R, PlannedPacketRequest C R} {plan' : ∀ R, PlannedPacketRequest C' R}
  {V : PacketAvailability C plan} {V' : PacketAvailability C' plan'}
  (U : UniformForwardAnchorProduction C plan V) (base : V'.History → V.History)
  {rate' : ℝ} {growth : PacketRequest m n' k' b' → ℝ} {R' : PacketRequest m n' k' b'}

/-- A cofinal selection retains its original certified source family.
The history projection is read at the selected source indices, and
the transported evaluations carry the output request's label growth.
Source: 03-separation.tex:91–112,1211–1287,1335–1392;
04-calculus.tex:46–77,223–241,288–304. -/
def UniformForwardAnchorProduction.CofinalTransportCertificate
    (S' : SelectedHistoryFamily V' rate' R') (growth : PacketRequest m n' k' b' → ℝ) : Prop :=
  (∃ (R : PacketRequest m n k b) (S : SelectedHistoryFamily V U.rateConstant R)
      (index : ℕ → ℕ) (cofinal : Tendsto index atTop atTop),
      (S.reindexCofinal index cofinal).ImageAlong base S' ∧ U.certified R S) ∧ S'.LabelGrowth growth

theorem UniformForwardAnchorProduction.TransportCertificate.cofinal
    {S' : SelectedHistoryFamily V' rate' R'} (h : U.TransportCertificate base rate' growth R' S') :
    U.CofinalTransportCertificate base S' growth := by
  obtain ⟨⟨R, S, image, certified⟩, labels⟩ := h
  exact ⟨⟨R, S, id, tendsto_id, image, certified⟩, labels⟩

/-- Retain the source image when a later family keeps the projected
histories and the comparison threshold verbatim.
Source: 03-separation.tex:91–112,142–147,191–204; 04-calculus.tex:46–77,95–122. -/
theorem SelectedHistoryFamily.ImageAlong.of_projected_threshold
    {R : PacketRequest m n k b} {S : SelectedHistoryFamily V U.rateConstant R}
    {S' T' : SelectedHistoryFamily V' rate' R'} (image : S.ImageAlong base S')
    (projected : ∀ i, base (T'.history i) = base (S'.history i)) (threshold : T'.family.threshold = S'.family.threshold) :
    S.ImageAlong base T' := by
  refine ⟨fun i => (projected i).trans (image.1 i), ?_, ?_⟩
  · intro e present
    obtain ⟨f, member, same⟩ := image.2.1 e present
    exact ⟨f, threshold.symm ▸ member, same⟩
  · intro e present
    exact image.2.2 e (threshold ▸ present)

theorem UniformForwardAnchorProduction.TransportCertificate.of_projected_threshold
    {S' T' : SelectedHistoryFamily V' rate' R'} (certificate : U.TransportCertificate base rate' growth R' S')
    (projected : ∀ i, base (T'.history i) = base (S'.history i)) (threshold : T'.family.threshold = S'.family.threshold)
    (labels : T'.LabelGrowth growth) : U.TransportCertificate base rate' growth R' T' := by
  obtain ⟨⟨R, S, image, certified⟩, _⟩ := certificate
  exact ⟨⟨R, S, SelectedHistoryFamily.ImageAlong.of_projected_threshold U base image projected threshold, certified⟩, labels⟩

theorem UniformForwardAnchorProduction.CofinalTransportCertificate.of_projected_threshold
    {S' T' : SelectedHistoryFamily V' rate' R'} (certificate : U.CofinalTransportCertificate base S' growth)
    (projected : ∀ i, base (T'.history i) = base (S'.history i)) (threshold : T'.family.threshold = S'.family.threshold)
    (labels : T'.LabelGrowth growth) : U.CofinalTransportCertificate base T' growth := by
  obtain ⟨⟨R, S, index, cofinal, image, certified⟩, _⟩ := certificate
  exact ⟨⟨R, S, index, cofinal, SelectedHistoryFamily.ImageAlong.of_projected_threshold
    U base image projected threshold, certified⟩, labels⟩

theorem UniformForwardAnchorProduction.CofinalTransportCertificate.reindex
    {S' : SelectedHistoryFamily V' rate' R'} (h : U.CofinalTransportCertificate base S' growth)
    (index : ℕ → ℕ) (cofinal : Tendsto index atTop atTop) :
    U.CofinalTransportCertificate base (S'.reindexCofinal index cofinal) growth := by
  obtain ⟨⟨R, S, outer, outerCofinal, ⟨history, forward, backward⟩, certified⟩, labels⟩ := h
  exact ⟨⟨R, S, outer ∘ index, outerCofinal.comp cofinal, ⟨fun i => history (index i), forward, backward⟩,
    certified⟩, S'.reindexCofinal_labelGrowth index cofinal labels⟩

#print axioms UniformForwardAnchorProduction.TransportCertificate.cofinal
#print axioms UniformForwardAnchorProduction.TransportCertificate.of_projected_threshold
#print axioms UniformForwardAnchorProduction.CofinalTransportCertificate.of_projected_threshold
#print axioms UniformForwardAnchorProduction.CofinalTransportCertificate.reindex

end Hilbert16.Blueprint
