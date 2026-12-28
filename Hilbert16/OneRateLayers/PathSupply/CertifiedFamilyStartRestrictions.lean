import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Hilbert16.Blueprint

/-- Certified families admit prescribed later angular starts at the backstep before their moved
working anchors, on the same availability and request.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,93–158. -/
def CertifiedFamilyStartRestrictions
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest Cr R}
    {V : PacketAvailability Cr plan}
    (U : UniformForwardAnchorProduction Cr plan V) : Prop :=
  ∀ (R : PacketRequest m n k b) (S : SelectedHistoryFamily V U.rateConstant R)
    (s anchor : ℕ → ℝ),
    U.certified R S →
    (∀ i, (S.family.test i).geometry.commonStart ≤ s i) →
    (∀ i, (S.family.test i).workingAnchor ≤ anchor i) →
    (∀ i, s i = anchor i - R.backstep) →
    ∃ S' : SelectedHistoryFamily V U.rateConstant R,
      U.certified R S' ∧
      (∀ i, PacketTestStartRestriction (S.family.test i) (S'.family.test i)
        (s i) (anchor i)) ∧
      (∀ i, (S'.evaluation i).lift = (S.evaluation i).lift) ∧
      S'.family.threshold = S.family.threshold

end Hilbert16.OneRateLayers.PathSupply

