import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # The common forward interval of a selected frame -/

namespace Hilbert16.Blueprint

/-- At one finite request, the selected response may raise the working
anchor. After common numerical rate and gap comparisons, every point
on the prescribed seed interval is still on the interval used by the
response. The comparisons are chosen before the member and the time.
Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77. -/
def FlagPacketResponse.CoversSeedWindow {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (N : FlagPacketResponse A seed) : Prop :=
  ∃ H : RateThreshold m,
    (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
    ∀ i u, (A.test i).InWindow H u →
      (N.family.test i).workingAnchor - R.backstep ≤ u

end Hilbert16.Blueprint
