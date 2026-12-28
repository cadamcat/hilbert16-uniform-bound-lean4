import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.RetestHistories
import Hilbert16.CleanRoom.RetestRooms
/-! # The primitive retest on one refined datum

The refined packet satisfies the forward laws on its own datum, and the
inserted nodes contribute identity transitions. The retained terminal
germs are compared by `Terminal` on the whole signed array. Reads at an
intermediate band and the choice of a cutoff belong to the refined packet
alone. Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:1038–1051`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {T : Type} {m M N L : ℕ} {F' : FlagSignature M L} {b' : Space N}
  {K : PacketCore T F' N b'}

/-- Every unused transition of the selected histories and of the planned
replies is an identity transition. The selected histories start at the
prescribed real anchors, `04-calculus.tex:46–77,1121–1125`. The identity
transitions at unused new nodes are asked in `04-calculus.tex:1109–1113,1133–1136`
and `05-elimination.tex:1044–1048`. -/
def RetestSelection (node : Fin m ↪o Fin M) (B : PacketRegimeWitness K)
    (D : PacketData K) : Prop :=
  ∃ selected : ∀ R, RetestAnchorFamily D B R,
    (∀ h, SelectedRetestHistory selected h → Unused node ((D.availability.state h).evaluation ())) ∧
    ∀ R (ι : Type) (A : ControlledPacketTests F' b' (D.plan R).working ι)
      (covers : A.Covers (D.plan R).comparisons) (rooms : D.familyRooms R ι A)
      (seed : ∀ i, PacketFlagEvaluation K (A.test i)) (i : ι),
      Unused node ((D.planned_response R ι A covers rooms seed).evaluation i)

/-- The refined flag has the primitive assumption anew, on the datum whose
unused transitions are identities. Source: `04-calculus.tex:46–77,95–122,1109–1113`. -/
def MatchedRooms (node : Fin m ↪o Fin M) (B : PacketRegimeWitness K) : Prop :=
  ∃ D : PacketData K, UniformDatumOn D ∧ RetestSelection node B D

theorem MatchedRooms.uniform {node : Fin m ↪o Fin M}
    {B : PacketRegimeWitness K} (h : MatchedRooms node B) : UniformDatumLaw K :=
  ⟨h.choose, h.choose_spec.1⟩

#print axioms MatchedRooms.uniform
#print axioms RetestSelection

end Hilbert16.CleanRoom.Refinement
