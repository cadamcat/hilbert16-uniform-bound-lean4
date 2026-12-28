import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Exact planned cuts in the fitted ordinary room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {R : PacketRequest m n k b}

/-- Keep the same selected list answer while using a smaller fitted
ordinary room. The reserve and the whole plan are carried by the
original cuts, including the background truncations. Source:
`03-separation.tex:91–112`; `04-calculus.tex:42–77,223–241,280–304`. -/
theorem PreparedListAnswers.scalar_plan_onRoom (S : PreparedListAnswers V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (a : (S.scalar shape (X := V.carrier) rfl e).Answer) (O : OrdinaryRoom n b)
    (small : O.smaller ⊆ ((S.scalar shape (X := V.carrier) rfl e).working a).ordinary.smaller)
    (large : O.larger ⊆ ((S.scalar shape (X := V.carrier) rfl e).working a).ordinary.larger)
    (paid : PaysFiniteRequest R ((S.scalar shape (X := V.carrier) rfl e).working a)) :
    let P := S.scalar shape (X := V.carrier) rfl e
    let W := P.working a
    let fit := refines_requestWithRoom W.refines_refl W.ordinary O small large
    let plan : PlannedPacketRequest (L e).core R :=
      { (P.cuts a).plan paid with
        working := W.withRoom O
        refines := paid.refines.trans fit }
    ∃ (a' : P.Answer) (paid' : PaysFiniteRequest R (P.working a')),
      a'.val.1 = a.val.1 ∧ P.reserve a' = P.reserve a ∧ (P.cuts a').plan paid' = plan := by
  rcases a with ⟨⟨a, originalRoom⟩, on, originalSmall, originalLarge⟩
  let P := S.scalar shape (X := V.carrier) rfl e
  let first : P.Answer := ⟨(a, originalRoom), on, originalSmall, originalLarge⟩
  let fitted : P.Answer := ⟨(a, O), on, small.trans originalSmall, large.trans originalLarge⟩
  let W := P.working first
  let fit := refines_requestWithRoom W.refines_refl W.ordinary O small large
  let newPaid : PaysFiniteRequest R (P.working fitted) :=
    ⟨paid.refines.trans fit, paid.buffers, paid.safe, paid.collar⟩
  exact ⟨fitted, newPaid, rfl, rfl, rfl⟩

#print axioms PreparedListAnswers.scalar_plan_onRoom

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
