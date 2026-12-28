import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
/-! # Cutoff replies in a smaller ordinary window

A prepared scalar answer is evaluated at a new ordinary room using the
same list occurrence, request items and reserved cut.
Source: 03-separation.tex:91–112,142–147;
04-calculus.tex:34–77,223–241,407–429,795–817.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Cleanup

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {growth : Fin v → PacketRequest m n k b → ℝ}

/-- The new room only restricts the access to this answer. Its reserve
and the precision of its cutoff terms come from the same occurrence. -/
theorem PreparedListAnswers.exists_reboxedScalar_cutoffs (S : PreparedListAnswers V L growth)
    (shape : ∀ i R Q, R.SameGrowthShape Q → growth i R = growth i Q)
    (e : Fin v) (a : (S.scalar shape (X := V.carrier) rfl e).Answer) (O : OrdinaryRoom n b)
    (small : O.smaller ⊆ ((S.scalar shape (X := V.carrier) rfl e).working a).ordinary.smaller)
    (large : O.larger ⊆ ((S.scalar shape (X := V.carrier) rfl e).working a).ordinary.larger) :
    let P := S.scalar shape (X := V.carrier) rfl e
    ∃ next : P.Answer, P.working next = (P.working a).withRoom O ∧
      P.reserve next = P.reserve a ∧ ∀ angle, P.PreciseAtWithCutoffs next angle 0 0 := by
  let P := S.scalar shape (X := V.carrier) rfl e
  let next : P.Answer := ⟨⟨a.val.1, O⟩, a.property.1,
    small.trans a.property.2.1, large.trans a.property.2.2⟩
  exact ⟨next, rfl, rfl, S.scalar_cutoffs shape e next⟩

#print axioms PreparedListAnswers.exists_reboxedScalar_cutoffs

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
