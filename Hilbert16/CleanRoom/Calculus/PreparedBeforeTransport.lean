import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.Blueprint.FlagCalculus.ReindexedTests
import Hilbert16.Blueprint.Pending.ControlledPacketStartRestriction
import Hilbert16.CleanRoom.Calculus.PreparedBefore
/-! # Transport of a prepared interval under restrictions
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:34–77`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι κ : Type}
  {A : ControlledPacketTests F b R ι} {reserve : ℝ}

def PreparedBeforeData.reindex {nonnegative : 0 ≤ reserve} (P : PreparedBeforeData A reserve nonnegative)
    (index : κ → ι) : PreparedBeforeData (A.reindex index) reserve nonnegative where
    reference := P.reference.reindex index
    angular := by
      obtain ⟨p, weight, rooms⟩ := P.angular
      exact ⟨p, weight, fun a => rooms (index a)⟩
    sidePower := fun a => P.sidePower (index a)
    workingAnchor := fun a => P.workingAnchor (index a)
    freeLog := fun a => P.freeLog (index a)
    anchor := fun a => P.anchor (index a)
    marks := fun a => P.marks (index a)
    backgrounds := fun a => P.backgrounds (index a)
    usable := fun a => P.usable (index a)
    retainedJoin := fun a => P.retainedJoin (index a)
    explicit := fun a => P.explicit (index a)
    floor := fun a => P.floor (index a)

end Hilbert16.CleanRoom
