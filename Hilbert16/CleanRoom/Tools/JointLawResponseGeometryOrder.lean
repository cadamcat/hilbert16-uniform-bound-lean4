import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.CleanRoom.Tools.JointLawRetainedRoomEvaluation
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedStateContinueRetained
/-! # The original jet order on narrower response rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open private AngularGeometry.enlargeConstant from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedStateContinueRetained

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R W : PacketRequest m n k b}

/-- Put the earlier jet order on smaller rooms with the same independent
free functions and real references. The angular determinations and
contours of the smaller rooms stay fixed.
Source: 02-flags.tex:581–630,636–697; 03-separation.tex:91–112,142–147. -/
def AngularGeometry.withSourceOrder {P Q : FreePath F} (old : AngularGeometry P) (new : AngularGeometry Q)
    (free : P.freeLog = Q.freeLog) (refs : P.referenceLog = Q.referenceLog)
    (later : old.commonStart ≤ new.commonStart)
    (inside : ∀ sign j, (new.room sign j).domain ⊆ (old.room sign j).domain)
    (M : ℝ) (left : old.constant ≤ M) (right : new.constant ≤ M) : AngularGeometry Q := by
  let G := AngularGeometry.enlargeConstant old M left
  let H := AngularGeometry.enlargeConstant new M right
  have rates : P.rate = Q.rate := by
    unfold FreePath.rate
    rw [refs]
  have past (sign : Bool) (j : Fin m) (u : ℝ) (held : (H.room sign j).start < u) :
      (G.room sign j).start < u := by
    change (new.room sign j).start < u at held
    change (old.room sign j).start < u
    rw [old.common_start, new.common_start] at *
    exact later.trans_lt held
  refine { H with
    jetOrder := G.jetOrder
    polylogPower := G.polylogPower
    real_rate_bounds := ?_
    real_gap_bounds := ?_
    reference_jet_bounds := ?_
    gap_jet_bounds := ?_
    free_path_jets := ?_ }
  · intro sign j i u held
    rw [← refs, ← rates]
    exact G.real_rate_bounds sign j i u (past sign j u held)
  · intro sign j i l u held order
    rw [← refs, ← rates]
    exact G.real_gap_bounds sign j i l u (past sign j u held) order
  · intro sign j i r u positive order held
    rw [← refs]
    exact G.reference_jet_bounds sign j i r u positive order (past sign j u held)
  · intro sign j i l r u separation positive order held
    rw [← refs]
    exact G.gap_jet_bounds sign j i l r u separation positive order (past sign j u held)
  · intro sign j l r z band order held
    rw [← free, ← refs]
    exact G.free_path_jets sign j l r z band order (inside sign j held)

#print axioms AngularGeometry.withSourceOrder
end Hilbert16.CleanRoom.JointGrowth
