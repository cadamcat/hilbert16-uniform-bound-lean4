import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringServedSideTrials
import Hilbert16.CleanRoom.Calculus.EnteringWindowReads
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.SideRejoinedTrialData
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.RequestRooms.AngularRooms
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.RateFamilyPreparation

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {C : PacketCore Tag F (n + q) (Fin.append b u)} {R : PacketRequest m n k b}
  {W : PacketRequest m (n + q) k (Fin.append b u)}
  {ι : Type} {A : ControlledPacketTests F b R ι}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace (n + q))}
  {order : ℕ} {X : WindowFrameTrials C near order A}

namespace WindowFrameServing

variable (S : WindowFrameServing C mark power W X)

theorem exists_entering_sideRejoin (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts S.actual) (p : Fin m)
    {ε span : ℝ} (ε0 : 0 < ε) (span0 : 0 ≤ span) (angle : 4 * ε ≤ W.maximumJoinEpsilon p) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ (ν : Type) (index : ν → ι),
        (∀ i, (S.actual.test (index i)).geometry.commonStart + span + 5 < (X.point (index i)).re ∧
          gate.Ready (A.test (index i)).path (X.point (index i)).re) →
        ∃ D : SideRejoinedTrialData (S.rateGapOnly.actual.reindex index), D.family.InAngularRooms ∧
          ∀ i, (D.geometry i).commonStart = (X.point (index i)).re - span ∧
            (D.geometry i).epsilon p = ε ∧
            ∀ sign t, (D.geometry i).commonStart < t →
              ((D.geometry i).room sign p).collarWidth t = ε / (4 * ((S.actual.test (index i)).path.rate p t) ^ 2) := by
  let S₀ := S.rateGapOnly
  obtain ⟨gate, common, rejoin⟩ := exists_sideRejoin_at_columns S₀.actual S₀.angular S.rateGapOnly_rates shape floor
    (fun i => (X.point i).re) p ε0 span0 (fun i => by rw [S₀.joins i]; exact angle)
  refine ⟨gate, common, fun ν index paid => rejoin ν index (fun i => ?_)⟩
  exact ⟨(paid i).1, (S₀.ready_iff common (index i)).mpr (paid i).2⟩

end WindowFrameServing

#print axioms WindowFrameServing.exists_entering_sideRejoin

end Hilbert16.CleanRoom
