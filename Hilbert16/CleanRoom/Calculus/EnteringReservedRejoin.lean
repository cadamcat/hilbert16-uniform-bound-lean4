import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringSideWindowReads
import Hilbert16.CleanRoom.Calculus.EnteringWindowReads
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.RejoinedTrialReadingCut
import Hilbert16.CleanRoom.Calculus.SideRejoinedTrialData
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Rejoining a paired trial before its reading cut

Select the old angle on the longer interval. The prescribed shorter
read keeps the rejoined collar and the exact paired inputs.
Source: `03-separation.tex:91–124,149–172`; `04-calculus.tex:34–77,101–127`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {C : PacketCore Tag F (n + q) (Fin.append b u)} {R : PacketRequest m n k b}
  {W : PacketRequest m (n + q) k (Fin.append b u)}
  {ι : Type} {A : ControlledPacketTests F b R ι}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace (n + q))}
  {order : ℕ} {X : WindowFrameTrials C near order A}
  {reserve : ℝ} {reserve0 : 0 ≤ reserve}

local notation "Long" => W.withBackstep (W.backstep + reserve) (le_add_of_nonneg_right reserve0)

/-- At the ready paired columns, serve a rejoin at the longer cut.
The short serving uses the identical ordinary test and the rejoined
geometry at the requested reading cut. -/
theorem WindowFrameServing.exists_entering_rejoin_atReadingCut
    (S : WindowFrameServing C mark power Long X) (fit : W.Refines Long)
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts S.actual) (p : Fin m)
    {ε span : ℝ} (ε0 : 0 < ε) (span0 : 0 < span) (angle : 4 * ε ≤ W.maximumJoinEpsilon p) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ (ν : Type) (index : ν → ι),
        (∀ i, (S.actual.test (index i)).geometry.commonStart + (span + reserve) + 5 < (X.point (index i)).re ∧
          gate.Ready (A.test (index i)).path (X.point (index i)).re) →
        ∃ (old : SideRejoinedTrialData (S.rateGapOnly.actual.reindex index))
          (read : SideRejoinedTrialData ((S.rateGapOnly.actual.reindex index).weaken fit rfl)),
          old.family.InAngularRooms ∧ read.family.InAngularRooms ∧
          read.family = old.family.weaken fit rfl ∧
          ∀ i, (old.geometry i).commonStart = (X.point (index i)).re - (span + reserve) ∧
            (read.geometry i).commonStart = (X.point (index i)).re - span ∧
            (read.geometry i).epsilon p = ε ∧
            ∀ sign t, (read.geometry i).commonStart < t →
              ((read.geometry i).room sign p).collarWidth t = ε / (4 * ((S.actual.test (index i)).path.rate p t) ^ 2) := by
  obtain ⟨gate, common, rejoin⟩ :=
    S.exists_entering_sideRejoin shape floor p ε0 (show 0 ≤ span + reserve by linarith) angle
  refine ⟨gate, common, fun ν index paid => ?_⟩
  obtain ⟨old, angular, data⟩ := rejoin ν index paid
  let read := old.readingCut (reserve0 := reserve0) fit
  refine ⟨old, read, angular, old.toRejoinedTrialData.readingCut_angular (reserve0 := reserve0) fit angular, old.toRejoinedTrialData.readingCut_family (reserve0 := reserve0) fit, fun i => ?_⟩
  have commonStart : (read.geometry i).commonStart = (X.point (index i)).re - span := by
    change old.anchor i - W.backstep = _
    have anchor := old.start i
    change (old.geometry i).commonStart = old.anchor i - (W.backstep + reserve) at anchor
    rw [(data i).1] at anchor
    linarith
  refine ⟨(data i).1, commonStart, (data i).2.1, fun sign t past => ?_⟩
  have later : (X.point (index i)).re - span < t := commonStart ▸ past
  exact (data i).2.2 sign t (by rw [(data i).1]; linarith)

#print axioms WindowFrameServing.exists_entering_rejoin_atReadingCut

end Hilbert16.CleanRoom
