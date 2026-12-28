import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringReadyWindows
import Hilbert16.CleanRoom.Calculus.EnteringRejoinReady
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringServedTrials
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.SideRejoinedTrialData
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.GoodPhase
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁} {W : PacketRequest m n k b}
  {ι κ : Type} {A : ControlledPacketTests F b₁ R ι}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
  {near : Set (ComplexSpace n)} {order : ℕ} {X : FrameTrials C near order A}
  {pick : κ → ι}

/-- Rejoin a family at a prescribed reserve before each complex
column. The angular geometry is built only after a common numerical gate. -/
theorem exists_sideRejoin_at_columns (actual : ControlledPacketTests F b W κ) (angular : actual.InAngularRooms)
    (rates : CommonFar actual actual.threshold) (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts actual)
    (point : κ → ℝ) (p : Fin m) {ε span : ℝ} (ε0 : 0 < ε) (span0 : 0 ≤ span)
    (angle : ∀ i, 4 * ε ≤ (actual.test i).geometry.epsilon p) :
    ∃ gate : RateThreshold m, CommonFar actual gate ∧
      ∀ (ν : Type) (index : ν → κ),
        (∀ i, (actual.test (index i)).geometry.commonStart + span + 5 < point (index i) ∧
          gate.Ready (actual.test (index i)).path (point (index i))) →
        ∃ D : SideRejoinedTrialData (actual.reindex index), D.family.InAngularRooms ∧
          ∀ i, (D.geometry i).commonStart = point (index i) - span ∧
            (D.geometry i).epsilon p = ε ∧
            ∀ sign t, (D.geometry i).commonStart < t →
              ((D.geometry i).room sign p).collarWidth t = ε / (4 * ((actual.test (index i)).path.rate p t) ^ 2) := by
  obtain ⟨prepareGate, commonPrepare, U, prepare⟩ := controlledFamily_rejoin_ready actual angular rates p ε0
  obtain ⟨clock, commonClock, readClock⟩ := exists_commonFar_clock actual U
  let both : RateThreshold m := ⟨prepareGate.comparisons ++ clock.comparisons⟩
  obtain ⟨gate, commonGate, live⟩ := controlledFamily_ready_entering_window actual shape floor
    (show 0 ≤ span + 2 by positivity) (H := both) (commonPrepare.append commonClock)
  refine ⟨gate, commonGate, fun ν index paid => ?_⟩
  let pre (i : ν) := point (index i) - (span + 2)
  let start (i : ν) := point (index i) - span
  have past (i : ν) : (actual.test (index i)).geometry.commonStart < pre i := by
    dsimp only [pre]
    linarith [(paid i).1]
  have data (i : ν) : U ≤ pre i ∧ prepareGate.Ready (actual.test (index i)).path (pre i) := by
    have reserve : (actual.test (index i)).geometry.commonStart + (span + 2) + 3 < point (index i) := by
      linarith [(paid i).1]
    have bothReady := live (index i) (point (index i)) reserve (paid i).2 (pre i) le_rfl
    obtain ⟨good, late⟩ := (RateThreshold.ready_append prepareGate clock).mp bothReady
    exact ⟨readClock (index i) (pre i) ((actual.test (index i)).geometry_backstep.symm.trans_lt (past i)) late, good⟩
  have payAt (i : ν) (t : ℝ) (later : pre i < t) :=
    prepare (index i) (pre i) (past i) (data i).1 (data i).2 t later.le
  have selected : (actual.reindex index).InAngularRooms := by
    obtain ⟨params, side, rooms⟩ := angular
    exact ⟨params, side, fun i => rooms (index i)⟩
  obtain ⟨D, rooms, found⟩ := exists_sideRejoined_trials_at_cuts (actual.reindex index) selected p ε0
    (fun i => angle (index i)) pre start (fun i => (past i).le)
    (fun i => by dsimp only [pre, start]; linarith)
    (fun i t ht => (payAt i t ht).1) (fun i t ht => (payAt i t ht).2.1)
    (fun i sign t ht => (payAt i t ht).2.2.1 sign) (fun i sign t ht => (payAt i t ht).2.2.2 sign)
  exact ⟨D, rooms, fun i => ⟨(found i).1, (found i).2.1, fun sign t ht =>
    (found i).2.2 sign t ((found i).1.symm.trans_lt ht)⟩⟩

#print axioms exists_sideRejoin_at_columns

end Hilbert16.CleanRoom
