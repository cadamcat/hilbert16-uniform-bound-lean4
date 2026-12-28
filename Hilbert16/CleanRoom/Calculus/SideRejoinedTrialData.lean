import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringRejoinAfter
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedTrials
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.GoodPhase
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- A selected rejoining with the side functions of the original tests. -/
structure SideRejoinedTrialData (A : ControlledPacketTests F b R ι)
    extends RejoinedTrialData A where
  same_side : ∀ i sign j, ((geometry i).room sign j).side = ((A.test i).geometry.room sign j).side

namespace SideRejoinedTrialData

def unchanged (A : ControlledPacketTests F b R ι) : SideRejoinedTrialData A where
  geometry i := (A.test i).geometry
  anchor i := (A.test i).workingAnchor
  later _ := le_rfl
  start i := (A.test i).geometry_backstep
  order _ := le_rfl
  weight _ := rfl
  angles i := (A.test i).join_epsilon_guard
  inside _ _ _ := fun _ h => h
  same_side _ _ _ := rfl
  determination _ := rfl
  power _ := rfl
  polylog := A.polylog_bound
  buffer _ := rfl
  constant := A.commonBound
  constant_le := A.geometry_bound
  modulus := A.geometry_error
  errors := A.geometry_error_bound

variable {A : ControlledPacketTests F b R ι} (D : SideRejoinedTrialData A)

abbrev family : ControlledPacketTests F b R ι := D.toRejoinedTrialData.family

end SideRejoinedTrialData

/-- Rejoin a family at cuts strictly past the preparation columns. -/
theorem exists_sideRejoined_trials_at_cuts (A : ControlledPacketTests F b R ι) (angular : A.InAngularRooms)
    (p : Fin m) {ε : ℝ} (ε0 : 0 < ε) (angleSmall : ∀ i, 4 * ε ≤ (A.test i).geometry.epsilon p)
    (s S : ι → ℝ) (start : ∀ i, (A.test i).geometry.commonStart ≤ s i) (cut : ∀ i, s i < S i)
    (error : ∀ i u, s i < u → (A.test i).geometry.error.value u ≤ 1 / 100)
    (fast : ∀ i u, s i < u → 2 ≤ (A.test i).path.rate p u ∧
      4 * (A.test i).geometry.epsilon p ≤ (A.test i).path.rate p u)
    (side : ∀ i sign u, s i < u →
      (A.test i).path.rate p u * Real.cos (signedPhase (A.test i).geometry sign p p u (((A.test i).geometry.room sign p).side u)) ≤ ε / 4)
    (bufferSmall : ∀ i sign u, s i < u → ((A.test i).geometry.room sign p).sideWidth u ≤
      ε / (8 * ((A.test i).path.rate p u) ^ 2)) :
    ∃ D : SideRejoinedTrialData A, D.family.InAngularRooms ∧
      ∀ i, (D.geometry i).commonStart = S i ∧ (D.geometry i).epsilon p = ε ∧
        ∀ sign u, S i < u →
          ((D.geometry i).room sign p).collarWidth u = ε / (4 * ((A.test i).path.rate p u) ^ 2) := by
  obtain ⟨D, rooms, sides, _, _, _, collar⟩ := exists_rejoined_trials_from A angular p ε0 angleSmall s S start
    (fun i => (cut i).le) (fun i => Or.inl (cut i)) error fast side bufferSmall
  exact ⟨⟨D, sides⟩, rooms, collar⟩

#print axioms exists_sideRejoined_trials_at_cuts

end Hilbert16.CleanRoom
