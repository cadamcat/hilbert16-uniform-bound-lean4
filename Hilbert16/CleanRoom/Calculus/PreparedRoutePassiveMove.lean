import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteExactMoves
import Hilbert16.CleanRoom.Calculus.PreparedRouteMove
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PassiveListCore
import Hilbert16.CleanRoom.PassivePull
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OrdinaryPacketPackages.Passive.Core
/-! # The prepared passive extension on the original anchor sequence -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Move

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OrdinaryPacketPackages Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {Tag : Type} {m n k d q : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d+1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {r : Space q} {u : ℕ → Space q}
variable {laterOld : PacketRequest m n k b → PacketRequest m n k b → Prop}

private theorem passive_samples_prepared (conv : Tendsto u atTop (𝓝 r)) :
    RegimeAt (passiveCore (Y 0) q r) ((Move.passive b r u conv).sample k B.point) := by
  let s := (Move.passive b r u conv).sample k B.point
  let project := passiveInputProjection (𝕜 := ℝ) n q k
  have hits (a : ℕ) : project (s a) = B.point a := passiveInputProjection_insert _ _ _ _ _
  have inputRoom (a : ℕ) : project (s a) ∈ (Y 0).core.realDomain := (hits a).symm ▸ B.admissible a
  have points (a : ℕ) :
      (⟨project (s a), inputRoom a⟩ : {x : Space (n+k) // x ∈ (Y 0).core.realDomain}) =
        ⟨B.point a, B.admissible a⟩ := Subtype.ext (hits a)
  have room (a : ℕ) : s a ∈ (passiveCore (Y 0) q r).realDomain := inputRoom a
  refine ⟨⟨s, room, ?_, B.flag, B.flag_saturated, ?_, ?_⟩, rfl⟩
  · apply tendsto_pi_nhds.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [s, Move.sample, passiveInputInsert, Fin.append_left] using
        tendsto_pi_nhds.mp B.ordinary_converges j
    · simpa only [s, Move.sample, passiveInputInsert, Fin.append_left, Fin.append_right] using
        tendsto_pi_nhds.mp conv j
  · intro a i
    have same := congrArg (fun x : {x : Space (n+k) // x ∈ (Y 0).core.realDomain} =>
      ((Y 0).core.realLogarithm x.val x.property i).value.re) (points a)
    change B.flag.scale a i = Real.exp ((passiveRepresentativeAt
      ((Y 0).core.realLogarithm (project (s a)) (inputRoom a) i)).value.re)
    rw [passiveRepresentativeAt_value, same]
    exact B.flag_scale a i
  · intro a i
    have same := congrArg (fun x : {x : Space (n+k) // x ∈ (Y 0).core.realDomain} =>
      ((Y 0).core.realBackground x.val x.property i).value.re) (points a)
    change B.flag.background a i = (passiveRepresentativeAt
      ((Y 0).core.realBackground (project (s a)) (inputRoom a) i)).value.re
    rw [passiveRepresentativeAt_value, same]
    exact B.flag_background a i

/-- The selected passive list record realizes a prepared ordinary
extension on the original anchors with the chosen convergent passive
coordinates inserted.
Source: `04-calculus.tex:95–109,223–241,1121–1133`; `05-elimination.tex:254–262`. -/
def PreparedMove.passive_of_record (conv : Tendsto u atTop (𝓝 r)) (ready : PreparedRawReady laterOld Y)
    {laterNew : PacketRequest m (n+q) k (Fin.append b r) → PacketRequest m (n+q) k (Fin.append b r) → Prop}
    (record : PreparedRecorded laterNew (passiveCore (Y 0) q r) (fun i => passiveCore (Y i) q r)) :
    PreparedMove laterNew (.passive b r u conv) Y B where
  cores := fun i => passiveCore (Y i) q r
  prepared := record
  compatible := by
    intro i
    have domain : (passiveCore (Y i) q r).realDomain = (passiveCore (Y 0) q r).realDomain :=
      congrArg (fun D => passiveInputProjection (𝕜 := ℝ) n q k ⁻¹' D) (ready.2.2.2 i)
    have compat := ready.2.2.1 i
    refine ⟨?_, ?_, ?_, ?_, domain.subset,
      fun R => ⟨R, R.refines_refl, fun X => Eventually.of_forall fun a => ?_⟩⟩
    · exact congrArg (fun g => fun j => passiveAtlas r (g j)) compat.backgroundAtlas
    · exact congrArg (fun g => fun sign j l => passivePull n q k (g sign j l)) compat.background
    · exact congrArg (fun g => fun sign j l => passivePull n q k (g sign j l)) compat.logarithm
    · exact congrArg (fun g => g ∘ passiveInputProjection (𝕜 := ℝ) n q k) compat.lift
    · exact domain.symm ▸ X.point_admissible a
  domains i := congrArg (fun D => passiveInputProjection (𝕜 := ℝ) n q k ⁻¹' D) (ready.2.2.2 i)
  pulled i := Move.passive_pull r u conv (Y i) (ready.1.complex i)
  clock := id
  strict := strictMono_id
  along := passive_samples_prepared conv

#print axioms PreparedMove.passive_of_record

end Hilbert16.CleanRoom.Move
