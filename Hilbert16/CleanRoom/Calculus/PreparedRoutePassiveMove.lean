import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.CleanRoom.PassivePull
/-! # The prepared passive extension on the original anchor sequence -/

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

end Hilbert16.CleanRoom.Move
