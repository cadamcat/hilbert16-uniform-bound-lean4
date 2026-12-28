import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveRegime
import Hilbert16.CleanRoom.MoveSamples
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
/-! # Passive and affine moves along the whole anchor sequence -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}

namespace Move

/-- A passive extension keeps the whole anchor sequence: the new points
are the anchors with the converging passive values appended.
Source: `04-calculus.tex:95–109,1121–1133`, `05-elimination.tex:254–262`. -/
theorem passive_samples (B : PacketRegimeWitness (Y 0).core) {q : ℕ} (r : Space q)
    (u : ℕ → Space q) (hu : Tendsto u atTop (𝓝 r))
    (ok : ((Move.passive c r u hu).calculate Y).isSome) :
    RegimeAt ((Move.passive c r u hu).slots Y ok 0).core
      ((Move.passive c r u hu).sample K B.point) := by
  refine regime_at_hits _ Y ok B _ ?_ ?_
  · intro a
    exact passiveInputProjection_insert _ _ _ _ _
  · apply tendsto_pi_nhds.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [sample, passiveInputInsert, Fin.append_left] using
        tendsto_pi_nhds.mp B.ordinary_converges j
    · simpa only [sample, passiveInputInsert, Fin.append_left, Fin.append_right] using
        tendsto_pi_nhds.mp hu j

end Move

namespace StageHistory

variable (H : StageHistory source Y B)

/-- With the ordinary-change closure on the chart, a passive extension
is an actual history step along all anchors. -/
theorem passive_step (changes : H.OrdinaryChanges) {q : ℕ} (r : Space q) (u : ℕ → Space q)
    (hu : Tendsto u atTop (𝓝 r)) :
    ∃ (ok : ((Move.passive c r u hu).calculate Y).isSome),
      RegimeAt ((Move.passive c r u hu).slots Y ok 0).core
        ((Move.passive c r u hu).sample K B.point) := by
  obtain ⟨ok, _⟩ := changes (Move.passive c r u hu)
  exact ⟨ok, Move.passive_samples B r u hu ok⟩

/-- With the ordinary-change closure on the chart, an affine change is an
actual history step along all anchors. -/
theorem affine_step (changes : H.OrdinaryChanges) (c' : Space N) (L : Space N ≃L[ℝ] Space N) :
    ∃ (ok : ((Move.affine c c' L).calculate Y).isSome),
      RegimeAt ((Move.affine c c' L).slots Y ok 0).core
        ((Move.affine c c' L).sample K B.point) := by
  obtain ⟨ok, _⟩ := changes (Move.affine c c' L)
  exact ⟨ok, Move.affine_samples B L ok⟩

end StageHistory

#print axioms Move.passive_samples
#print axioms StageHistory.passive_step
#print axioms StageHistory.affine_step

end Hilbert16.CleanRoom
