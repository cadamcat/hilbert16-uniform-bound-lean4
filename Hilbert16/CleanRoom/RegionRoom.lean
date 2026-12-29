import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.SolveRoom
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.SolveAnchor
/-! # Rooms about the anchors through single steps

The cut power balls about the anchors lie in the room of a chart. A
store keeps this, since its restriction contains every old room point
near the base whose free inputs are near those of the anchors. A move
keeps it, since its room is read through its affine input map. A regular
solve keeps it, since its room contains the erased point of every old
room point near the anchors. Only the radius shrinks, by a fixed factor.
Source: `04-calculus.tex:223–241,998–1105`, `05-elimination.tex:96–98,495–506`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A free input moves no more than the point. -/
theorem abs_free_le {n k : ℕ} (x y : Space (n + k)) (i : Fin k) :
    |x (Fin.natAdd n i) - y (Fin.natAdd n i)| ≤ dist x y := by
  rw [← Real.dist_eq]
  exact dist_le_pi_dist x y _

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace StageHistory

section plain

variable {b : Space n} {Y : Fin (d + 1) → RealPacketField Tag F n b}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

end plain

section solve

variable {q : ℕ} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

end solve

end StageHistory

end Hilbert16.CleanRoom
