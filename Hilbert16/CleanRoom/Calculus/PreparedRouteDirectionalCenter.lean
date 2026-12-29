import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.CleanRoom.Direction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.BranchLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalFromReading
import Hilbert16.EliminationBounds.TaylorAtoms
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterVisibility
import Hilbert16.CleanRoom.Calculus.PreparedRouteExactEquations
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalJetLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteDerivativeCoordinate
import Hilbert16.CleanRoom.RegularSlot
/-! # The prepared directional center and its visible sum -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {u : Space 1} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {later : LaterWordsFamily} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}

theorem center_sum_wellFormed (i : Fin (d + 1)) (z : Fin (n + 1)) (p l q : ℕ) :
    Stage.wellFormed Y B ((PacketFormula.base i).centerSum z p l q) := by
  induction q with
  | zero => trivial
  | succ q ih =>
    exact ⟨ih, admissible_pow _ (derivative_power_wellFormed i z q) _⟩

end Hilbert16.CleanRoom.Route
