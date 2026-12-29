import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.HistoryComparison
/-! # The piecewise residual of the original comparisons -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- The selected intervals join the real anchor to the current band.
Source: `04-calculus.tex:856–889`. -/
def residualBand {m : ℕ} (band : Fin m) (a : Fin (band.val + 1)) : Fin m :=
  ⟨a.val, a.isLt.trans_le (Nat.succ_le_of_lt band.isLt)⟩

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {origin : RootCertificate P A}
  {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : StageHistory origin Y B}
  {indices : Fin q → Fin (d + 1)} {problem : RealRegularImplicitProblem (n + k) q}
  {branch : RealOrdinaryBranch problem}
  {R : PacketRequest m n k b} {test : PacketTest F n b R}
  {oldDemand : Fin q → PacketRequest m (n + q) k (Fin.append b u)}
  {previousOrder broadOrder N : ℕ} {broadConstant : ℝ} {sign : Bool} {band : Fin m} {z : ℂ}
  {raw : Fin q → LiftedFunction Tag ((n + q) + k)}
  {V : HistoryComparison problem branch test oldDemand
    previousOrder broadOrder N broadConstant sign band z raw}

end Hilbert16.CleanRoom
