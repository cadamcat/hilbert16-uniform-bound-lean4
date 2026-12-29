import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.EliminationBounds.TaylorAtoms
/-! # Serving the actual formula stores on one chart -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ k₀ n₀ m n k q d s : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {u : Space q} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {later : LaterWordsFamily} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}

private theorem atOwnPower {l : ℕ} {c : Space l} {C : PacketCore Tag F l c} (V : ServedChart C) :
    V.atPower V.power V.room le_rfl = V := by
  cases V
  rfl

private theorem restrict_atPower_twice {l : ℕ} {c : Space l}
    {C D E E' : PacketCore Tag F l c} (V : ServedChart C)
    (h : PacketRestriction C D) (j : PacketRestriction D E) (j' : PacketRestriction C E')
    (same : E = E') {p r : ℝ} (pl : 2 < p) (pu : p ≤ V.power)
    (rl : 2 < r) (ru : r ≤ p) :
    HEq ((((V.restrict h).atPower p pl pu).restrict j).atPower r rl ru)
      ((V.restrict j').atPower r rl (ru.trans pu)) := by
  subst same
  rfl

end Hilbert16.CleanRoom.Route
