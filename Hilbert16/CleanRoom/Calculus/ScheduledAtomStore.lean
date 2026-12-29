import Hilbert16.CleanRoom.Calculus.ScheduledChartAppend
/-! # The actual formed atom on the common scheduled product -/

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

namespace Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.LocalElimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {V : ServedChart (Y 0).core} {order : ℕ}

/-- The selected occurrences in their common frame before a local
operation. The power may have decreased along earlier restrictions. -/
structure ChartOperands (S : ScheduledPreparedState Y B) (V : ServedChart (Y 0).core) (order : ℕ) where
  power : ℝ
  low : 2 < power
  high : power ≤ V.power
  near : ℕ → Set (ComplexSpace n)
  count : ℕ
  members : Fin count → FrameAtom (S.fields 0).core
  index : Fin (S.count + 1) → Fin count
  member_eq : ∀ i, (members (index i)).core = (S.fields i).core
  room : ∀ e, (S.fields 0).core.realDomain ⊆ (members e).core.realDomain
  law : ScheduledPreparedFiniteListLaw ((V.restrict S.context).atPower power low high) near order members

end Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState
