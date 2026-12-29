import Hilbert16.CleanRoom.OldList
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Calculus.RateFamily
/-! # Formulae on the full retained list, including raw graph pullbacks -/

noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M K l d : ℕ} {G : FlagSignature M K} {c : Space l}
  {Y : Fin (d+1) → RealPacketField Tag G l c} {B : PacketRegimeWitness (Y 0).core}
  (H : RawStack source Y B)

def packet (_ : RawStack source Y B) (f : PacketFormula (d+1) l M K) :=
  f.interpret Y B

end Hilbert16.CleanRoom.RawStack
