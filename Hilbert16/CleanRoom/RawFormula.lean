import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawInvariant
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # Formulae on the full retained list, including raw graph pullbacks -/

set_option autoImplicit false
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

def value (_ : RawStack source Y B) (f : PacketFormula (d+1) l M K) :=
  f.value Y

include H in
theorem laws (i : Fin (d+1)) : ComplexDatumLaw (Y i).core := H.ready.1.complex i

theorem packet_result (f : PacketFormula (d+1) l M K) {Q : RealPacketField Tag G l c}
    (ok : H.packet f = some Q) :
    Result (fun i => (Y i).core) B (H.value f) Q :=
  H.result f ok

/-- Only the result of the operation must be positive for
the ordinary limit. Inputs of negative order remain available.
Source: `04-calculus.tex:197–205,561–586,1068–1105`. -/
theorem formula_limit (f : PacketFormula (d+1) l M K) (ok : (H.packet f).isSome)
    (pos : ((H.packet f).get ok).Positive) :
    Nonempty (OrdinaryPacketLimit ((H.packet f).get ok)) :=
  limit_of_positive _ (H.packet_result _ (Option.some_get ok).symm).complex pos

#print axioms packet_result
#print axioms formula_limit

end Hilbert16.CleanRoom.RawStack
