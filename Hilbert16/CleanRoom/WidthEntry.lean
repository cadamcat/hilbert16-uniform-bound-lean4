import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationRead
import Hilbert16.CleanRoom.ExecutedStore
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreshTypes
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.NormalizationStep
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StrictWidthStep
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.CleanRoom.WrittenSlot
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The transverse equation in the list of limiting germs

Immediately before the solve the last slot has the transverse
coordinate itself as coefficient of exponent zero. In particular
the number of stores before the width does not enter the tuple.
Source: `05-elimination.tex:233–239,345–352,970–978`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k a l d M K power : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}
  {c : Space l} {u : Space 1}

def GermTuple.transverse (c : Space l) (u : Space 1) : GermTuple :=
  let center := Fin.append (Fin.append c u) (0 : Space 1)
  ⟨l + 2, center, 1, fun _ _ => realCoefficientGerm (fun x => x (Fin.last (l + 1)))
    ((ContinuousLinearMap.proj (Fin.last (l + 1)) : Space (l + 2) →L[ℝ] ℝ).analyticAt center)⟩

set_option maxHeartbeats 1800000 in
theorem Endpoint.width_entry (pos : 0 < power) (strict : (E.atStep a).lastStrict)
    (dim : (E.atStep a).n = l + 2)
    (base : HEq (E.atStep a).b (Fin.append (Fin.append c u) (0 : Space 1)))
    (read : E.instructions[a]? = some (.absorb (Replacement.widthEquation d l M K power)))
    (solve : E.instructions[a + 1]? =
      some (.solve (Fin.append c u) (0 : Space 1) (fun _ => Fin.last (d + 1)))) :
    E.equationAt (a + 1) = some (GermTuple.transverse c u) := by
  obtain ⟨Tag, m', k', d', G, Y, B, H, same⟩ := (E.atStep a).present dim base
  have typ := E.each_write _ _ read (d + 1) rfl
  rw [same] at typ strict
  obtain ⟨_, _, f, eq, _⟩ := typ
  obtain ⟨size, _, flags, free, _⟩ := Instruction.absorb.inj eq
  change M = m' at flags
  change K = k' at free
  change d + 1 = d' + 1 at size
  obtain rfl := Nat.succ.inj size
  subst M K
  let g := Replacement.widthEquation d l m' k' power
  have exec := E.each_store _ _ read
  rw [same] at exec
  obtain ⟨adm, ok, positive, can, next⟩ := exec g rfl
  let Z := H.absorb g adm ok positive can
  have coeff := Replacement.widthEquation_coefficient Y B power pos strict (Option.some_get ok).symm
  have actual : E.equationAt (a + 1) =
      some (GermTuple.read (fun _ : Fin 1 => Z.endpoint.slots (Fin.last (d + 1)))) :=
    Endpoint.read_solve (U := Z.endpoint) (idx := fun _ => Fin.last (d + 1)) solve next.symm
  rw [actual]
  apply congrArg some
  let center := Fin.append (Fin.append c u) (0 : Space 1)
  apply congrArg (GermTuple.mk (l + 2) center 1)
  exact funext fun _ => funext fun side =>
    (congrArg (fun z => (z side).coeff 0) (H.appended_array g adm ok positive can)).trans (coeff side)

#print axioms Endpoint.width_entry

end Hilbert16.CleanRoom
