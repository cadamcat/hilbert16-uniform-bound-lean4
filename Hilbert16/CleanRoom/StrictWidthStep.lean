import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AffinePosition
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExecutedStore
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.NormalizationStep
import Hilbert16.CleanRoom.PassivePosition
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.CleanRoom.WidthFormation
import Hilbert16.CleanRoom.WidthSlots
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The width at the independent transverse equation

Read the store on the actual prefix, then follow that slot
through the insertion of the thickness parameter and the
permutation of the two last inputs. Both changes preserve
the vanishing coefficients of the strict width.
Source: `05-elimination.tex:233–239,254–262,345–352,970–978`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k a l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}

def lastStrict (E : Endpoint source) := PacketFormula.StrictArray (E.slots (Fin.last E.d))

theorem stored_width_strict (w : StageWidth (E.atStep a)) (reg : w.Regular (E.atStep a))
    (store : E.instructions[a]? = some (.absorb w.formula)) :
    (E.atStep (a + 1)).lastStrict := by
  obtain ⟨adm, ok, pos, can, next⟩ := E.each_store _ _ store w.formula rfl
  rw [← next]
  intro side ν le
  have written := (E.atStep a).history.appended_array w.formula adm ok pos can
  exact (congrArg (fun z => (z side).coeff ν) written).trans
    (reg.strict_coefficients (Option.some_get ok).symm side ν le)

theorem lastStrict.passive {u : Space l} (pos : (E.atStep a).lastStrict)
    (enter : E.instructions[a]? = some (.passive u)) : (E.atStep (a + 1)).lastStrict := by
  obtain ⟨x, limit, ok, points, next⟩ := E.each_passive _ _ enter l u rfl
  rw [← next]
  exact Move.slots_strict (.passive _ u x limit) _ ok (Fin.last _) pos

theorem lastStrict.affine {c d : Space l} {L : Space l ≃L[ℝ] Space l}
    (pos : (E.atStep a).lastStrict) (step : E.instructions[a]? = some (.affine c d L)) :
    (E.atStep (a + 1)).lastStrict ∧ (E.atStep (a + 1)).n = l ∧ HEq (E.atStep (a + 1)).b d := by
  obtain ⟨d', M, ok, points, same, next⟩ := E.each_affine _ _ step _ _ _ _ rfl
  obtain ⟨dim, _, center, _⟩ := Instruction.affine.inj same
  rw [← next]
  exact ⟨Move.slots_strict (.affine _ d' M) _ ok (Fin.last _) pos, dim.symm, center.symm⟩

#print axioms stored_width_strict
#print axioms lastStrict.passive
#print axioms lastStrict.affine

end Hilbert16.CleanRoom.Endpoint
