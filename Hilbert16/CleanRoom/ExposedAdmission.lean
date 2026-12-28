import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedDomain
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.KnownOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredHistory
import Hilbert16.CleanRoom.StoredValues
/-! # The real tests after exposing a stored monomial

The exponent table gives an identity on the whole open real
domain, including inside all independent derivatives. At every
analytic call this preserves both the ordinary bound and the
limit tuple of its arguments.
Source: `05-elimination.tex:264–281,283–293,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (E : Endpoint source)

theorem exposed_admissible (f : PacketFormula (E.d + 1) E.n E.m E.k)
    (adm : Stage.wellFormed E.slots E.anchors f) :
    Stage.wellFormed E.slots E.anchors (f.exposed E.instructions) := by
  induction f with
  | base i =>
    rw [PacketFormula.exposed, PacketFormula.expose]
    split <;> trivial
  | monomial | ordinary | const => trivial
  | add f g hf hg | mul f g hf hg =>
    exact ⟨hf adm.1, hg adm.2⟩
  | deriv i f hf | freeDeriv i f hf => exact hf adm
  | analytic s G O fs ih =>
    obtain ⟨op, hol, real, old, bound, z, hz, lim⟩ := adm
    refine ⟨op, hol, real, fun j => ih j (old j), fun j => ?_, z, hz, ?_⟩
    · exact (bound j).of_domain_eq (P := E.field) (E.exposed_value (fs j)).symm
    · refine lim.congr fun i => ?_
      funext j
      exact congrArg Complex.ofReal ((E.exposed_value (fs j)) (E.anchors.admissible i)).symm

#print axioms exposed_admissible

end Hilbert16.CleanRoom.Endpoint
