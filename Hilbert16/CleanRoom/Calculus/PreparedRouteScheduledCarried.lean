import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledArguments
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorUnitStore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUnitInverse
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.CorrectionInverse
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.FlagSequences.ExponentTransport
/-! # Transporting the calculated operands through subsequent changes -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula Hilbert16.FlagSequences
open scoped Topology

/-- After storing the Taylor family, the operands needed later
are either stored fields or their reciprocals factored by a current
monomial. No derivative is taken after a change of inputs in
forming the pullback of such an operand.
Source: `05-elimination.tex:264–281,295–317,334–337`. -/
inductive ScheduledCarried (d m : ℕ) where
  | slot (i : Fin d)
  | reciprocal (i : Fin d) (δ : Space m)

namespace ScheduledCarried

variable {d n m k d' m' : ℕ}

def formula : ScheduledCarried d m → PacketFormula d n m k
  | .slot i => .base i
  | .reciprocal i δ => .mul ((PacketFormula.base i).mul (.monomial δ)).unitInverse (.monomial δ)

def rename (idx : Fin d → Fin d') (node : Fin m ↪o Fin m') : ScheduledCarried d m → ScheduledCarried d' m'
  | .slot i => .slot (idx i)
  | .reciprocal i δ => .reciprocal (idx i) (extendScaleCoefficient node δ)

variable {T : Type} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

/-- The regular inverse remains admissible on the reached product,
because its original argument has a nonzero limiting value and
the input map sends a genuine neighborhood into the old product.
Source: `05-elimination.tex:295–332,439–489`. -/
theorem pullback (formation : ScheduledPreparedFormationOn source)
    (M : RealPacketMap D.field E.field) (uncut : D.NoCut) (good : E.NoCut)
    (inputs : Tendsto M.map E.sourceFilter D.sourceFilter)
    (idx : Fin (D.d + 1) → Fin (E.d + 1))
    (reads : ∀ i, ∀ x ∈ E.field.core.realDomain, (E.slots (idx i)).value x = (D.slots i).value (M.map x))
    (v : ScheduledCarried (D.d + 1) D.m) (valid : Stage.wellFormed D.slots D.anchors v.formula) :
    Stage.wellFormed E.slots E.anchors (v.rename idx M.oldNode).formula ∧
      ∀ x ∈ E.field.core.realDomain, value E.slots (v.rename idx M.oldNode).formula x =
        value D.slots v.formula (M.map x) := by
  cases v with
  | slot i => exact ⟨trivial, reads i⟩
  | reciprocal i δ =>
    let f : PacketFormula (D.d + 1) D.n D.m D.k := .mul (.base i) (.monomial δ)
    let g : PacketFormula (E.d + 1) E.n E.m E.k :=
      .mul (.base (idx i)) (.monomial (extendScaleCoefficient M.oldNode δ))
    have current (x) (hx : x ∈ E.field.core.realDomain) :
        value E.slots g x = value D.slots f (M.map x) :=
      congrArg₂ (· * ·) (reads i x hx) (scheduled_monomial_map (D := D) (E := E) M δ x hx)
    have adm : Stage.wellFormed D.slots D.anchors f.unitInverse := valid.1
    unfold PacketFormula.unitInverse at adm
    obtain ⟨c, inside, limit⟩ := formation.argument_limits uncut adm
    have nz : c 0 ≠ 0 := Complex.ofReal_ne_zero.mp inside
    have conv : Tendsto (value E.slots g) E.sourceFilter (𝓝 (c 0)) :=
      ((limit 0).comp inputs).congr' (good.source_inside.mono fun x hx => (current x hx).symm)
    refine ⟨⟨scheduled_inverse_admissible E g ⟨trivial, trivial⟩ nz conv, trivial⟩, ?_⟩
    intro x hx
    have inv : value E.slots g.unitInverse x = value D.slots f.unitInverse (M.map x) :=
      (g.eval_unitInverse _ _ x).trans ((congrArg Inv.inv (current x hx)).trans
        (f.eval_unitInverse _ _ _).symm)
    exact congrArg₂ (· * ·) inv (scheduled_monomial_map (D := D) (E := E) M δ x hx)

#print axioms pullback

end ScheduledCarried
end Hilbert16.CleanRoom.Route
