import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorUnitLoss
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorUnitStore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUnitInverse
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.CorrectionInverse
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HalfExponent
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The corrected reciprocal on the receiving chart -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source} {γ β : Space D.m}

/-- The factor left after removing the inverse monomial is a
regular positive inverse of the computed Taylor unit.
Source: `05-elimination.tex:264–281,295–317,436–443`. -/
theorem ScheduledPreparedFormationOn.taylor_unit_inverse (formation : ScheduledPreparedFormationOn source)
    (M : RealPacketMap D.field E.field) (inputs : Tendsto M.map E.sourceFilter D.sourceFilter)
    (old : D.NoCut) (uncut : E.NoCut) (moderate : D.SourceModerate γ β)
    (strict : 0 < exponentOfCoordinates D.m β) (slot : Fin (D.n + D.k))
    {C : ℝ} (size : ∀ᶠ x in E.sourceFilter, |M.map x slot| ≤ C * monomialValue D.field β (M.map x))
    {depth : ℕ} (hd : 0 < depth) (i : Fin (E.d + 1))
    (stored : ∀ x ∈ E.field.core.realDomain, (E.slots i).value x =
      reverseTaylor slot depth (monomialValue D.field γ) (M.map x)) :
    let f : PacketFormula (E.d + 1) E.n E.m E.k :=
      .mul (.base i) (.monomial (-(extendScaleCoefficient M.oldNode γ)))
    Stage.wellFormed E.slots E.anchors f.unitInverse ∧
    ∃ read : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots f.unitInverse),
      (read.next.fields read.slot).Positive ∧
      (∀ side, ((read.next.fields read.slot).core.tree.array side).coeff 0 =
        realCoefficientGerm (fun _ : Space E.n => (1 : ℝ)) analyticAt_const) ∧
      ∀ x ∈ E.field.core.realDomain,
        value E.slots f.unitInverse x * monomialValue E.field (-(extendScaleCoefficient M.oldNode γ)) x =
          (reverseTaylor slot depth (monomialValue D.field γ) (M.map x))⁻¹ := by
  intro f
  obtain ⟨valid, _, _, _, eq⟩ :=
    ScheduledPreparedFormationOn.store_taylor_unit (D := D) (E := E) formation M inputs old uncut moderate
      strict slot size hd i stored
  have limit : Tendsto (value E.slots f) E.sourceFilter (𝓝 1) :=
    (moderate.taylor_unit old strict inputs slot size hd).congr'
      (uncut.source_inside.mono fun x hx => (eq x hx).symm)
  let δ := extendScaleCoefficient M.oldNode (halfExponent β)
  have reduced : Tendsto (fun x => (value E.slots f x - 1) / monomialValue E.field δ x) E.sourceFilter (𝓝 0) := by
    refine (moderate.taylor_unit_half old strict inputs slot size hd).congr' ?_
    filter_upwards [uncut.source_inside] with x hx
    refine congrArg₂ (· / ·) (congrArg (· - 1) (eq x hx).symm) ?_
    exact (scheduled_monomial_map (D := D) (E := E) M (halfExponent β) x hx).symm
  obtain ⟨ok, read, pos, coeff⟩ := formation.inverse_unit E f valid limit δ
    (scheduled_extended_strict _ (halfExponent_pos strict)) reduced
  refine ⟨ok, read, pos, coeff, ?_⟩
  intro x hx
  have nz : 0 < monomialValue D.field γ (M.map x) := Real.exp_pos _
  have inverse : value E.slots f.unitInverse x = (value E.slots f x)⁻¹ := f.eval_unitInverse _ _ _
  have factor : monomialValue E.field (-(extendScaleCoefficient M.oldNode γ)) x =
      (monomialValue D.field γ (M.map x))⁻¹ :=
    (Factors.exponential_neg (extendScaleCoefficient M.oldNode γ) (E.field.scale x)).trans
      (congrArg Inv.inv (scheduled_monomial_map (D := D) (E := E) M γ x hx))
  have actual : value E.slots f x =
      reverseTaylor slot depth (monomialValue D.field γ) (M.map x) / monomialValue D.field γ (M.map x) := eq x hx
  rw [inverse, factor, actual, inv_div, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ nz.ne', one_mul]

#print axioms ScheduledPreparedFormationOn.taylor_unit_inverse

end Hilbert16.CleanRoom.Route
