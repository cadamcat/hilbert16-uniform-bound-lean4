import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDivisorInverse
/-! # The finite list of corrected monomial reciprocals -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledBatch

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {w : Fin (D.d + 1)}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {v : Fin t → Space (D.n + D.k) → ℝ}
  (S : ScheduledBatch D.chain v)
  (G : ScheduledRatioGraph S.history.endpoint (S.kept w) ν r)

theorem width_bound (uncut : D.NoCut) (form : ScheduledRatio r) (axis : Fin D.n)
    (coordinate : ∀ x ∈ D.field.core.realDomain, (D.slots w).value x = x (Fin.castAdd D.k axis)) :
    ∀ᶠ x in G.result.sourceFilter,
      |(S.composite G).map x (Fin.castAdd D.k axis)| ≤
        (|r D.b| + 1) * monomialValue D.field (exponentCoordinates D.m ν) ((S.composite G).map x) := by
  have limit := form.continuous.continuousAt.tendsto.comp (D.source_ordinary.comp (S.inputs G uncut))
  filter_upwards [(G.uncut (S.uncut uncut)).source_inside,
    limit.abs.eventually (ge_mem_nhds (lt_add_one _))] with x hx bound
  let y := (S.composite G).map x
  have positive : 0 < D.field.monomial ν y := Real.exp_pos _
  rw [← coordinate _ ((S.composite G).admissible _ hx), S.equation G _ hx, abs_mul, abs_of_pos positive]
  exact mul_le_mul_of_nonneg_right bound positive.le

/-- Each selected moderate divisor from the ambient list now has
a regular reciprocal factor on the actual solved chart. The
remaining monomial uses the current scale tuple. Only the regular
factor needs a bounded positive slot.
Source: `05-elimination.tex:264–281,283–317`. -/
theorem inverse (formation : ScheduledPreparedFormationOn source)
    (uncut : D.NoCut) (form : ScheduledRatio r) (strict : 0 < ν)
    (axis : Fin D.n) (coordinate : ∀ x ∈ D.field.core.realDomain,
      (D.slots w).value x = x (Fin.castAdd D.k axis))
    (i : Fin t) (γ : Space D.m) (moderate : D.SourceModerate γ (exponentCoordinates D.m ν))
    (depth : ℕ) (positive : 0 < depth)
    (operand : v i = reverseTaylor (Fin.castAdd D.k axis) depth (monomialValue D.field γ)) :
    let E := G.result
    let δ := -(extendScaleCoefficient (S.composite G).oldNode γ)
    let f : PacketFormula (E.d + 1) E.n E.m E.k :=
      .mul (.base (G.slot (S.output i))) (.monomial δ)
    Stage.wellFormed E.slots E.anchors f.unitInverse ∧
      BoundedNear E.anchors.point E.b (value E.slots f.unitInverse) ∧
      ∀ x ∈ E.field.core.realDomain,
        value E.slots f.unitInverse x * monomialValue E.field δ x =
          (v i ((S.composite G).map x))⁻¹ := by
  intro E δ f
  have order : 0 < exponentOfCoordinates D.m (exponentCoordinates D.m ν) := by
    rwa [exponentOfCoordinates_coordinates]
  obtain ⟨valid, read, pos, _, eq⟩ :=
    ScheduledPreparedFormationOn.taylor_unit_inverse (D := D) (E := G.result)
      formation (S.composite G).toRealPacketMap (S.inputs G uncut) uncut (G.uncut (S.uncut uncut))
      moderate order (Fin.castAdd D.k axis) (S.width_bound G uncut form axis coordinate)
      positive (G.slot (S.output i)) (fun x hx =>
        (S.outputs G i x hx).trans (congrFun operand _))
  refine ⟨valid, boundedNear_of_restriction (A := E.anchors) read.restriction read.value_on_result
    (read.next.ready.1.complex read.slot) pos, ?_⟩
  intro x hx
  rw [operand]
  exact eq x hx

end Hilbert16.CleanRoom.Route.ScheduledBatch
