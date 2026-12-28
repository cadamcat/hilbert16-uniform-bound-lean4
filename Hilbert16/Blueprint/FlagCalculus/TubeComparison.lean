import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.TubeSheets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
/-!
# Comparing intrinsic sheets on an actual common tube

The full-tube derivative bound makes the actual square equation injective
in its unknown input. Two independently defined sheets in that same room
therefore have the same germ, with their original lifted equations retained.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- The normalized derivative bound gives injectivity on the entire
convex unknown fiber, before any root or working Taylor order is chosen.
Source: 04-calculus.tex:889–906,927–939. -/
theorem ComplexTubeEquation.injective_unknown {p q : ℕ} (E : ComplexTubeEquation p q)
    {y : ComplexSpace p} (hy : y ∈ E.sourceDomain) {x z : ComplexSpace q}
    (hx : (y, x) ∈ E.tube) (hz : (y, z) ∈ E.tube)
    (heq : E.equation (y, x) = E.equation (y, z)) : x = z := by
  let g : ComplexSpace q → ComplexSpace q := fun v => E.linearization.symm (E.equation (y, v))
  let derivative := fun v => E.linearization.symm.toContinuousLinearMap.comp
    (fderiv ℝ (fun w => E.equation (y, w)) v)
  have hd : ∀ v, (y, v) ∈ E.tube →
      HasFDerivAt g (derivative v) v := by
    intro v hv
    have hs := (E.smooth.contDiffAt (E.tube_open.mem_nhds hv)).comp v
      (contDiffAt_const.prodMk contDiffAt_id)
    have hdiff : DifferentiableAt ℝ (fun w => E.equation (y, w)) v :=
      hs.differentiableAt (by simp)
    exact E.linearization.symm.toContinuousLinearMap.hasFDerivAt.comp v hdiff.hasFDerivAt
  have hbound : ∀ v, (y, v) ∈ E.tube →
      ‖derivative v - ContinuousLinearMap.id ℝ (ComplexSpace q)‖ ≤ (1 / 2 : ℝ) := by
    intro v hv
    rw [norm_sub_rev]
    exact E.derivative_close y hy v hv
  have hm := (E.fiber_convex y hy).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun v hv => (hd v hv).hasFDerivWithinAt) hbound hx hz
  change ‖g z - g x - ContinuousLinearMap.id ℝ (ComplexSpace q) (z - x)‖ ≤
    (1 / 2 : ℝ) * ‖z - x‖ at hm
  have hn : ‖z - x‖ ≤ (1 / 2 : ℝ) * ‖z - x‖ := by
    simpa only [g, ← heq, sub_self, ContinuousLinearMap.id_apply, zero_sub, norm_neg] using hm
  have hzero : ‖z - x‖ = 0 := by nlinarith [norm_nonneg (z - x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {sign : Bool} {band : Fin m}

/-- A glued old equation can use different representatives near different
independent inputs. The retained lifted determination is common throughout
the tube; one pre-existing atlas chart need not cover the entire fiber.
Source: 04-calculus.tex:825–855,908–925. -/
structure LocallyLiftedTubeEquations (P : OrdinaryImplicitProblem Tag F n q b root)
    (sign : Bool) (band : Fin m) (E : ComplexTubeEquation (n + k) q) where
  lift : Tag
  represented : ∀ y x, (y, x) ∈ E.tube → ∀ i,
    ∃ r : RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩)
      lift (ordinaryGraphInput y x), E.equation (y, x) i = r.value

/-- A single representative on the whole tube supplies its local values. -/
def LiftedTubeEquations.toLocallyLifted {E : ComplexTubeEquation (n + k) q}
    (L : LiftedTubeEquations P sign band E) : LocallyLiftedTubeEquations P sign band E where
  lift := L.lift
  represented := fun y x h i =>
    ⟨⟨L.representative i, L.equation_room y x h i, L.common_lift i⟩,
      L.actual_equation y x h i⟩

/-- Actual representative overlap identifies the locally assembled equation
on any tested sheet with the same retained lifted determination. -/
theorem LocallyLiftedTubeEquations.sheet_zero {E : ComplexTubeEquation (n + k) q}
    (L : LocallyLiftedTubeEquations P sign band E) {point : ComplexSpace (n + k)}
    (S : TestedSheet P sign band point) (hlift : S.lift = L.lift)
    {y : ComplexSpace (n + k)} (hy : y ∈ S.domain)
    (hroom : (y, S.graph y) ∈ E.tube) : E.equation (y, S.graph y) = 0 := by
  funext i
  obtain ⟨r, hr⟩ := L.represented y (S.graph y) hroom i
  calc
    _ = r.value := hr
    _ = ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value (S.equationRepresentative i)
        (ordinaryGraphInput y (S.graph y)) :=
      ((P.equation i).raw sign ⟨band.castSucc, 0⟩).overlap _ _
        (r.same_lift.trans (hlift.symm.trans (S.equation_lift i).symm))
        ⟨r.contains, S.equation_room y (S.graph y) (S.graph_room y hy) i⟩
    _ = _ := S.exact_equation y hy i

/-- A sheet solves the common numerical equation wherever its actual
graph lies in the common tube. Equality of lifted tags identifies the
raw representatives on their genuine independent-coordinate overlap.
Source: 04-calculus.tex:847–855,927–939. -/
theorem LiftedTubeEquations.sheet_zero {E : ComplexTubeEquation (n + k) q}
    (L : LiftedTubeEquations P sign band E) {point : ComplexSpace (n + k)}
    (S : TestedSheet P sign band point) (hlift : S.lift = L.lift)
    {y : ComplexSpace (n + k)} (hy : y ∈ S.domain)
    (hroom : (y, S.graph y) ∈ E.tube) : E.equation (y, S.graph y) = 0 := by
  funext i
  calc
    _ = ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value (L.representative i)
        (ordinaryGraphInput y (S.graph y)) := L.actual_equation y (S.graph y) hroom i
    _ = ((P.equation i).raw sign ⟨band.castSucc, 0⟩).value (S.equationRepresentative i)
        (ordinaryGraphInput y (S.graph y)) :=
      ((P.equation i).raw sign ⟨band.castSucc, 0⟩).overlap _ _
        ((L.common_lift i).trans (hlift.symm.trans (S.equation_lift i).symm))
        ⟨L.equation_room y (S.graph y) hroom i,
          S.equation_room y (S.graph y) (S.graph_room y hy) i⟩
    _ = _ := S.exact_equation y hy i

/-- An actual common convex old tube, including both tested roots and
their common lifted equations. Its fields are independent domain/value
identities and numerical derivative bounds, rather than a germ equality.
Source: 04-calculus.tex:825–855,927–939. -/
structure CommonSheetComparisonTube {x y : ComplexSpace (n + k)}
    (S : TestedSheet P sign band x) (T : TestedSheet P sign band y) where
  point_eq : x = y
  equation : ComplexTubeEquation (n + k) q
  lifted : LocallyLiftedTubeEquations P sign band equation
  point : x ∈ equation.sourceDomain
  left_lift : S.lift = lifted.lift
  right_lift : T.lift = lifted.lift
  left_room : (x, S.graph x) ∈ equation.tube
  right_room : (x, T.graph x) ∈ equation.tube

/-- Openness and smoothness put both local graphs in the supplied old
tube near the common independent input. Actual equation injectivity then
identifies their germs, irrespective of later working Taylor orders.
Source: 04-calculus.tex:908–939. -/
theorem CommonSheetComparisonTube.same_germ {x y : ComplexSpace (n + k)}
    {S : TestedSheet P sign band x} {T : TestedSheet P sign band y}
    (H : CommonSheetComparisonTube S T) : S.SameGerm T := by
  refine ⟨H.point_eq, ?_⟩
  have hT : x ∈ T.domain := H.point_eq.symm ▸ T.contains
  have hSc := S.graph_smooth.continuousOn.continuousAt (S.domain_open.mem_nhds S.contains)
  have hTc := T.graph_smooth.continuousOn.continuousAt (T.domain_open.mem_nhds hT)
  have hSroom : ∀ᶠ z in 𝓝 x, (z, S.graph z) ∈ H.equation.tube :=
    (continuousAt_id.prodMk hSc).eventually (H.equation.tube_open.mem_nhds H.left_room)
  have hTroom : ∀ᶠ z in 𝓝 x, (z, T.graph z) ∈ H.equation.tube :=
    (continuousAt_id.prodMk hTc).eventually (H.equation.tube_open.mem_nhds H.right_room)
  filter_upwards [S.domain_open.mem_nhds S.contains, T.domain_open.mem_nhds hT,
    H.equation.source_open.mem_nhds H.point, hSroom, hTroom] with z hSz hTz hz hS hT
  apply H.equation.injective_unknown hz hS hT
  rw [H.lifted.sheet_zero S H.left_lift hSz hS,
    H.lifted.sheet_zero T H.right_lift hTz hT]

#print axioms ComplexTubeEquation.injective_unknown
#print axioms LiftedTubeEquations.toLocallyLifted
#print axioms LocallyLiftedTubeEquations.sheet_zero
#print axioms LiftedTubeEquations.sheet_zero
#print axioms CommonSheetComparisonTube.same_germ

end Hilbert16.Blueprint
