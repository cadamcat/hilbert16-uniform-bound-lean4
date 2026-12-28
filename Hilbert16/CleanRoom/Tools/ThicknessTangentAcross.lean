import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ComparedTangent
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.ThicknessDrop
import Hilbert16.CleanRoom.ThicknessPermutation
import Hilbert16.CleanRoom.Tools.CompositeRecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.KeptThicknessOrder
import Hilbert16.CleanRoom.Tools.LayoutTangentAt
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
/-! # The tangent comparison across the added free scales

With the original free inputs held at their anchor values, assembly
commutes with the freeze onto that slice. The center projection deletes
the thickness parameter and transports the other free inputs in their
retained positions. Hence the final input comparison bounds tangents
of the two actual layouts throughout the slice.
Source: `05-elimination.tex:319–352,425–435,495–506,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {M : Layout V e r}
  {p : CommonInputs D E R.mode.fresh} {proj : CommonInputs J I 1}
  {i : ℕ} {g : Space X.k}

/-- The selected center sees the lower independent variables and the
corresponding values of the old free inputs. -/
theorem project_assembleAt (thick : R.mode.fresh = 1) (keep : p.retains)
    (perm : M.perm = thicknessOrder thick p) (g : Space X.k) (z : Space (X.n + e)) :
    p.project (M.assembleAt g z) =
      L.assembleAt (fun j => g (Fin.cast R.center.2.1.symm j)) (R.dropParameter z) := by
  rw [R.dropParameter_apply]
  conv_lhs => rw [← R.withParameter_recovers z]
  funext j
  obtain ⟨j, rfl⟩ := L.perm.surjective j
  rw [p.project_position]
  induction j using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left j =>
      rw [← thicknessOrder_lower p thick keep j, ← perm]
      simp only [Layout.assembleAt, Equiv.symm_apply_apply, Fin.append_left, withParameter,
        Fin.cast_cast, Fin.cast_eq_self, Fin.snoc_castSucc]
    | right j =>
      rw [← thicknessOrder_extra p thick keep j, ← perm]
      simp only [Layout.assembleAt, Equiv.symm_apply_apply, Fin.append_left, withParameter,
        Fin.append_right]
  | right j =>
    rw [← thicknessOrder_free p thick keep j, ← perm]
    simp only [Layout.assembleAt, Equiv.symm_apply_apply, Fin.append_right]

/-- Freezing the original inputs fixes every assembly with those inputs at
its anchor values. -/
theorem assembleAt_freeze_root (hits : V.Hits)
    (held : ∀ j, g (X.oldFree j) = M.frozenValue i (X.oldFree j)) (z : Space (X.n + e)) :
    V.freezeAtSel X.oldFree E (E.anchors.point i) (M.assembleAt g z) = M.assembleAt g z := by
  classical
  funext l
  by_cases fixed : ∃ j, l.val = E.n + (V.retention.free (X.oldFree j)).val
  · obtain ⟨j, hj⟩ := fixed
    have eq : l = Fin.natAdd E.n (V.oldFree (X.oldFree j)) := Fin.ext (by
      simpa only [Fin.val_natAdd, Segment.oldFree, Fin.val_cast] using hj)
    have read : M.assembleAt g z (Fin.natAdd E.n (V.oldFree (X.oldFree j))) = g (X.oldFree j) := by
      rw [← M.old]
      simp only [Layout.assembleAt, Equiv.symm_apply_apply, Fin.append_right]
    rw [Segment.freezeAtSel, if_pos ⟨j, hj⟩, eq, read, held, M.frozenValue_at_hits hits]
  · simp only [Segment.freezeAtSel, fixed, if_false]

/-- Restrict the differentiated input comparison to the independent layout
variables at the given free inputs. -/
theorem tangent_of_final_comparison_across (hits : V.Hits)
    (low : ∀ j, (proj.ordinary j).val = j.val)
    (held : ∀ j, g (X.oldFree j) = M.frozenValue i (X.oldFree j))
    {g' : Space Y.k} {z : Space (X.n + e)} {δ : ℝ}
    (assemble : ∀ u, p.project (M.assembleAt g u) = L.assembleAt g' (R.dropParameter u))
    (inside : M.assembleAt g z ∈ E.field.core.realDomain)
    (there : L.assembleAt g' (R.dropParameter z) ∈ D.field.core.realDomain)
    (bound : let f := fun u => proj.project (V.atStart (V.freezeAtSel X.oldFree E (E.anchors.point i) u)) -
      C.atStart (p.project (V.freezeAtSel X.oldFree E (E.anchors.point i) u))
      ‖iteratedFDeriv ℝ 1 f (M.assembleAt g z)‖ ≤ δ) :
    ∀ v j, |M.tangentAt g z v (R.ambientSlot j) -
      L.tangentAt g' (R.dropParameter z) (R.dropParameter v) j| ≤ δ * ‖v‖ := by
  let fr := V.freezeAtSel X.oldFree E (E.anchors.point i)
  let f := fun u => proj.project (V.atStart (fr u)) - C.atStart (p.project (fr u))
  let Q := select proj.ordinary (Fin.cast proj.free.symm)
  let P := select p.ordinary (Fin.cast p.free.symm)
  have fix (u : Space (X.n + e)) : fr (M.assembleAt g u) = M.assembleAt g u :=
    assembleAt_freeze_root hits held u
  have pRead : p.project = P := funext p.project_eq_select
  have qRead : proj.project = Q := funext proj.project_eq_select
  have diffFreeze : DifferentiableAt ℝ fr (M.assembleAt g z) := by
    rw [show fr = fun u => fr 0 + V.freezeLinearSel X.oldFree E u from
      funext (V.freezeAtSel_affine (fr := X.oldFree) E (E.anchors.point i))]
    exact ((V.freezeLinearSel X.oldFree E).hasFDerivAt.const_add _).differentiableAt
  have vDiff : DifferentiableAt ℝ V.atStart (fr (M.assembleAt g z)) := by
    rw [fix]
    exact (V.earlier.analytic_input _ inside).differentiableAt
  have cDiff : DifferentiableAt ℝ C.atStart (p.project (fr (M.assembleAt g z))) := by
    rw [fix, assemble]
    exact (C.earlier.analytic_input _ there).differentiableAt
  have fDiff : DifferentiableAt ℝ f (M.assembleAt g z) := by
    change DifferentiableAt ℝ (fun u => proj.project (V.atStart (fr u)) - C.atStart (p.project (fr u))) _
    rw [pRead] at cDiff
    rw [qRead, pRead]
    have pDiff : DifferentiableAt ℝ P (fr (M.assembleAt g z)) := P.differentiableAt
    have pComp := pDiff.comp (M.assembleAt g z) diffFreeze
    exact (Q.differentiableAt.comp _ (vDiff.comp _ diffFreeze)).sub
      (cDiff.comp (M.assembleAt g z) pComp)
  have comparison : f ∘ M.assembleAt g = fun u => Q (V.atStart (M.assembleAt g u)) -
      C.atStart (L.assembleAt g' (R.dropParameter u)) := by
    funext u
    change proj.project (V.atStart (fr (M.assembleAt g u))) - C.atStart (p.project (fr (M.assembleAt g u))) = _
    rw [fix, assemble, qRead]
  have derivative := (Q.hasFDerivAt.comp z (M.has_tangentAt inside)).sub
    ((L.has_tangentAt there).comp z R.dropParameter.hasFDerivAt)
  change HasFDerivAt (fun u => Q (V.atStart (M.assembleAt g u)) -
    C.atStart (L.assembleAt g' (R.dropParameter u))) _ z at derivative
  have all : ‖fderiv ℝ (f ∘ M.assembleAt g) z‖ ≤ δ := by
    rw [(fDiff.hasFDerivAt.comp z (M.hasFDerivAt_assembleAt g z)).fderiv]
    refine (opNorm_comp_le _ _).trans ?_
    have hb : ‖fderiv ℝ f (M.assembleAt g z)‖ ≤ δ := by
      rw [← norm_iteratedFDeriv_one]
      exact bound
    exact (mul_le_of_le_one_right (norm_nonneg _) M.assembleLinear_norm).trans hb
  intro v j
  have est := (norm_le_pi_norm ((fderiv ℝ (f ∘ M.assembleAt g) z) v) j).trans
    (((fderiv ℝ (f ∘ M.assembleAt g) z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right all (norm_nonneg _)))
  rw [comparison, derivative.fderiv, Real.norm_eq_abs] at est
  change |Q (M.tangentAt g z v) j - L.tangentAt g' (R.dropParameter z) (R.dropParameter v) j| ≤ _ at est
  rw [← show proj.project (M.tangentAt g z v) j = Q (M.tangentAt g z v) j from
    congrFun (congrFun qRead _) _, R.project_ambientSlot low] at est
  exact est

/-- At each late hit the comparison gives a common power room and bounds
all the retained tangent outputs in that room. -/
theorem final_tangent_across_added {ρ : ℕ → ℝ} {pw order precision : ℕ} {time : ℕ → ℕ}
    (hits : V.Hits) (kept : R.keepsAt M time)
    (thick : R.mode.fresh = 1) (extra : M.exogenous = R.liftSlots L.exogenous)
    (one : 1 ≤ order) (compare : R.compareAtSel X.oldFree V D E ρ pw order precision) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop, ∀ g : Space X.k,
      (∀ j, g (X.oldFree j) = M.frozenValue i (X.oldFree j)) →
      (∀ j, dist (g j) (M.frozenValue i j) < c * V.hitScale ρ i ^ pw) →
      ∀ z ∈ ball (M.anchor i) (c * V.hitScale ρ i ^ pw),
        let g' := fun j => g (Fin.cast R.center.2.1.symm j)
        M.assembleAt g z ∈ E.field.core.realDomain ∧
          L.assembleAt g' (R.dropParameter z) ∈ D.field.core.realDomain ∧
          ∀ v j, |M.tangentAt g z v (R.ambientSlot j) -
            L.tangentAt g' (R.dropParameter z) (R.dropParameter v) j| ≤
              K * V.hitScale ρ i ^ precision * ‖v‖ := by
  obtain ⟨old, new, tail, p, proj, pass, low, c, K, hc, hK, close⟩ := compare
  have perm := kept.thickness_order thick extra p pass
  have center : V.hitAt E tail = E.anchors.point := by
    funext a
    rw [Segment.hitAt, Endpoint.inputAt_refl tail]
    rfl
  rw [center] at close
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [close] with i hi g hroot hbox z hz
  have near := M.assembleAt_near hits i (dist_nonneg.trans_lt (mem_ball.mp hz)) (mem_ball.mp hz) hbox
  have both := hi (M.assembleAt g z) (mem_ball.mpr near)
  have fix := assembleAt_freeze_root hits hroot z
  have assemble := project_assembleAt thick pass perm g
  have inside : M.assembleAt g z ∈ E.field.core.realDomain := by
    have read := both.1.1
    rwa [fix] at read
  have there : L.assembleAt (fun j => g (Fin.cast R.center.2.1.symm j)) (R.dropParameter z) ∈
      D.field.core.realDomain := by
    have read := both.1.2
    rwa [fix, assemble] at read
  exact ⟨inside, there, tangent_of_final_comparison_across hits low hroot assemble inside there
    (both.2 1 one)⟩

#print axioms project_assembleAt
#print axioms assembleAt_freeze_root
#print axioms tangent_of_final_comparison_across
#print axioms final_tangent_across_added

end Hilbert16.CleanRoom.LiftRequest
