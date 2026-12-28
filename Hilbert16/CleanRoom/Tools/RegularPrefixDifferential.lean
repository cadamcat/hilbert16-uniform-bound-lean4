import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutPowerMove
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RegularPrefixSquare
/-! # The physical prefix at a point of the independent layout

The suffix square supplies precisely the intermediate physical
ordinary coordinates. Its original free inputs remain fixed at
their actual selected values. Reassembling these two blocks gives
the actual intermediate physical point, where the preceding
regular map is analytic. Source: `05-elimination.tex:943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y J E : Endpoint source} {B : Segment X X Y} {S : Segment Y J E} (M : Layout S e r)

/-- The suffix's physical ordinary and original fixed free blocks
are its full intermediate physical input. -/
theorem assembled_physical_input (hits : S.Hits) (a : ℕ) {z : Space (Y.n+e)} (inside : z ∈ M.domain a) :
    Fin.append (sourceBlock (M.square a z)) (Y.field.freeInput (Y.anchors.point (S.index a))) =
      S.input (M.assemble a z) := by
  funext j
  induction j using Fin.addCases with
  | left j => simp only [square,physical,sourceBlock,Fin.append_left]; rfl
  | right j =>
    simp only [Fin.append_right]
    have read := hits.explicit (M.assemble a z) inside j
    change S.input (M.assemble a z) (Fin.natAdd Y.n j) =
      M.assemble a z (Fin.natAdd E.n (S.oldFree j)) at read
    rw [← M.old] at read
    rw [assemble,Equiv.symm_apply_apply,Fin.append_right] at read
    exact read.symm

/-- The physical prefix with fixed free input is differentiable at
the intermediate point of any admitted source argument. -/
theorem prefix_physical_differentiable (physical : B.Hits) (hits : S.Hits) (a : ℕ)
    {z : Space (Y.n+e)} (inside : z ∈ M.domain a) :
    DifferentiableAt ℝ (fun u : Space Y.n => X.field.ordinaryInput
      (B.input (Fin.append u (Y.field.freeInput (Y.anchors.point (S.index a))))))
      (sourceBlock (M.square a z)) := by
  let append (u : Space Y.n) := Fin.append u (Y.field.freeInput (Y.anchors.point (S.index a)))
  let q := sourceBlock (M.square a z)
  have diff : DifferentiableAt ℝ append q := by
    apply differentiableAt_pi.mpr
    intro j
    induction j using Fin.addCases with
    | left j => simpa only [append,Fin.append_left] using (differentiableAt_apply j q)
    | right j =>
      have dc : DifferentiableAt ℝ (fun _ : Space Y.n => Y.field.freeInput (Y.anchors.point (S.index a)) j) q :=
        differentiableAt_const _
      simpa only [append,Fin.append_right] using dc
  have atPoint : append q = S.input (M.assemble a z) := M.assembled_physical_input hits a inside
  have old : DifferentiableAt ℝ B.input (append q) := by
    rw [atPoint]
    exact (physical.analytic _ (hits.inside inside)).differentiableAt
  have project : Differentiable ℝ X.field.ordinaryInput := by
    apply differentiable_pi.mpr
    intro j
    exact (ContinuousLinearMap.proj (Fin.castAdd X.k j) : Space (X.n+X.k) →L[ℝ] ℝ).differentiable
  exact (project _).comp q (old.comp q diff)

#print axioms assembled_physical_input
#print axioms prefix_physical_differentiable

end Hilbert16.CleanRoom.Layout
