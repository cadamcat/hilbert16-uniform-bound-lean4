import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreezeClose
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartBounds
/-! # Restriction to the independent coordinates of a layout

An assembled source point has fixed original free coordinates. Its
linear part inserts zeros at those positions, then permutes the
coordinates. Hence an iterated derivative bound on the full input
space also holds after assembly.
Source: `05-elimination.tex:84–98,413–418,495–506,653–668`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} (L : Layout C e r)

def assembleLinear : Space (X.n + e) →L[ℝ] Space (E.n + E.k) :=
  ContinuousLinearMap.pi fun i =>
    Fin.addCases (fun j => ContinuousLinearMap.proj j) (fun _ => 0) (L.perm.symm i)

theorem assemble_affine (a : ℕ) (x : Space (X.n + e)) :
    L.assemble a x = L.assemble a 0 + L.assembleLinear x := by
  funext i
  obtain ⟨i, rfl⟩ := L.perm.surjective i
  induction i using Fin.addCases <;> simp [assemble, assembleLinear]

theorem assembleLinear_norm : ‖L.assembleLinear‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have h := L.assemble_dist 0 x 0
  rw [L.assemble_affine 0 x, dist_eq_norm, add_sub_cancel_left, dist_zero_right] at h
  rwa [one_mul]

theorem assemble_contDiff (a : ℕ) : ContDiff ℝ ⊤ (L.assemble a) := by
  rw [funext (L.assemble_affine a)]
  exact contDiff_const.add L.assembleLinear.contDiff

theorem domain_open (a : ℕ) : IsOpen (L.domain a) :=
  E.field.core.realDomain_open.preimage (L.assemble_contDiff a).continuous

theorem derivative_assemble_le {f : Space (E.n + E.k) → ℝ} (a : ℕ) {x : Space (X.n + e)} {j : ℕ}
    (smooth : ContDiffAt ℝ j f (L.assemble a x)) :
    ‖iteratedFDeriv ℝ j (f ∘ L.assemble a) x‖ ≤ ‖iteratedFDeriv ℝ j f (L.assemble a x)‖ := by
  let c := L.assemble a 0
  let g := fun y => f (c + y)
  rw [L.assemble_affine] at smooth
  have sm : ContDiffAt ℝ j g (L.assembleLinear x) :=
    smooth.comp _ (contDiffAt_const.add contDiffAt_id)
  obtain ⟨U, hU, op, mem⟩ := _root_.mem_nhds_iff.mp (sm.eventually (natCast_ne_infty j))
  have on : ContDiffOn ℝ j g U := fun y hy =>
    (show ContDiffAt ℝ j g y from hU hy).contDiffWithinAt
  have pre := op.preimage L.assembleLinear.continuous
  have comp := L.assembleLinear.iteratedFDerivWithin_comp_right on op.uniqueDiffOn
    pre.uniqueDiffOn mem (i := j) le_rfl
  have eq : f ∘ L.assemble a = g ∘ L.assembleLinear := by
    funext y
    exact congrArg f (L.assemble_affine a y)
  rw [iteratedFDerivWithin_of_isOpen j pre (show x ∈ L.assembleLinear ⁻¹' U from mem),
    iteratedFDerivWithin_of_isOpen j op mem] at comp
  rw [eq, comp]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have prod : ∏ _ : Fin j, ‖L.assembleLinear‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) L.assembleLinear_norm
  refine (mul_le_of_le_one_right (norm_nonneg _) prod).trans ?_
  unfold g
  rw [iteratedFDeriv_comp_add_left, L.assemble_affine]

#print axioms assembleLinear_norm
#print axioms domain_open
#print axioms derivative_assemble_le

end Hilbert16.CleanRoom.Layout
