import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessDrop
import Hilbert16.CleanRoom.ThicknessPermutation
/-! # The common lower and record derivatives of the lift

Differentiate the input comparison on the cut ball at the assembled
point. The old free inputs are unchanged throughout assembly, and
projection is the actual deletion of the fresh parameter.
Source: `05-elimination.tex:319–352,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e r}
  {proj : CommonInputs J I 1} {p : CommonInputs D E R.mode.fresh} {time : ℕ → ℕ}

theorem InputsNear.all_coordinates {ρ : ℕ → ℝ} {pw budget o a : ℕ}
    (near : InputsNear C.earlier V.earlier p proj V.oldFree ρ pw budget)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ V.hitScale ρ i) (le : o + a ≤ budget) (j : Fin (J.n + J.k)) :
    NearIn E.anchors.point (V.hitScale ρ) pw (frozenSlice V.oldFree E.anchors.point) o a
      (fun _ x => proj.project (V.atStart x) j)
      (fun _ x => C.atStart (p.project x) j) := by
  induction j using Fin.addCases with
  | left j => exact near o a le j
  | right j =>
    simp only [CommonInputs.project, Fin.append_right, Segment.atStart,
      V.earlier.read_free V.sameFree, C.earlier.read_free C.sameFree, Fin.cast_cast]
    exact NearIn.refl (fun _ _ =>
      (ContinuousLinearMap.proj _ : Space (E.n + E.k) →L[ℝ] ℝ).contDiff.contDiffAt)
      nonneg

namespace LiftRequest

theorem project_ambientSlot (R : LiftRequest X I L) (lower : ∀ i, (proj.ordinary i).val = i.val)
    (x : Space (I.n + I.k)) (j : Fin (J.n + J.k)) :
    proj.project x j = x (R.ambientSlot j) := by
  induction j using Fin.addCases with
  | left j =>
    simp only [CommonInputs.project, Fin.append_left, ambientSlot, Fin.addCases_left]
    exact congrArg (fun l => x (Fin.castAdd I.k l)) (Fin.ext (lower j))
  | right j =>
    simp only [CommonInputs.project, Fin.append_right, ambientSlot, Fin.addCases_right]

theorem tangent_error_of_projection {e' r' : ℕ} {N : Layout V e' r'}
    (place : Space (X.n + e') →L[ℝ] Space (Y.n + e))
    (lower : ∀ i, (proj.ordinary i).val = i.val) {i t : ℕ}
    (assemble : ∀ z, p.project (N.assemble i z) = L.assemble t (place z))
    {x : Space (X.n + e')} (inside : x ∈ N.domain i)
    (there : place x ∈ L.domain t) (j : Fin (J.n + J.k))
    {δ : ℝ} (smooth : ContDiffAt ℝ 1
      (fun y => proj.project (V.atStart y) j - C.atStart (p.project y) j) (N.assemble i x))
    (near : ‖iteratedFDeriv ℝ 1
      (fun y => proj.project (V.atStart y) j - C.atStart (p.project y) j) (N.assemble i x)‖ ≤ δ)
    (v : Space (X.n + e')) :
    |N.tangent i x v (R.ambientSlot j) -
      L.tangent t (place x) (place v) j| ≤ δ * ‖v‖ := by
  let f (y : Space (E.n + E.k)) := proj.project (V.atStart y) j - C.atStart (p.project y) j
  let left : Space (I.n + I.k) →L[ℝ] ℝ := ContinuousLinearMap.proj (R.ambientSlot j)
  let right : Space (J.n + J.k) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have eq : f ∘ N.assemble i =
      left ∘ V.atStart ∘ N.assemble i -
        right ∘ (C.atStart ∘ L.assemble t) ∘ place := by
    funext z
    unfold f
    rw [Function.comp_apply, R.project_ambientSlot lower, assemble]
    rfl
  have diff := (left.hasFDerivAt.comp x (N.has_tangent inside)).sub
    (right.hasFDerivAt.comp x ((L.has_tangent there).comp x place.hasFDerivAt))
  have norm : ‖fderiv ℝ (f ∘ N.assemble i) x‖ ≤ δ := by
    rw [← norm_iteratedFDeriv_one]
    exact (N.derivative_assemble_le i (f := f) (j := 1) smooth).trans near
  have bound := ((fderiv ℝ (f ∘ N.assemble i) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right norm (norm_nonneg _))
  rw [eq, diff.fderiv, Real.norm_eq_abs] at bound
  exact bound

theorem tangent_error (thick : R.mode.fresh = 1) (keep : p.retains)
    (perm : M.perm = thicknessOrder thick p) (lower : ∀ i, (proj.ordinary i).val = i.val)
    (clock : V.clock = R.clock) (idx : ∀ i, I.indexAt E V.earlier i = R.referenceIndex (time i))
    {i : ℕ} {x : Space (X.n + e)} (inside : x ∈ M.domain i)
    (there : R.dropParameter x ∈ L.domain (time i)) (j : Fin (J.n + J.k))
    {δ : ℝ} (smooth : ContDiffAt ℝ 1
      (fun y => proj.project (V.atStart y) j - C.atStart (p.project y) j) (M.assemble i x))
    (near : ‖iteratedFDeriv ℝ 1
      (fun y => proj.project (V.atStart y) j - C.atStart (p.project y) j) (M.assemble i x)‖ ≤ δ)
    (v : Space (X.n + e)) :
    |M.tangent i x v (R.ambientSlot j) -
      L.tangent (time i) (R.dropParameter x) (R.dropParameter v) j| ≤ δ * ‖v‖ := by
  exact tangent_error_of_projection R.dropParameter lower
    (R.project_assemble thick p keep perm clock idx i) inside there j smooth near v

end LiftRequest

#print axioms InputsNear.all_coordinates
#print axioms LiftRequest.project_ambientSlot
#print axioms LiftRequest.tangent_error_of_projection
#print axioms LiftRequest.tangent_error

end Hilbert16.CleanRoom
