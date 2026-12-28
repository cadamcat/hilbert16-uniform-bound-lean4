import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FreezeClose
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PackedTrialFreeze
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
/-! # The whole-free comparison from the selected slice

The physical input comparison on a selected free slice restricts to the
whole free family by an affine contraction. The admitted product is
unchanged at the resulting point. Source: 05-elimination.tex:319–332,495–506.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ContDiff

/-- A comparison on power balls survives composition with contracting affine
maps that move points only towards the center of the ball. -/
theorem CloseOn.affine_comp {N p : ℕ} {a c : ℕ → Space N} {L : ℕ → Space N →L[ℝ] Space N}
    {ρ : ℕ → ℝ} {pw order accuracy : ℕ} {allowed : ℕ → Set (Space N)}
    {f g : ℕ → Space N → Space p}
    (h : CloseOn a ρ pw order accuracy allowed f g) (contract : ∀ i, ‖L i‖ ≤ 1)
    (center : ∀ i x, dist (c i + L i x) (a i) ≤ dist x (a i))
    (smooth : ∀ i x, x ∈ allowed i → ContDiffAt ℝ order (fun y => f i y - g i y) x) :
    CloseOn a ρ pw order accuracy (fun i => (fun x => c i + L i x) ⁻¹' allowed i)
      (fun i x => f i (c i + L i x)) (fun i x => g i (c i + L i x)) := by
  obtain ⟨r, K, hr, hK, ev⟩ := h
  refine ⟨r, K, hr, hK, ev.mono fun i hi x hx => ?_⟩
  have inside := hi _ (mem_ball.mpr ((center i x).trans_lt (mem_ball.mp hx)))
  refine ⟨inside.1, fun j hj => ?_⟩
  exact (norm_iteratedFDeriv_comp_affine_le (h := fun y => f i y - g i y) (c i) (L i)
    ((smooth i _ inside.1).of_le (by exact_mod_cast hj)) (contract i)).trans (inside.2 j hj)

namespace LiftRequest

variable {T : Type} {m n k e r kF : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E U W : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {fr : Fin kF → Fin X.k}
  {ρ : ℕ → ℝ} {pw order accuracy : ℕ}

private theorem analytic_common_project {P₀ P₁ : Endpoint source} {l : ℕ}
    (p : CommonInputs P₀ P₁ l) (x : Space (P₁.n + P₁.k)) :
    AnalyticAt ℝ p.project x := by
  rw [show p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) from funext p.project_eq_select]
  exact ContinuousLinearMap.analyticAt _ _

set_option backward.isDefEq.respectTransparency false in
/-- The selected comparison gives the comparison with the whole free family
frozen on the same pair of stages, at the same precision. -/
theorem compareAtSel.full_freeze (h : R.compareAtSel fr V U W ρ pw order accuracy) :
    R.compareAt V U W ρ pw order accuracy := by
  obtain ⟨old,new,tail,p,proj,retain,lower,near⟩ := h
  let a := V.hitAt W tail
  let selected (i : ℕ) := V.freezeAtSel fr W (a i)
  have smooth (i : ℕ) (x : Space (W.n + W.k))
      (inside : selected i x ∈ W.field.core.realDomain ∧ p.project (selected i x) ∈ U.field.core.realDomain) :
      ContDiffAt ℝ order (fun y => proj.project (I.inputAt W new (selected i y)) -
        J.inputAt U old (p.project (selected i y))) x := by
    have affineFreeze : (fun z => V.freezeAtSel fr W (a i) 0 + V.freezeLinearSel fr W z) = selected i :=
      (funext (V.freezeAtSel_affine (fr := fr) W (a i))).symm
    have freeze : AnalyticAt ℝ (selected i) x := by
      rw [← affineFreeze]
      exact analyticAt_const.add (ContinuousLinearMap.analyticAt _ _)
    have inputHigh : AnalyticAt ℝ (fun y => I.inputAt W new (selected i y)) x :=
      (new.analytic_input _ inside.1).comp_of_eq freeze rfl
    have projectLow : AnalyticAt ℝ (fun y => p.project (selected i y)) x :=
      (analytic_common_project p (selected i x)).comp_of_eq freeze rfl
    have upper : AnalyticAt ℝ (fun y => proj.project (I.inputAt W new (selected i y))) x :=
      (analytic_common_project proj (I.inputAt W new (selected i x))).comp_of_eq inputHigh rfl
    have lower : AnalyticAt ℝ (fun y => J.inputAt U old (p.project (selected i y))) x :=
      (old.analytic_input _ inside.2).comp_of_eq projectLow rfl
    exact (upper.sub lower).contDiffAt
  have affine (i : ℕ) (x : Space (W.n + W.k)) :
      V.freezeAt W (a i) 0 + V.freezeLinear W x = V.freezeAt W (a i) x :=
    (V.freezeAt_affine W (a i) x).symm
  have contract (i : ℕ) (x : Space (W.n + W.k)) :
      dist (V.freezeAt W (a i) 0 + V.freezeLinear W x) (a i) ≤ dist x (a i) := by
    rw [affine, ← V.freezeAtSel_id]
    exact V.dist_freezeAtSel_le (fr := id) W (a i) x
  refine ⟨old,new,tail,p,proj,retain,lower,?_⟩
  have restricted := near.affine_comp (L := fun _ => V.freezeLinear W) (c := fun i => V.freezeAt W (a i) 0)
    (fun _ => V.norm_freezeLinear_le W) contract smooth
  simpa only [Set.preimage_ofPred_eq, affine, a, V.freezeAtSel_freezeAt] using restricted

#print axioms CloseOn.affine_comp
#print axioms compareAtSel.full_freeze

end LiftRequest
end Hilbert16.CleanRoom
