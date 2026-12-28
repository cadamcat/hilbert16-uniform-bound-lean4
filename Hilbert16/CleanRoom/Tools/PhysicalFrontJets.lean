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
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PackedTrialFreeze
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.Tools.AffineJetDirection
/-! # The nontransverse comparison jets at the lifted front coordinate -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {V : Segment X I E}

namespace Segment

/-- On an ordinary independent direction the slice freezing map has
the same derivative as the identity. -/
theorem freezeLinear_ordinary (V : Segment X I E) (j : Fin E.n) :
    V.freezeLinear E (Pi.single (Fin.castAdd E.k j) 1) = Pi.single (Fin.castAdd E.k j) 1 := by
  classical
  funext i
  by_cases fixed : ∃ t, i.val = E.n + (V.retention.free t).val
  · obtain ⟨t,read⟩ := fixed
    have fixed : ∃ t, i.val = E.n + (V.retention.free t).val := ⟨t,read⟩
    have ne : i ≠ Fin.castAdd E.k j := by
      intro eq
      have val := congrArg Fin.val eq
      simp only [Fin.val_castAdd] at val
      have := j.isLt
      omega
    rw [show V.freezeLinear E (Pi.single (Fin.castAdd E.k j) 1) i = 0 by
      simp [freezeLinear,fixed]]
    simp [Pi.single_apply,ne]
  · simp [freezeLinear,fixed]

theorem freezeAt_center (V : Segment X I E) (z : Space (E.n+E.k)) :
    V.freezeAt E z z = z := by
  classical
  funext i
  simp [freezeAt]

end Segment

namespace CommonInputs

/-- The extra first ordinary coordinate is erased by the common
input projection which retains every later ordinary coordinate. -/
theorem select_first_zero {extra : ℕ} (p : CommonInputs D E extra) (keep : p.retains) (fresh : extra = 1)
    (j : Fin E.n) (first : j.val = 0) :
    select p.ordinary (Fin.cast p.free.symm) (Pi.single (Fin.castAdd E.k j) 1) = (0 : Space (D.n+D.k)) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    simp only [select_ordinary,Pi.zero_apply]
    apply Pi.single_eq_of_ne
    intro eq
    have val := congrArg Fin.val eq
    change (p.ordinary i).val = j.val at val
    rw [keep i,first,fresh] at val
    omega
  | right i =>
    simp only [select_free,Pi.zero_apply]
    apply Pi.single_eq_of_ne
    intro eq
    have val := congrArg Fin.val eq
    simp only [Fin.val_natAdd,Fin.val_cast,Fin.val_castAdd,first] at val
    have := j.isLt
    omega

end CommonInputs

namespace LiftRequest

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At the final chart, all positive derivatives in the fresh first
coordinate of the pulled nontransverse inputs are power-small.
The compared old map exactly erases that coordinate, and freezing
the original free inputs leaves its derivative unchanged. -/
theorem compareAt_front_jets (R : LiftRequest X I L) (V : Segment X I E)
    {ρ : ℕ → ℝ} {power order accuracy : ℕ}
    (cmp : R.compareAt V D E ρ power order accuracy)
    (fresh : R.mode.fresh = 1) (positive : ∀ᶠ a in atTop, 0 < V.hitScale ρ a)
    (j : Fin E.n) (first : j.val = 0) :
    ∃ (proj : CommonInputs J I 1), (∀ i, (proj.ordinary i).val = i.val) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ∀ h, 0 < h → h ≤ order →
        ‖iteratedFDeriv ℝ h (proj.project ∘ V.atStart) (E.anchors.point a)
          (fun _ => Pi.single (Fin.castAdd E.k j) 1)‖ ≤ K * V.hitScale ρ a ^ accuracy := by
  obtain ⟨old,new,suffix,p,proj,keep,low,close⟩ := cmp
  let L₁ := select p.ordinary (Fin.cast p.free.symm)
  let L₂ := select proj.ordinary (Fin.cast proj.free.symm)
  let f := L₂ ∘ V.atStart
  let g := J.inputAt D old
  let v : Space (E.n+E.k) := Pi.single (Fin.castAdd E.k j) 1
  have erased : L₁ v = 0 := p.select_first_zero keep fresh j first

  have frozen := V.freezeLinear_ordinary j
  have selected (a : ℕ) : V.hitAt E suffix a = E.anchors.point a := by
    unfold Segment.hitAt
    rw [Endpoint.inputAt_refl suffix]
    rfl
  obtain ⟨c,K,hc,hK,near⟩ := close
  refine ⟨proj,low,K,hK,?_⟩
  filter_upwards [near,positive] with a ha hp
  let x := E.anchors.point a
  let offset := V.freezeAt E x 0
  let F := fun y => f (offset + V.freezeLinear E y)
  let G := fun y => g (L₁ offset + (L₁.comp (V.freezeLinear E)) y)
  have anchor : offset + V.freezeLinear E x = x :=
    (V.freezeAt_affine E x x).symm.trans (V.freezeAt_center x)
  have room := ha x (by rw [selected]; exact mem_ball_self (mul_pos hc (pow_pos hp _)))
  have admitted : L₁ x ∈ D.field.core.realDomain := by
    have h := room.1.2
    change p.project (V.freezeAt E (V.hitAt E suffix a) x) ∈ D.field.core.realDomain at h
    rw [selected,V.freezeAt_center,CommonInputs.project_eq_select] at h
    exact h
  have Fread : F = fun y => proj.project (I.inputAt E new (V.freezeAt E (V.hitAt E suffix a) y)) := by
    funext y
    rw [selected,V.freezeAt_affine,CommonInputs.project_eq_select]
    rfl
  have Gread : G = fun y => J.inputAt D old (p.project (V.freezeAt E (V.hitAt E suffix a) y)) := by
    funext y
    rw [selected,V.freezeAt_affine,CommonInputs.project_eq_select]
    simp only [G,ContinuousLinearMap.comp_apply,map_add]
    rfl
  have fAn : AnalyticAt ℝ f x :=
    (L₂.analyticAt _).comp (V.earlier.analytic_input x (E.anchors.admissible a))
  have gAn : AnalyticAt ℝ g (L₁ x) := old.analytic_input _ admitted
  have FAn : AnalyticAt ℝ F x := by
    have h : AnalyticAt ℝ f (offset + V.freezeLinear E x) := by rwa [anchor]
    have inner : AnalyticAt ℝ (fun y => offset + V.freezeLinear E y) x :=
      analyticAt_const.add ((V.freezeLinear E).analyticAt x)
    exact AnalyticAt.comp (f := fun y => offset + V.freezeLinear E y) (g := f) h inner
  have gpoint : L₁ offset + (L₁.comp (V.freezeLinear E)) x = L₁ x := by
    simpa only [map_add,ContinuousLinearMap.comp_apply] using congrArg L₁ anchor
  have gAnInput : AnalyticAt ℝ g (L₁ x) := gAn
  have GAn : AnalyticAt ℝ G x := by
    have h : AnalyticAt ℝ g (L₁ offset + (L₁.comp (V.freezeLinear E)) x) := by rwa [gpoint]
    have inner : AnalyticAt ℝ (fun y => L₁ offset + (L₁.comp (V.freezeLinear E)) y) x :=
      analyticAt_const.add ((L₁.comp (V.freezeLinear E)).analyticAt x)
    exact AnalyticAt.comp (f := fun y => L₁ offset + (L₁.comp (V.freezeLinear E)) y) (g := g) h inner
  intro h hh hlo
  have bound := room.2 h hlo
  have readDiff : (fun z => proj.project (I.inputAt E new (V.freezeAt E (V.hitAt E suffix a) z)) -
      J.inputAt D old (p.project (V.freezeAt E (V.hitAt E suffix a) z))) = F-G := by
    funext z
    rw [Pi.sub_apply,congrFun Fread z,congrFun Gread z]
  rw [readDiff] at bound
  have Fjet : iteratedFDeriv ℝ h F x (fun _ => v) = iteratedFDeriv ℝ h f x (fun _ => v) := by
    rw [iteratedFDeriv_affine_at f (V.freezeLinear E) offset x h (anchor.symm ▸ fAn.contDiffAt),
      anchor,ContinuousMultilinearMap.compContinuousLinearMap_apply,frozen]
  have Gjet : iteratedFDeriv ℝ h G x (fun _ => v) = 0 := by
    apply iteratedFDeriv_affine_zero_direction _ _ _ _ _ _ hh (gpoint.symm ▸ gAnInput.contDiffAt)
    rw [ContinuousLinearMap.comp_apply,frozen,erased]
  have estimate := (iteratedFDeriv ℝ h (F-G) x).le_opNorm (fun _ => v)
  have vnorm : ‖v‖ = 1 := by simp only [v,Pi.norm_single,norm_one]
  simp only [vnorm,Finset.prod_const_one,mul_one] at estimate
  rw [iteratedFDeriv_sub_apply FAn.contDiffAt GAn.contDiffAt,
    ContinuousMultilinearMap.sub_apply,Fjet,Gjet,sub_zero] at estimate
  have read : f = proj.project ∘ V.atStart := by
    funext x
    exact (proj.project_eq_select _).symm
  rw [read] at estimate
  rw [iteratedFDeriv_sub_apply FAn.contDiffAt GAn.contDiffAt] at bound
  exact estimate.trans bound

end LiftRequest

#print axioms Segment.freezeLinear_ordinary
#print axioms CommonInputs.select_first_zero
#print axioms LiftRequest.compareAt_front_jets

end Hilbert16.CleanRoom
