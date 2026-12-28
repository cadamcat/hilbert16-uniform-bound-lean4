import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedPrefixReplay
import Hilbert16.CleanRoom.Tools.DirectPromotedLayout
import Hilbert16.CleanRoom.Tools.OrderOneBackMap
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
/-! # The back map of an ordinary retested block

In the completed regular coordinates the old ordinary variables
are given by the old back map on the retained projection. The
added ordinary and all free coordinates retain their independent
readings. This gives a uniformly bounded derivative of the full
back map on the matched reference inputs.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J K : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Extend the physical regular back map by the actual passive
ordinary positions and free coordinates of the retested block. -/
theorem retested_regular_back (B : Segment X X W) (C : Segment X J K)
    (p : Retention W K) (dim : J.n = K.n) (same : W.n = X.n) (pass : p.Passive)
    (keep : ∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a))
    (admit : MapsTo p.project K.field.core.realDomain W.field.core.realDomain)
    (map : ∀ x ∈ K.field.core.realDomain, C.input x = B.input (p.project x))
    (old : Space (X.n+X.k) → Space W.n)
    (oldRead : ∀ x ∈ W.field.core.realDomain, old (B.input x) = W.field.ordinaryInput x)
    (bound : ∃ A : ℝ, 0 < A ∧ ∀ᶠ a in atTop,
      DifferentiableAt ℝ old (C.retention.project (J.anchors.point a)) ∧
        ‖fderiv ℝ old (C.retention.project (J.anchors.point a))‖ ≤ A) :
    ∃ back : Space (J.n+J.k) → Space (K.n+K.k),
      (∀ x ∈ K.field.core.realDomain, back (C.atStart x) = x) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ a in atTop, DifferentiableAt ℝ back (J.anchors.point a) ∧
        ‖fderiv ℝ back (J.anchors.point a)‖ ≤ A := by
  classical
  let select := coordinateSelector (𝕜 := ℝ) C.retention.position
  let ord (j : Fin K.n) (x : Space (J.n+J.k)) : ℝ :=
    if h : j ∈ range p.ordinary then old (select x) h.choose else x (Fin.castAdd J.k (Fin.cast dim.symm j))
  let free (j : Fin K.k) (x : Space (J.n+J.k)) : ℝ := x (Fin.natAdd J.n (Fin.cast C.sameFree.symm j))
  let back (x : Space (J.n+J.k)) : Space (K.n+K.k) := Fin.addCases (fun j => ord j x) (fun j => free j x)
  have projection : C.retention.project (𝕜 := ℝ) = ⇑select := C.retention.project_eq
  refine ⟨back,?_,?_⟩
  · intro x hx
    funext j
    induction j using Fin.addCases with
    | left j =>
      simp only [back,Fin.addCases_left]
      unfold ord
      split
      · rename_i h
        rw [← projection, ← show C.input x = C.retention.project (C.atStart x) from rfl, map x hx,oldRead _ (admit hx)]
        change p.project x (Fin.castAdd W.k h.choose) = _
        rw [Retention.project,Fin.append_left]
        rw [h.choose_spec]
      · rename_i h
        have early : j.val < J.n-X.n := by
          rw [dim,← same]
          exact (pass.ordinary_not_range j).mp h
        have trace : Change.preserves C.changes (InputPlace.ofIndex (Fin.castAdd J.k (Fin.cast dim.symm j)))
            (InputPlace.ofIndex (Fin.castAdd K.k j)) := by
          rw [InputPlace.ofIndex_left,InputPlace.ofIndex_left]
          change Change.preserves C.changes (.ordinary j.val) (.ordinary j.val)
          exact Change.preserves_of_each _ _ (keep _ early)
        exact C.read_retained trace x
    | right j =>
      simp only [back,Fin.addCases_right]
      change C.atStart x (Fin.natAdd J.n (Fin.cast C.sameFree.symm j)) = x (Fin.natAdd K.n j)
      rw [C.read_added_free,Fin.cast_cast,Fin.cast_eq_self]
      rfl
  obtain ⟨A,hA,hbound⟩ := bound
  have selectNorm : ‖select‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => norm_le_pi_norm x (C.retention.position j)
  refine ⟨max A 1,lt_max_of_lt_right one_pos,?_⟩
  filter_upwards [hbound] with a ha
  rw [projection] at ha
  let x := J.anchors.point a
  have hd : DifferentiableAt ℝ (old ∘ select) x := by
    exact (show DifferentiableAt ℝ old (select x) from ha.1).comp x select.differentiableAt
  have hnorm : ‖fderiv ℝ (old ∘ select) x‖ ≤ A := by
    rw [fderiv_comp x (show DifferentiableAt ℝ old (select x) from ha.1) select.differentiableAt,select.hasFDerivAt.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul ha.2 selectNorm (norm_nonneg _) hA.le).trans_eq (mul_one _))
  have each (j : Fin (K.n+K.k)) : DifferentiableAt ℝ (fun y => back y j) x ∧
      ∀ v, ‖fderiv ℝ (fun y => back y j) x v‖ ≤ max A 1 * ‖v‖ := by
    induction j using Fin.addCases with
    | left j =>
      simp only [back,Fin.addCases_left]
      by_cases h : j ∈ range p.ordinary
      · have eq : ord j = fun y => (old ∘ select) y h.choose := funext fun y => dif_pos h
        let proj : Space W.n →L[ℝ] ℝ := ContinuousLinearMap.proj h.choose
        have der : HasFDerivAt (ord j) (proj.comp (fderiv ℝ (old ∘ select) x)) x := by
          rw [eq]
          exact proj.hasFDerivAt.comp x hd.hasFDerivAt
        refine ⟨der.differentiableAt,fun v => ?_⟩
        change ‖fderiv ℝ (ord j) x v‖ ≤ _
        rw [der.fderiv]
        change ‖fderiv ℝ (old ∘ select) x v h.choose‖ ≤ _
        exact (norm_le_pi_norm _ _).trans (((fderiv ℝ (old ∘ select) x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hnorm.trans (le_max_left _ _)) (norm_nonneg _)))
      · have eq : ord j = fun y => y (Fin.castAdd J.k (Fin.cast dim.symm j)) := funext fun y => dif_neg h
        let row : Space (J.n+J.k) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.castAdd J.k (Fin.cast dim.symm j))
        have der : HasFDerivAt (ord j) row x := by
          rw [eq]; exact hasFDerivAt_apply (𝕜 := ℝ) _ x
        refine ⟨der.differentiableAt,fun v => ?_⟩
        change ‖fderiv ℝ (ord j) x v‖ ≤ _
        rw [der.fderiv]
        change ‖v (Fin.castAdd J.k (Fin.cast dim.symm j))‖ ≤ _
        exact (norm_le_pi_norm _ _).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
    | right j =>
      simp only [back,Fin.addCases_right]
      let row : Space (J.n+J.k) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.natAdd J.n (Fin.cast C.sameFree.symm j))
      have der : HasFDerivAt (free j) row x :=
        hasFDerivAt_apply (𝕜 := ℝ) _ x
      refine ⟨der.differentiableAt,fun v => ?_⟩
      change ‖fderiv ℝ (free j) x v‖ ≤ _
      rw [der.fderiv]
      change ‖v (Fin.natAdd J.n (Fin.cast C.sameFree.symm j))‖ ≤ _
      exact (norm_le_pi_norm _ _).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
  have diff : DifferentiableAt ℝ back x := differentiableAt_pi.mpr fun j => (each j).1
  refine ⟨diff,ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  let proj : Space (K.n+K.k) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have eq := DFunLike.congr_fun (proj.hasFDerivAt.comp x diff.hasFDerivAt).fderiv v
  change fderiv ℝ (fun y => back y j) x v = fderiv ℝ back x v j at eq
  rw [← eq]
  exact (each j).2 v

#print axioms retested_regular_back

end Hilbert16.CleanRoom.Segment
