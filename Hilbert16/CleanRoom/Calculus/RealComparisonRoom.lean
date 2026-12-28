import Mathlib.Topology.Compactness.Compact
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.ImplicitRoots.RealBranch
/-! # Open real contraction rooms for a fixed equation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped ContDiff Topology

/-- The actual strict comparisons on the full fixed unknown ball at
one real source input. Source: `04-calculus.tex:675–687`. -/
def StrictRealComparison {p q : ℕ} (equation : Space (p + q) → Space q)
    (ambient : Set (Space (p + q))) (J : Space q ≃L[ℝ] Space q)
    (root : Space q) (radius : ℝ) (y : Space p) : Prop :=
  (∀ x ∈ closedBall root radius, Fin.append y x ∈ ambient ∧
    ‖ContinuousLinearMap.id ℝ (Space q) - J.symm.toContinuousLinearMap.comp
      (fderiv ℝ (fun v => equation (Fin.append y v)) x)‖ < (1 / 2 : ℝ)) ∧
  ‖J.symm (equation (Fin.append y root))‖ < radius / 4

/-- Openness and compactness keep the entire fixed ball available in
one real source room. Every source input already satisfying the strict
comparison is admitted to that room.
Source: `04-calculus.tex:675–687`. -/
theorem real_room_from_strict_comparisons {p q : ℕ} (equation : Space (p + q) → Space q)
    {ambient : Set (Space (p + q))} (openAmbient : IsOpen ambient)
    (analytic : AnalyticOnNhd ℝ equation ambient) (J : Space q ≃L[ℝ] Space q)
    (root : Space q) {radius : ℝ} (positive : 0 < radius) {anchor : Space p}
    (hit : StrictRealComparison equation ambient J root radius anchor) :
    ∃ C : RealRegularImplicitProblem p q,
      C.equation = equation ∧ C.root = root ∧ C.radius = radius ∧ C.linearization = J ∧
      C.ambient = ambient ∧ C.sourcePoint = anchor ∧
      ∀ y, StrictRealComparison equation ambient J root radius y → y ∈ C.sourceDomain := by
  let append : Space p × Space q →L[ℝ] Space (p + q) := appendL ℝ ℝ p q
  let pair := equation ∘ append
  let dom := append ⁻¹' ambient
  have domOpen : IsOpen dom := openAmbient.preimage append.continuous
  have pairAnalytic : AnalyticOnNhd ℝ pair dom := by
    intro z hz
    exact (analytic _ hz).comp (append.analyticAt z)
  let inject : Space q →L[ℝ] Space p × Space q := ContinuousLinearMap.inr ℝ _ _
  let defect := fun z => ContinuousLinearMap.id ℝ (Space q) -
    J.symm.toContinuousLinearMap.comp ((fderiv ℝ pair z).comp inject)
  have diff : ContinuousOn (fderiv ℝ pair) dom :=
    (pairAnalytic.contDiffOn (n := 1) domOpen.uniqueDiffOn).continuousOn_fderiv_of_isOpen domOpen le_rfl
  have continuousDefect : ContinuousOn defect dom :=
    continuousOn_const.sub (continuousOn_const.clm_comp (diff.clm_comp continuousOn_const))
  have fiber_eq (y : Space p) (x : Space q) (hx : (y, x) ∈ dom) :
      defect (y, x) = ContinuousLinearMap.id ℝ (Space q) - J.symm.toContinuousLinearMap.comp
        (fderiv ℝ (fun v => equation (Fin.append y v)) x) := by
    have outer := (pairAnalytic (y, x) hx).differentiableAt.hasFDerivAt
    have eq := (outer.comp x (hasFDerivAt_prodMk_right y x)).fderiv
    change fderiv ℝ (fun v => equation (append (y, v))) x = _ at eq
    simp only [append, appendL_apply] at eq
    simp only [defect, eq, inject]
  let fine := dom ∩ (fun z => ‖defect z‖) ⁻¹' Iio (1 / 2 : ℝ)
  have fineOpen : IsOpen fine := continuousDefect.norm.isOpen_inter_preimage domOpen isOpen_Iio
  let whole := {y : Space p | ∀ x ∈ closedBall root radius, (y, x) ∈ fine}
  have wholeOpen : IsOpen whole := isOpen_iff_mem_nhds.mpr fun y hy => by
    have fiber : {y} ×ˢ closedBall root radius ⊆ fine := by
      rintro ⟨v, x⟩ ⟨hv, hx⟩
      cases mem_singleton_iff.mp hv
      exact hy x hx
    obtain ⟨U, V, openU, _, hitU, hitV, inside⟩ := generalized_tube_lemma
      (isCompact_singleton : IsCompact {y}) (isCompact_closedBall root radius) fineOpen fiber
    exact mem_of_superset (openU.mem_nhds (hitU (mem_singleton y)))
      fun v hv x hx => inside ⟨hv, hitV hx⟩
  have withRoot : MapsTo (fun y : Space p => (y, root)) whole dom :=
    fun _ hy => (hy root (mem_closedBall_self positive.le)).1
  have residualContinuous : ContinuousOn (fun y => ‖J.symm (equation (Fin.append y root))‖) whole := by
    have cont := pairAnalytic.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn withRoot
    simpa only [pair, Function.comp_apply, append, appendL_apply, id_eq] using
      ((J.symm.continuous.continuousOn.comp cont (mapsTo_univ _ _)).norm)
  let source := whole ∩ (fun y => ‖J.symm (equation (Fin.append y root))‖) ⁻¹' Iio (radius / 4)
  have sourceOpen : IsOpen source := residualContinuous.isOpen_inter_preimage wholeOpen isOpen_Iio
  have paid (y : Space p) (hy : StrictRealComparison equation ambient J root radius y) : y ∈ source := by
    refine ⟨fun x hx => ?_, hy.2⟩
    have old := hy.1 x hx
    have domain : (y, x) ∈ dom := by simpa only [dom, mem_preimage, append, appendL_apply] using old.1
    refine ⟨domain, ?_⟩
    change ‖defect (y, x)‖ < (1 / 2 : ℝ)
    rw [fiber_eq y x domain]
    exact old.2
  refine ⟨{
    sourceDomain := source
    source_open := sourceOpen
    sourcePoint := anchor
    source_contains := paid anchor hit
    root := root
    radius := radius
    radius_positive := positive
    equation := equation
    ambient := ambient
    ambient_open := openAmbient
    analytic := analytic
    full_room := ?_
    linearization := J
    derivative_close := ?_
    residual_small := fun _ hy => (show _ < _ from hy.2).le
  }, rfl, rfl, rfl, rfl, rfl, rfl, paid⟩
  · intro y hy x hx
    have domain := (hy.1 x hx).1
    simpa only [dom, mem_preimage, append, appendL_apply] using domain
  · intro y hy x hx
    have old := hy.1 x hx
    have small : ‖defect (y, x)‖ < (1 / 2 : ℝ) := old.2
    simpa only [fiber_eq y x old.1] using small.le

#print axioms real_room_from_strict_comparisons

end Hilbert16.CleanRoom
