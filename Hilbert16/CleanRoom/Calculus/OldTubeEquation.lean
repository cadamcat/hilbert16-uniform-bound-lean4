import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.HistoryComparison
/-! # Gluing the original raw functions on a comparison tube -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {d : ℕ}

open Classical in
private def rawAtMark (raw : LiftedFunction Tag d) (mark : Tag) (x : ComplexSpace d) : ℂ :=
  if h : Nonempty (RepresentativeAt raw mark x) then h.some.value else 0

private theorem rawAtMark_value {raw : LiftedFunction Tag d} {mark : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt raw mark x) : rawAtMark raw mark x = r.value := by
  have covered : Nonempty (RepresentativeAt raw mark x) := ⟨r⟩
  rw [rawAtMark, dif_pos covered]
  exact raw.overlap covered.some.representative r.representative
    (covered.some.same_lift.trans r.same_lift.symm) ⟨covered.some.contains, r.contains⟩

private theorem rawAtMark_germ {raw : LiftedFunction Tag d} {mark : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt raw mark x) : rawAtMark raw mark =ᶠ[𝓝 x] raw.value r.representative := by
  filter_upwards [(raw.domain_open r.representative).mem_nhds r.contains] with y hy
  exact rawAtMark_value ⟨r.representative, hy, r.same_lift⟩

variable {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

private theorem rootLabel {m : ℕ} (j : Fin (m + 1)) (h : j.val = 0) (α : Space j.val) :
    (⟨j, α⟩ : PacketLabel m) = PacketLabel.root m := by
  have j0 : j = 0 := Fin.ext h
  subst j
  unfold PacketLabel.root
  congr 1
  funext i
  exact Fin.elim0 i

/-- The glued equation uses exactly the old local raw functions at a
fixed old tag. Its values are determined wherever each coordinate has
a representative. Source: `04-calculus.tex:839–855,889–912`. -/
def originalComparisonEquation (P : OrdinaryImplicitProblem Tag F n q b u)
    (sign : Bool) (band : Fin m) (mark : Tag) (z : ComplexSpace (n + k) × ComplexSpace q) : ComplexSpace q :=
  fun i => rawAtMark ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark (ordinaryGraphInput z.1 z.2)

theorem originalComparisonEquation_value {sign : Bool} {band : Fin m} {mark : Tag}
    {y : ComplexSpace (n + k)} {x : ComplexSpace q} (i : Fin q)
    (r : RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark (ordinaryGraphInput y x)) :
    originalComparisonEquation P sign band mark (y, x) i = r.value := rawAtMark_value r

/-- The old local representatives give independent smoothness on the
whole comparison tube. Source: `04-calculus.tex:93–109,839–869`. -/
theorem originalComparisonEquation_smooth {sign : Bool} {band : Fin m} {mark : Tag}
    {tube : Set (ComplexSpace (n + k) × ComplexSpace q)}
    (covered : ∀ z ∈ tube, ∀ i,
      Nonempty (RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark (ordinaryGraphInput z.1 z.2))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (originalComparisonEquation P sign band mark) tube := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro i
  obtain ⟨rep⟩ := covered z hz i
  let raw := (P.equation i).raw sign ⟨band.castSucc, 0⟩
  have orbit : ContDiff ℝ (⊤ : ℕ∞) (fun w : ComplexSpace (n + k) × ComplexSpace q =>
      ordinaryGraphInput w.1 w.2) := by
    apply contDiff_pi.mpr
    intro j
    induction j using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left l => simp only [ordinaryGraphInput, Fin.append_left]; fun_prop
      | right l => simp only [ordinaryGraphInput, Fin.append_left, Fin.append_right]; fun_prop
    | right i => simp only [ordinaryGraphInput, Fin.append_right]; fun_prop
  have smooth := (raw.smooth rep.representative).contDiffAt ((raw.domain_open _).mem_nhds rep.contains)
  exact (smooth.comp z orbit.contDiffAt).congr_of_eventuallyEq
    (orbit.continuous.continuousAt.eventually (rawAtMark_germ rep))

/-- In the first band the glued raw equation coincides locally with the
original holomorphic central equations. Source: `04-calculus.tex:93–100,915–922`. -/
theorem originalComparisonEquation_first_analytic {sign : Bool} {band : Fin m} {mark : Tag}
    {tube : Set (ComplexSpace (n + k) × ComplexSpace q)} (first : band.val = 0)
    (covered : ∀ z ∈ tube, ∀ i,
      Nonempty (RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark (ordinaryGraphInput z.1 z.2))) :
    AnalyticOnNhd ℂ (originalComparisonEquation P sign band mark) tube := by
  intro z hz
  apply analyticAt_pi_iff.mpr
  intro i
  have lbl := rootLabel band.castSucc first 0
  have sample := covered z hz i
  rw [lbl] at sample
  obtain ⟨raw⟩ := sample
  let C := (P.equation i)
  obtain ⟨central⟩ := C.root_coverage sign raw.representative _ raw.contains
  let placed := fun w : ComplexSpace (n + k) × ComplexSpace q => ordinaryGraphInput w.1 w.2
  have analytic : AnalyticAt ℂ placed z := by
    apply analyticAt_pi_iff.mpr
    intro j
    induction j using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left l =>
        simpa only [ordinaryGraphInput, Fin.append_left, Fin.append_right, ContinuousLinearMap.coe_comp, Function.comp_def,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] using
          ((ContinuousLinearMap.proj (Fin.castAdd k l) : ComplexSpace (n + k) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.fst ℂ (ComplexSpace (n + k)) (ComplexSpace q))).analyticAt z
      | right l =>
        simpa only [ordinaryGraphInput, Fin.append_left, Fin.append_right, ContinuousLinearMap.coe_comp, Function.comp_def,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] using
          ((ContinuousLinearMap.proj l : ComplexSpace q →L[ℂ] ℂ).comp
          (ContinuousLinearMap.snd ℂ (ComplexSpace (n + k)) (ComplexSpace q))).analyticAt z
    | right i =>
      simpa only [ordinaryGraphInput, Fin.append_left, Fin.append_right, ContinuousLinearMap.coe_comp, Function.comp_def,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] using
        ((ContinuousLinearMap.proj (Fin.natAdd n i) : ComplexSpace (n + k) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.fst ℂ (ComplexSpace (n + k)) (ComplexSpace q))).analyticAt z
  have atCenter : AnalyticAt ℂ (C.central.value central.representative) (placed z) :=
    C.central_holomorphic central.representative _ central.contains
  have same := AnalyticAt.comp (f := placed) atCenter analytic
  apply same.congr
  have hc := (C.central.domain_open central.representative).mem_nhds central.contains
  have hr := ((C.raw sign (PacketLabel.root m)).domain_open raw.representative).mem_nhds raw.contains
  filter_upwards [analytic.continuousAt.eventually hc, analytic.continuousAt.eventually hr] with w hwC hwR
  have R : RepresentativeAt (C.raw sign (PacketLabel.root m)) mark (placed w) :=
    ⟨raw.representative, hwR, raw.same_lift⟩
  let S : RepresentativeAt C.central mark (placed w) :=
    ⟨central.representative, hwC, central.same_lift.trans raw.same_lift⟩
  have actual : originalComparisonEquation P sign band mark w i = R.value := by
    change rawAtMark (C.raw sign ⟨band.castSucc, 0⟩) mark (placed w) = _
    rw [lbl]
    exact rawAtMark_value R
  have equality := (C.root_identity sign mark (placed w) R S).symm.trans actual.symm
  simpa only [RepresentativeAt.value, S, Function.comp_apply, placed, C] using equality

#print axioms originalComparisonEquation_smooth
#print axioms originalComparisonEquation_first_analytic

end Hilbert16.CleanRoom
