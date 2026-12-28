import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TubeComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.TubeTrialAt
import Hilbert16.ImplicitRoots.ComplexTubeRoots
/-! # The selected sheet of one comparison tube

On a tube whose old equations are read at one determination, the contraction leaves one zero in
each fiber. If the ball prescribed at the sample lies in the tube and contains the contracted
root strictly, then both persist at nearby inputs, and the contracted sheet is a selected sheet
of the path-marked graph after shrinking its domain.
Source: `04-calculus.tex:825–855,889–939,998–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Metric Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {sign : Bool} {band : Fin m}

/-- A tested sheet on a smaller open neighborhood of a point of its domain. -/
def shrinkTestedSheet {x y : ComplexSpace (n + k)} (sheet : TestedSheet P sign band x)
    (D : Set (ComplexSpace (n + k))) (openD : IsOpen D) (inside : D ⊆ sheet.domain) (hy : y ∈ D) :
    TestedSheet P sign band y :=
  { sheet with
    domain := D
    domain_open := openD
    contains := hy
    graph_smooth := sheet.graph_smooth.mono inside
    root_holomorphic := fun h => (sheet.root_holomorphic h).mono inside
    graph_room := fun w hw => sheet.graph_room w (inside hw)
    exact_equation := fun w hw => sheet.exact_equation w (inside hw)
    graph_regular := fun w hw => sheet.graph_regular w (inside hw)
    unique := fun w x hw => sheet.unique w x (inside hw)
    retained_independence := fun v w hv hw => sheet.retained_independence v w (inside hv) (inside hw) }

/-- The zeros of the old equations at the tube's determination are zeros of the tube equation. -/
theorem liftedTube_equation_eq_zero {E : ComplexTubeEquation (n + k) q}
    (chart : LocallyLiftedTubeEquations P sign band E) {w : ComplexSpace (n + k)} {x : ComplexSpace q}
    (inside : (w, x) ∈ E.tube)
    (zero : ZeroAt (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) chart.lift w x) :
    E.equation (w, x) = 0 := by
  funext i
  obtain ⟨r, value⟩ := chart.represented w x inside i
  obtain ⟨e, atZero⟩ := zero i
  rw [value]
  exact (((P.equation i).raw sign ⟨band.castSucc, 0⟩).overlap _ _ (r.same_lift.trans e.same_lift.symm)
    ⟨r.contains, e.contains⟩).trans atZero

/-- A central zero at the tube's determination is a zero of the first-band equations wherever
these are represented. Source: `04-calculus.tex:95–109,233–241`. -/
theorem liftedTube_zero_of_central {E : ComplexTubeEquation (n + k) q}
    (chart : LocallyLiftedTubeEquations P sign band E) (first : band.val = 0)
    {w : ComplexSpace (n + k)} {x : ComplexSpace q} (inside : (w, x) ∈ E.tube)
    (zero : ZeroAt (fun i => (P.equation i).central) chart.lift w x) :
    ZeroAt (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) chart.lift w x := by
  intro i
  obtain ⟨r, _⟩ := chart.represented w x inside i
  obtain ⟨c, atZero⟩ := zero i
  have read {α : PacketLabel m} (eq : α = PacketLabel.root m)
      (e : RepresentativeAt ((P.equation i).raw sign α) chart.lift (ordinaryGraphInput w x)) :
      e.value = c.value := by
    subst eq
    exact (P.equation i).root_identity sign chart.lift _ e c
  exact ⟨r, (read (zeroPrefix_root first) r).trans atZero⟩

/-- A closed ball that varies continuously and lies in an open tube at one input lies in it at
all nearby inputs. -/
theorem closedBall_in_tube_near {p : ℕ} {tube : Set (ComplexSpace p × ComplexSpace q)}
    (openTube : IsOpen tube) {centre : ComplexSpace p → ComplexSpace q} {radius : ComplexSpace p → ℝ}
    {y : ComplexSpace p} (hc : ContinuousAt centre y) (hr : ContinuousAt radius y) (size : 0 ≤ radius y)
    (room : ∀ x, ‖x - centre y‖ ≤ radius y → (y, x) ∈ tube) :
    ∀ᶠ w in 𝓝 y, ∀ x, ‖x - centre w‖ ≤ radius w → (w, x) ∈ tube := by
  have compact : IsCompact (closedBall (centre y) (radius y)) := isCompact_closedBall _ _
  have covered : ({y} : Set (ComplexSpace p)) ×ˢ closedBall (centre y) (radius y) ⊆ tube := by
    rintro ⟨w, x⟩ ⟨hw, hx⟩
    obtain rfl : w = y := hw
    exact room x (by simpa only [mem_closedBall, dist_eq_norm] using hx)
  obtain ⟨U, V, openU, openV, hU, hV, product⟩ :=
    generalized_tube_lemma isCompact_singleton compact openTube covered
  obtain ⟨δ, positive, thick⟩ := compact.exists_cthickening_subset_open openV hV
  have near : ∀ᶠ w in 𝓝 y, ‖centre w - centre y‖ + (radius w - radius y) < δ := by
    have limit : Tendsto (fun w => ‖centre w - centre y‖ + (radius w - radius y)) (𝓝 y) (𝓝 0) := by
      have h₁ : Tendsto (fun w => ‖centre w - centre y‖) (𝓝 y) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hc
      have h₂ : Tendsto (fun w => radius w - radius y) (𝓝 y) (𝓝 0) := by
        simpa using hr.tendsto.sub_const (radius y)
      simpa using h₁.add h₂
    exact limit.eventually_lt_const positive
  filter_upwards [near, openU.mem_nhds (singleton_subset_iff.mp hU)] with w close hw x hx
  apply product
  refine ⟨hw, thick ?_⟩
  have distance : ‖x - centre y‖ ≤ radius y + δ := by
    have triangle : ‖x - centre y‖ ≤ ‖x - centre w‖ + ‖centre w - centre y‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x - centre w) (centre w - centre y)
    linarith
  rw [cthickening_closedBall positive.le size, mem_closedBall, dist_eq_norm]
  linarith

/-- The contracted sheet of a one-determination tube is a selected sheet at its mark, once the
prescribed ball at the sample lies in the tube and contains the root strictly.
Source: `04-calculus.tex:825–855,889–939,998–1004`. -/
theorem selectedSheet_of_tube (balls : RootBalls n k q) (mark : PathLift Tag k)
    {E : ComplexTubeEquation (n + k) q} (chart : LocallyLiftedTubeEquations P sign band E)
    (lift : chart.lift = mark.1) {y : ComplexSpace (n + k)} (source : y ∈ E.sourceDomain)
    (sheet : TestedSheet P sign band y) (same : sheet.lift = mark.1)
    (centre : ContinuousAt (balls.centre mark.2) y) (radius : ContinuousAt (balls.radius mark.2) y)
    (room : ∀ x, ‖x - balls.centre mark.2 y‖ ≤ balls.radius mark.2 y → (y, x) ∈ E.tube)
    (strict : ‖sheet.graph y - balls.centre mark.2 y‖ < balls.radius mark.2 y) :
    ∃ chosen : TestedSheet P sign band y, SelectedSheet S balls sign band mark chosen ∧
      chosen.graph = sheet.graph ∧ chosen.domain ⊆ sheet.domain := by
  have size : 0 ≤ balls.radius mark.2 y := (norm_nonneg _).trans strict.le
  have graphContinuous : ContinuousAt sheet.graph y :=
    sheet.graph_smooth.continuousOn.continuousAt (sheet.domain_open.mem_nhds sheet.contains)
  have inside : ∀ᶠ w in 𝓝 y, ‖sheet.graph w - balls.centre mark.2 w‖ < balls.radius mark.2 w :=
    (graphContinuous.sub centre).norm.eventually_lt radius strict
  have sourceNear : ∀ᶠ w in 𝓝 y, w ∈ E.sourceDomain := E.source_open.mem_nhds source
  have sheetNear : ∀ᶠ w in 𝓝 y, w ∈ sheet.domain := sheet.domain_open.mem_nhds sheet.contains
  obtain ⟨D, paid, openD, hit⟩ := _root_.mem_nhds_iff.mp
    (((closedBall_in_tube_near E.tube_open centre radius size room).and inside).and (sourceNear.and sheetNear))
  have single (w : ComplexSpace (n + k)) (hw : w ∈ D) :
      SingleZero (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) mark.1 w
        (balls.centre mark.2 w) (balls.radius mark.2 w) := by
    intro x x' hx hx' zero zero'
    have tube := (paid hw).1.1 x hx
    have tube' := (paid hw).1.1 x' hx'
    exact Hilbert16.ImplicitRoots.tube_unique E (paid hw).2.1 tube tube'
      (liftedTube_equation_eq_zero chart tube (lift ▸ zero)) (liftedTube_equation_eq_zero chart tube' (lift ▸ zero'))
  refine ⟨shrinkTestedSheet sheet D openD (fun w hw => (paid hw).2.2) hit,
    ⟨same, fun w hw => (paid hw).1.2.le, single, ?_⟩, rfl, fun w hw => (paid hw).2.2⟩
  intro first w hw x x' hx hx' zero zero'
  have atFirst : band.val = 0 := by rw [first]; exact S.context.firstBand_zero
  apply single w hw x x' hx hx'
  · exact lift ▸ liftedTube_zero_of_central chart atFirst ((paid hw).1.1 x hx) (lift.symm ▸ zero)
  · exact lift ▸ liftedTube_zero_of_central chart atFirst ((paid hw).1.1 x' hx') (lift.symm ▸ zero')

#print axioms closedBall_in_tube_near
#print axioms selectedSheet_of_tube

end Hilbert16.CleanRoom
