import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.GraphCoordinates
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.TubeComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.HistoryComparison
import Hilbert16.CleanRoom.Calculus.LimitingComplexJacobian
import Hilbert16.CleanRoom.Calculus.OldComparisonJacobian
import Hilbert16.CleanRoom.Calculus.OldJacobianFromTerminal
import Hilbert16.CleanRoom.Calculus.OldTubeEquation
import Hilbert16.CleanRoom.Calculus.OriginalComparisonRoom
import Hilbert16.CleanRoom.Calculus.OriginalComplexColumns
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.SelectedTubeSheet
import Hilbert16.CleanRoom.Calculus.TerminalJacobianColumns
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ImplicitRoots.ComplexTubeRoots
import Hilbert16.Retest.FormalArray
/-! # The tube of a fibre read at one determination

If the equations of a square are represented at one determination on a closed ball of one fibre, with the
strict derivative margin, they form a tube chart at this determination on an open convex tube around the ball.
Their unknown derivatives are near the limiting ones, which gives the margin. In balls inside the tube the
equations have a single zero.
Source: `04-calculus.tex:825–855,889–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Metric Set Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.LocalElimination
open Hilbert16.TerminalModels
open scoped Topology ContDiff

open private realUnknownJacobian_strict from Hilbert16.CleanRoom.Calculus.OldComparisonJacobian

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {sign : Bool} {band : Fin m} {mark : Tag}

/-- A closed ball of a fibre, read at one determination with the strict margin, lies in a tube chart at this
determination. Source: `04-calculus.tex:825–855,889–939`. -/
theorem fiberTube (y : ComplexSpace (n + k)) (x : ComplexSpace q) {r : ℝ} (nonnegative : 0 ≤ r)
    (J : ComplexSpace q ≃L[ℝ] ComplexSpace q)
    (covered : ∀ v ∈ closedBall x r, ∀ i,
      Nonempty (RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark (ordinaryGraphInput y v)))
    (regular : ∀ v ∈ closedBall x r,
      ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp
        (fderiv ℝ (fun w => originalComparisonEquation P sign band mark (y, w)) v)‖ < (1 / 2 : ℝ)) :
    ∃ (E : ComplexTubeEquation (n + k) q) (chart : LocalTubeChart P sign band E), chart.lift = mark ∧
      y ∈ E.sourceDomain ∧ E.linearization = J ∧ ∀ v ∈ closedBall x r, (y, v) ∈ E.tube ∧
        E.equation (y, v) = originalComparisonEquation P sign band mark (y, v) := by
  let f := originalComparisonEquation P sign band mark
  let D : Set (ComplexSpace (n + k) × ComplexSpace q) := {w | ∀ i,
    Nonempty (RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark (ordinaryGraphInput w.1 w.2))}
  have placement : Continuous (fun w : ComplexSpace (n + k) × ComplexSpace q => ordinaryGraphInput w.1 w.2) :=
    (ordinaryGraphEquiv n k q).continuous
  have openD : IsOpen D := by
    refine isOpen_iff_mem_nhds.mpr fun w hw => ?_
    refine eventually_all.mpr fun i => ?_
    obtain ⟨ρ⟩ := hw i
    filter_upwards [placement.continuousAt.eventually
      ((((P.equation i).raw sign ⟨band.castSucc, 0⟩).domain_open _).mem_nhds ρ.contains)] with v hv
    exact ⟨⟨ρ.representative, hv, ρ.same_lift⟩⟩
  have smooth : ContDiffOn ℝ (⊤ : ℕ∞) f D := originalComparisonEquation_smooth (P := P) fun z hz => hz
  let inject : ComplexSpace q →L[ℝ] ComplexSpace (n + k) × ComplexSpace q := ContinuousLinearMap.inr ℝ _ _
  let defect := fun z => ContinuousLinearMap.id ℝ (ComplexSpace q) -
    J.symm.toContinuousLinearMap.comp ((fderiv ℝ f z).comp inject)
  have derivative := (smooth.fderiv_of_isOpen openD (m := (⊤ : ℕ∞)) (by simp)).continuousOn
  have continuousDefect : ContinuousOn defect D :=
    continuousOn_const.sub (continuousOn_const.clm_comp (derivative.clm_comp continuousOn_const))
  have actual (w : ComplexSpace (n + k)) (v : ComplexSpace q) (h : (w, v) ∈ D) :
      defect (w, v) = ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp
        (fderiv ℝ (fun x => f (w, x)) v) := by
    have differentiable := (smooth.contDiffAt (openD.mem_nhds h)).differentiableAt (by simp)
    have eq : fderiv ℝ (fun a => f (w, a)) v = (fderiv ℝ f (w, v)).comp inject :=
      (HasFDerivAt.comp (g := f) (f := fun a : ComplexSpace q => (w, a)) v
        differentiable.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) w v)).fderiv
    rw [eq]
  let fine := D ∩ (fun z => ‖defect z‖) ⁻¹' Iio (1 / 2 : ℝ)
  have openFine : IsOpen fine := continuousDefect.norm.isOpen_inter_preimage openD isOpen_Iio
  have entire : {y} ×ˢ closedBall x r ⊆ fine := by
    rintro ⟨w, v⟩ ⟨hw, hv⟩
    have same : w = y := mem_singleton_iff.mp hw
    subst w
    have inside : (y, v) ∈ D := covered v hv
    exact ⟨inside, by change ‖defect (y, v)‖ < _; rw [actual y v inside]; exact regular v hv⟩
  obtain ⟨U, V, openU, openV, hit, entireV, inside⟩ := generalized_tube_lemma
    (isCompact_singleton : IsCompact {y}) (isCompact_closedBall x r) openFine entire
  obtain ⟨d, dpos, sourceBall⟩ := Metric.isOpen_iff.mp openU y (hit (mem_singleton y))
  obtain ⟨e, epos, unknownBall⟩ := (isCompact_closedBall x r).exists_thickening_subset_open openV entireV
  rw [thickening_closedBall epos nonnegative x, add_comm e r] at unknownBall
  have rectangle : ball y d ×ˢ ball x (r + e) ⊆ fine := fun w hw => inside ⟨sourceBall hw.1, unknownBall hw.2⟩
  obtain ⟨E, chart, source, _, tube, linearization, lift⟩ := originalComparisonRoom P (sign := sign) (band := band)
    (mark := mark) isOpen_ball y (mem_ball_self dpos) isOpen_ball (convex_ball y d) (convex_ball x (r + e))
    (fun w hw v hv => (rectangle (show (w, v) ∈ ball y d ×ˢ ball x (r + e) from ⟨hw, hv⟩)).1) J (fun w hw v hv => by
      have h := rectangle (show (w, v) ∈ ball y d ×ˢ ball x (r + e) from ⟨hw, hv⟩)
      have bound : ‖defect (w, v)‖ < (1 / 2 : ℝ) := h.2
      rw [actual w v h.1] at bound
      exact bound.le)
  refine ⟨E, chart.toLocalTubeChart, lift, source ▸ mem_ball_self dpos, linearization, fun v hv => ?_⟩
  have member : (y, v) ∈ E.tube := by
    rw [tube]
    exact ⟨mem_ball_self dpos, (closedBall_subset_ball (lt_add_of_pos_right _ epos)) hv⟩
  refine ⟨member, funext fun i => ?_⟩
  obtain ⟨ρ, value⟩ := chart.represented y v member i
  let ρ' : RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark (ordinaryGraphInput y v) :=
    ⟨ρ.representative, ρ.contains, ρ.same_lift.trans lift⟩
  exact value.trans (originalComparisonEquation_value (P := P) i ρ').symm

/-- In a ball inside the tube of one determination the equations have a single zero, at all near inputs.
Source: `04-calculus.tex:889–939`. -/
theorem fiberTube_single {E : ComplexTubeEquation (n + k) q} (chart : LocalTubeChart P sign band E)
    {y : ComplexSpace (n + k)} (source : y ∈ E.sourceDomain) {g : ComplexSpace (n + k) → ComplexSpace q} {ρ : ℝ}
    (size : 0 ≤ ρ) (continuous : ContinuousAt g y) (room : ∀ x, ‖x - g y‖ ≤ ρ → (y, x) ∈ E.tube) :
    ∀ᶠ w in 𝓝 y, SingleZero (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) chart.lift w (g w) ρ ∧
      (band.val = 0 → SingleZero (fun i => (P.equation i).central) chart.lift w (g w) ρ) := by
  filter_upwards [closedBall_in_tube_near E.tube_open continuous (continuousAt_const (y := ρ)) size room,
    E.source_open.mem_nhds source] with w inTube inSource
  have single : SingleZero (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) chart.lift w (g w) ρ := by
    intro x x' hx hx' zero zero'
    exact Hilbert16.ImplicitRoots.tube_unique E inSource (inTube x hx) (inTube x' hx')
      (liftedTube_equation_eq_zero chart.toLocallyLiftedTubeEquations (inTube x hx) zero)
      (liftedTube_equation_eq_zero chart.toLocallyLiftedTubeEquations (inTube x' hx') zero')
  refine ⟨single, fun atFirst x x' hx hx' zero zero' => ?_⟩
  exact single x x' hx hx'
    (liftedTube_zero_of_central chart.toLocallyLiftedTubeEquations atFirst (inTube x hx) zero)
    (liftedTube_zero_of_central chart.toLocallyLiftedTubeEquations atFirst (inTube x' hx') zero')

variable (P) in
/-- Within `r` of the germ, unknown derivatives of the equations within `η` of those of the limiting coefficients give
the strict margin. Source: `04-calculus.tex:839–855,889–906`. -/
def SquareMarginAt (r η : ℝ) : Prop :=
  ∀ {sign : Bool} {band : Fin m} {mark : Tag} {y : ComplexSpace (n + k)} {x : ComplexSpace q}
      (rep : ∀ i, RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark (ordinaryGraphInput y x)),
      (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput y x) ∈ ball (complexify (Fin.append b u)) r →
      (∀ (i j : Fin q) (imaginary : Bool),
        ‖complexIndependentJet [(Fin.castAdd k (Fin.natAdd n j), imaginary)]
            (((P.equation i).raw sign ⟨band.castSucc, 0⟩).value (rep i).representative) (ordinaryGraphInput y x) -
          complexIndependentJet [(Fin.castAdd k (Fin.natAdd n j), imaginary)]
            (ordinaryCoefficientExtension ((P.equation i).coefficient true 0).value) (ordinaryGraphInput y x)‖ ≤ η) →
      ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - ((limitingComplexJacobian (squareRealLinearization P)).restrictScalars ℝ).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fun a => originalComparisonEquation P sign band mark (y, a)) x)‖ < (1 / 2 : ℝ)

variable (P) in
/-- Near the germ the unknown derivatives of the equations have the strict margin as soon as they are near
those of the limiting coefficients. Source: `04-calculus.tex:839–855,889–906`. -/
theorem squareMargin :
    ∃ r η : ℝ, 0 < r ∧ 0 < η ∧ SquareMarginAt P r η := by
  let J := (limitingComplexJacobian (squareRealLinearization P)).restrictScalars ℝ
  obtain ⟨ε, positive, margin⟩ := realUnknownJacobian_strict J
  obtain ⟨r, hr, ordinary⟩ := terminalUnknownColumns_near P (half_pos positive)
  refine ⟨r, ε / 2, hr, half_pos positive, ?_⟩
  intro sign band mark y x rep inside estimates
  let D := fderiv ℝ (fun a => originalComparisonEquation P sign band mark (y, a)) x
  have column (j : Fin q) (imaginary : Bool) :
      ‖(J.toContinuousLinearMap - D) (Pi.single j (if imaginary then Complex.I else 1))‖ ≤ ε := by
    refine (pi_norm_le_iff_of_nonneg positive.le).mpr fun i => ?_
    change ‖J (Pi.single j (if imaginary then Complex.I else 1)) i -
      D (Pi.single j (if imaginary then Complex.I else 1)) i‖ ≤ ε
    rw [show D (Pi.single j (if imaginary then Complex.I else 1)) i = _ from
      originalComparisonColumn P (fun i => ⟨rep i⟩) i j imaginary (rep i)]
    have limit := (ordinary true).2 _ inside i j imaginary
    have near := estimates i j imaginary
    rw [← dist_eq_norm] at limit near ⊢
    exact (dist_triangle_right _ _ _).trans ((add_le_add limit near).trans_eq (add_halves ε))
  exact margin D (fun j => column j false) (fun j => column j true)

#print axioms fiberTube
#print axioms fiberTube_single
#print axioms squareMargin

end Hilbert16.CleanRoom
