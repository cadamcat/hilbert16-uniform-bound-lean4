import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SheetSeams
import Hilbert16.CleanRoom.Calculus.SolvedTerminalMargin
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.Retest.FormalArray
/-! # One radius for the terminal margin and the sheet seams

The limiting square fixes a radius for both its Jacobian estimate
and its differentiated seam estimate. Both reads allow smaller
balls about the same limiting root.
Source: `04-calculus.tex:675–687,889–906,971–996,1060–1084`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

/-- The terminal scale ball fits inside any prescribed open neighbourhood
of the old ordinary point and still gives the Jacobian and seam estimates.
Source: `04-calculus.tex:46–77,675–687,889–906,971–996,1060–1084`. -/
theorem exists_solved_terminal_margin_with_seams_in (L : OrdinaryImplicitLimit P)
    {U : Set (ComplexSpace (n + q))} (opened : IsOpen U)
    (contains : Blueprint.complexify (Fin.append b u) ∈ U) :
    ∃ (ρ : ℝ) (near : Set (ComplexSpace n)),
      0 < ρ ∧ closedBall (Blueprint.complexify (Fin.append b u)) ρ ⊆ U ∧
      IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      (∀ t ∈ near, t ∈ L.complexDomain ∧ L.complexInput t ∈ ball (Blueprint.complexify (Fin.append b u)) ρ) ∧
      LimitSeamsWithin P ρ ∧
      ∀ sign (w : ComplexSpace ((n + q) + k)),
        ordinaryPart (n + q) k w ∈ closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2 := by
  obtain ⟨r, _, r0, _, _, _, margin⟩ := exists_solved_terminal_margin L
  obtain ⟨s, s0, seams⟩ := exists_limitSeam_uniform P
  obtain ⟨t, t0, fits⟩ := Metric.isOpen_iff.mp opened _ contains
  let ρ := min r (min s (t / 2))
  have ρ0 : 0 < ρ := lt_min r0 (lt_min s0 (half_pos t0))
  have radius_le : ρ ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have radius_lt : ρ < t :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self t0)
  let near := L.complexDomain ∩ L.complexInput ⁻¹' ball (Blueprint.complexify (Fin.append b u)) ρ
  have openRoom : IsOpen near :=
    L.complex_analytic.continuousOn.isOpen_inter_preimage L.complex_open isOpen_ball
  have base : L.complexInput (Blueprint.complexify b) = Blueprint.complexify (Fin.append b u) := by
    change L.complexInput (fun j => (b j : ℂ)) = _
    rw [L.reality b L.real_contains, L.real_base]
    rfl
  have germ : Blueprint.complexify b ∈ near :=
    ⟨L.complex_contains, by
      change L.complexInput (Blueprint.complexify b) ∈ ball (Blueprint.complexify (Fin.append b u)) ρ
      rw [base]
      exact mem_ball_self ρ0⟩
  refine ⟨ρ, near, ρ0, (closedBall_subset_ball radius_lt).trans fits, openRoom, germ, fun _ h => h, ?_,
    fun sign w held => margin sign w (closedBall_subset_closedBall (min_le_left _ _) held)⟩
  intro N N1 M M0
  obtain ⟨K, K0, seam⟩ := seams N N1 M M0
  refine ⟨K, K0, fun {sign j y} sheet {weight ε logs} v read smooth zero first last => ?_⟩
  exact seam sheet v read smooth zero (ball_subset_ball radius_le first) (ball_subset_ball radius_le last)

theorem exists_solved_terminal_margin_with_seams (L : OrdinaryImplicitLimit P) :
    ∃ (ρ : ℝ) (near : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      (∀ t ∈ near, t ∈ L.complexDomain ∧ L.complexInput t ∈ ball (Blueprint.complexify (Fin.append b u)) ρ) ∧
      LimitSeamsWithin P ρ ∧
      ∀ sign (w : ComplexSpace ((n + q) + k)),
        ordinaryPart (n + q) k w ∈ closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2 := by
  obtain ⟨ρ, near, ρ0, _, openRoom, germ, nearFit, seams, margin⟩ :=
    exists_solved_terminal_margin_with_seams_in L isOpen_univ (mem_univ _)
  exact ⟨ρ, near, ρ0, openRoom, germ, nearFit, seams, margin⟩

#print axioms exists_solved_terminal_margin_with_seams_in
#print axioms exists_solved_terminal_margin_with_seams

end Hilbert16.CleanRoom.Series
