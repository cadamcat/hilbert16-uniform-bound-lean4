import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.Retest.FormalArray
/-! # The common ordinary room of the terminal equations

A compact ball at the limiting graph input pays the derivative
bound of the terminal equations. The ordinary graph maps a
neighbourhood of the input germ into its interior.
Source: `04-calculus.tex:675–687,889–906,1060–1084`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

theorem exists_solved_terminal_margin (L : OrdinaryImplicitLimit P) :
    ∃ (ρ : ℝ) (near : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      (∀ t ∈ near, t ∈ L.complexDomain ∧ L.complexInput t ∈ ball (Blueprint.complexify (Fin.append b u)) ρ) ∧
      ∀ sign (w : ComplexSpace ((n + q) + k)),
        ordinaryPart (n + q) k w ∈ closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2 := by
  obtain ⟨r, r0, margin⟩ := exists_terminal_margin P
  let ρ := r / 2
  have ρ0 : 0 < ρ := half_pos r0
  have base : L.complexInput (Blueprint.complexify b) = Blueprint.complexify (Fin.append b u) := by
    change L.complexInput (fun j => (b j : ℂ)) = _
    rw [L.reality b L.real_contains, L.real_base]
    rfl
  have continuous := (L.complex_analytic _ L.complex_contains).continuousAt
  have centre : ball (Blueprint.complexify (Fin.append b u)) ρ ∈ 𝓝 (L.complexInput (Blueprint.complexify b)) := by
    rw [base]
    exact ball_mem_nhds _ ρ0
  have mapsNear : ∀ᶠ t in 𝓝 (Blueprint.complexify b),
      L.complexInput t ∈ ball (Blueprint.complexify (Fin.append b u)) ρ := continuous.eventually_mem centre
  have mem : {t | t ∈ L.complexDomain ∧ L.complexInput t ∈ ball (Blueprint.complexify (Fin.append b u)) ρ} ∈
      𝓝 (Blueprint.complexify b) := inter_mem (L.complex_open.mem_nhds L.complex_contains) mapsNear
  obtain ⟨s, s0, fit⟩ := Metric.mem_nhds_iff.mp mem
  exact ⟨ρ, ball _ s, ρ0, isOpen_ball, mem_ball_self s0, fun t ht => fit ht,
    fun sign w hw => margin sign w (closedBall_subset_ball (half_lt_self r0) hw)⟩

#print axioms exists_solved_terminal_margin

end Hilbert16.CleanRoom.Series
