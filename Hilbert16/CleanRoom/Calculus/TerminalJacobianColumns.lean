import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.LimitingComplexJacobian
import Hilbert16.CleanRoom.Calculus.OrdinaryTerminal
import Hilbert16.CleanRoom.Calculus.OriginalComplexColumns
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.TerminalJacobianRoom
import Hilbert16.CleanRoom.Calculus.TerminalPaidGap
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.Retest.FormalArray
/-! # The limiting ordinary derivatives in the old independent slots -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint Hilbert16.ImplicitRoots Hilbert16.TerminalModels Hilbert16.ExponentialMonomial

open private ordinaryTerminalEquation from Hilbert16.CleanRoom.Calculus.OrdinaryTerminal
open private insertOldUnknown insertOldUnknown_single from Hilbert16.CleanRoom.Calculus.OriginalComplexColumns

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}

private theorem terminalJacobian_column (P : OrdinaryImplicitProblem Tag F n q b u) (sign : Bool)
    (w : ComplexSpace ((n + q) + k)) (i j : Fin q) (imaginary : Bool)
    (inside : ∀ l, (ordinaryProjectionCLM (n + q) k) w ∈ ((P.equation l).coefficient sign 0).domain) :
    let put : ComplexSpace q →L[ℂ] ComplexSpace (n + q) :=
      (appendL ℂ ℂ n q).comp (ContinuousLinearMap.inr ℂ _ _)
    ((fderiv ℂ (ordinaryTerminalEquation P sign) ((ordinaryProjectionCLM (n + q) k) w)).comp put)
        (Pi.single j (if imaginary then Complex.I else 1)) i =
      complexIndependentJet [(Fin.castAdd k (Fin.natAdd n j), imaginary)]
        (ordinaryCoefficientExtension ((P.equation i).coefficient sign 0).value) w := by
  let project := ordinaryProjectionCLM (n + q) k
  let put : ComplexSpace q →L[ℂ] ComplexSpace (n + q) :=
    (appendL ℂ ℂ n q).comp (ContinuousLinearMap.inr ℂ _ _)
  let terminal := ordinaryTerminalEquation P sign
  let D := fderiv ℂ terminal (project w)
  let direction : ComplexSpace q := Pi.single j (if imaginary then Complex.I else 1)
  let old := insertOldUnknown (n := n) (k := k) (q := q)
  have projects : project (old direction) = put direction := by
    have oldInput : old direction = ordinaryGraphInput (0 : ComplexSpace (n + k)) direction := rfl
    rw [oldInput]
    funext l
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) l
    all_goals simp only [project, ordinaryProjectionCLM, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply, ordinaryGraphInput, Fin.append_left, Fin.append_right,
      put, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, appendL_apply, Pi.zero_apply]
  have analytic : AnalyticAt ℂ terminal (project w) := analyticAt_pi_iff.mpr fun l =>
    ((P.equation l).coefficient sign 0).analytic _ (inside l)
  let π := (ContinuousLinearMap.proj i : ComplexSpace q →L[ℝ] ℂ)
  have diff : HasFDerivAt (ordinaryCoefficientExtension ((P.equation i).coefficient sign 0).value)
      (π.comp ((D.restrictScalars ℝ).comp (project.restrictScalars ℝ))) w :=
    π.hasFDerivAt.comp w ((analytic.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp w
      (project.restrictScalars ℝ).hasFDerivAt)
  change D (put direction) i =
    fderiv ℝ (ordinaryCoefficientExtension ((P.equation i).coefficient sign 0).value) w
      (Pi.single (Fin.castAdd k (Fin.natAdd n j)) (if imaginary then Complex.I else 1))
  rw [diff.fderiv, ← insertOldUnknown_single (n := n) (k := k) j (if imaginary then Complex.I else 1)]
  change D (put direction) i = D (project (old direction)) i
  rw [projects]

/-- Choose one common ordinary ball before the tests, with room in both
signed terminal equations. The actual independent jets of their ordinary
zero coefficients in both real and imaginary unknown directions differ
from the regular limiting columns by the prescribed accuracy.
Source: `04-calculus.tex:569–586,889–906`. -/
theorem terminalUnknownColumns_near (P : OrdinaryImplicitProblem Tag F n q b u) {ε : ℝ} (positive : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ sign, ball (complexify (Fin.append b u)) r ⊆
        ⋂ i, ((P.equation i).coefficient sign 0).domain ∧
      ∀ w : ComplexSpace ((n + q) + k),
        (ordinaryProjectionCLM (n + q) k) w ∈ ball (complexify (Fin.append b u)) r →
        ∀ (i j : Fin q) (imaginary : Bool),
          ‖limitingComplexJacobian (squareRealLinearization P)
              (Pi.single j (if imaginary then Complex.I else 1)) i -
              complexIndependentJet [(Fin.castAdd k (Fin.natAdd n j), imaginary)]
                (ordinaryCoefficientExtension ((P.equation i).coefficient sign 0).value) w‖ ≤ ε := by
  let base := complexify (Fin.append b u)
  let U := ⋂ (sign : Bool) (i : Fin q), ((P.equation i).coefficient sign 0).domain
  have openU : IsOpen U := isOpen_iInter_of_finite fun sign => isOpen_iInter_of_finite fun i =>
    ((P.equation i).coefficient sign 0).domain_open
  have baseU : base ∈ U := mem_iInter.mpr fun sign => mem_iInter.mpr fun i =>
    ((P.equation i).coefficient sign 0).contains_germ
  obtain ⟨r, hr, ordinary⟩ := Metric.isOpen_iff.mp openU base baseU
  obtain ⟨s, hs, margin⟩ := terminalUnknownJacobian_near P positive
  let ballRadius := min r s
  have ordinary' {z : ComplexSpace (n + q)} (inside : z ∈ ball base ballRadius) : z ∈ U :=
    ordinary (ball_subset_ball (min_le_left r s) inside)
  refine ⟨ballRadius, lt_min hr hs, fun sign => ⟨fun z hz => mem_iInter.mp (ordinary' hz) sign, ?_⟩⟩
  intro w hit i j imaginary
  have bound := margin sign _ (ball_subset_ball (min_le_right r s) hit)
  let J := (limitingComplexJacobian (squareRealLinearization P)).toContinuousLinearMap
  let put : ComplexSpace q →L[ℂ] ComplexSpace (n + q) :=
    (appendL ℂ ℂ n q).comp (ContinuousLinearMap.inr ℂ _ _)
  let D := (fderiv ℂ (ordinaryTerminalEquation P sign) ((ordinaryProjectionCLM (n + q) k) w)).comp put
  let direction : ComplexSpace q := Pi.single j (if imaginary then Complex.I else 1)
  have unit : ‖direction‖ ≤ 1 := by
    classical
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro l
    by_cases h : l = j
    · subst l
      cases imaginary <;> simp [direction]
    · simp [direction, Pi.single_eq_of_ne h]
  rw [← terminalJacobian_column P sign w i j imaginary (mem_iInter.mp (mem_iInter.mp (ordinary' hit) sign))]
  calc
    ‖J direction i - D direction i‖ = ‖((J - D) direction) i‖ := rfl
    _ ≤ ‖(J - D) direction‖ := norm_le_pi_norm _ _
    _ ≤ ‖J - D‖ * ‖direction‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ε * 1 := mul_le_mul (by simpa only [norm_sub_rev] using bound) unit (norm_nonneg _) positive.le
    _ = ε := mul_one _

#print axioms terminalUnknownColumns_near

end Hilbert16.CleanRoom
