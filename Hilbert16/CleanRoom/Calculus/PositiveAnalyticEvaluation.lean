import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The real formula value of an analytic step -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k s d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {C K : PacketCore Tag F n b}

/-- A calculated analytic step reads the selected real operands on its
own output room and has the positive coefficient array of the step.
Source `04-calculus.tex:197–241,557–615,623–652`. -/
theorem analyticStep_value_and_positive
    (fields : Fin s → RealPacketField Tag F n b)
    {g : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)} {args : Fin s → PacketFormula (d + 1) n m k}
    (step : Calculation.analyticStep C (fun i => (fields i).core) g U K)
    (reads : ∀ i, EqOn (fields i).value (value Y (args i)) (fields i).core.realDomain) :
    (∀ x ∈ K.realDomain, K.realFunction x = (value Y (.analytic s g U args) x : ℂ)) ∧
      K.tree.array.IsPositive := by
  obtain ⟨_, _, _, real, rooms, _, point, _, _, positive, _⟩ := step
  refine ⟨?_, positive⟩
  intro x hx
  obtain ⟨admitted, calculated⟩ := point x hx
  have operandValues : (fun i => (fields i).core.realFunction x) = fun i => (value Y (args i) x : ℂ) := by
    funext i
    have here := (rooms i).2 hx
    exact (((fields i).core.realFunction_identity x here).symm.trans ((fields i).actual x here)).trans
      (congrArg (fun r : ℝ => (r : ℂ)) (reads i here))
  have realValue : (g (fun i => (value Y (args i) x : ℂ))).im = 0 := by
    apply real
    · rwa [← operandValues]
    · intro i
      exact Complex.ofReal_im _
  change K.realFunction x = ((g (fun i => (value Y (args i) x : ℂ))).re : ℂ)
  rw [calculated, operandValues]
  apply Complex.ext
  · rw [Complex.ofReal_re]
  · rw [Complex.ofReal_im, realValue]

#print axioms analyticStep_value_and_positive

end Hilbert16.CleanRoom.PacketFormula
