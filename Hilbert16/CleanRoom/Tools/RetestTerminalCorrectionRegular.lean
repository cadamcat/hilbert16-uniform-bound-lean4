import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RealCentralDerivative
import Hilbert16.CleanRoom.Tools.RetestTerminalCorrectionAtoms
import Hilbert16.CleanRoom.Tools.RetestTerminalIdentityTaylor
import Hilbert16.CleanRoom.Tools.RetestTerminalUnknownJets
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalModels.RealFactorCharts
/-! # The regular ordinary Jacobian of the terminal coefficient formula -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical ContinuousLinearMap Hilbert16.ImplicitRoots Hilbert16.TerminalModels
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  (P : OrdinaryImplicitProblem Tag F n q b u) (sign : Bool) (j : Fin m)
  (last : owningTailStart j = Fin.last m)

/-- On holomorphic ordinary functions the first unknown Wirtinger
jet is the corresponding independent real-direction derivative. -/
theorem unknownWirtingerJet_first {f : ComplexSpace q → ℂ} {z : ComplexSpace q}
    (analytic : AnalyticAt ℂ f z) (l : Fin q) :
    unknownWirtingerJet [l] f z = complexIndependentJet [(l,false)] f z := by
  have single : Pi.single l Complex.I = Complex.I • (Pi.single l (1 : ℂ) : ComplexSpace q) := by
    funext r
    by_cases same : r = l <;> simp [same,Pi.single_apply]
  simp only [unknownWirtingerJet,complexIndependentJet,if_false]
  rw [analytic.differentiableAt.fderiv_restrictScalars ℝ,coe_restrictScalars',single,map_smul,smul_eq_mul]
  have i2 := Complex.I_mul_I
  calc
    _ = (1 / 2 : ℂ) * (fderiv ℂ f z (Pi.single l 1) -
      (Complex.I * Complex.I) * fderiv ℂ f z (Pi.single l 1)) := by ring
    _ = _ := by rw [i2]; ring_nf; simp

/-- The actual terminal Jacobian entries are the complexifications
of the given independent ordinary real limiting Jacobian. -/
theorem terminalOwningMatrix_entry (i l : Fin q) :
    terminalOwningMatrix P sign j last (fun r => ((Fin.append b u r : ℝ) : ℂ)) i l =
      (fderiv ℝ (fun x => P.limitingEquation (Fin.append b x)) u (Pi.single l 1) i : ℂ) := by
  let C := terminalEquationFactor P sign j last 0 i
  let t : ComplexSpace n := fun r => (b r : ℂ)
  let x : ComplexSpace q := fun r => (u r : ℂ)
  let f : ComplexSpace q → ℂ := fun w => C.value (Fin.append t w)
  let g : Space q → ℝ := fun w => P.limitingEquation (Fin.append b w) i
  have atBase : Fin.append t x = fun r => ((Fin.append b u r : ℝ) : ℂ) := by
    funext r
    induction r using Fin.addCases <;> simp [t,x]
  have mem : Fin.append t x ∈ C.domain := atBase.symm ▸ C.contains_germ
  have appendC : AnalyticAt ℂ (fun w : ComplexSpace q => Fin.append t w) x := by
    simpa only [Function.comp_def,appendL_apply] using
      ((appendL ℂ ℂ n q).analyticAt (t,x)).comp (analyticAt_const.prod analyticAt_id)
  have appendR : AnalyticAt ℝ (fun w : Space q => Fin.append b w) u := by
    simpa only [Function.comp_def,appendL_apply] using
      ((appendL ℝ ℝ n q).analyticAt (b,u)).comp (analyticAt_const.prod analyticAt_id)
  have hf : AnalyticAt ℂ f x := (C.analytic _ mem).comp appendC
  have global := P.limiting_analytic.comp appendR
  have hg : AnalyticAt ℝ g u := ((ContinuousLinearMap.proj i : Space q →L[ℝ] ℝ).analyticAt _).comp global
  have coeff : ((P.equation i).tree.array sign).coeff (exponentOfCoordinates m
    ((PacketLabel.child j 0 0).terminalExponent last)) = ((P.equation i).tree.array sign).coeff 0 := by
    rw [terminalExponent_zeroPrefix last]
    have zero : Function.update (0 : Space m) j 0 = 0 := Function.update_eq_self _ _
    rw [zero,exponentOfCoordinates_zero]
  have same : (fun z : Space (n+q) => C.value (fun r => (z r : ℂ))) =ᶠ[𝓝 (Fin.append b u)]
      fun z => (P.limitingEquation z i : ℂ) := by
    apply Germ.coe_eq.mp
    change ((fun z : Space (n+q) => C.value (fun r => (z r : ℂ))) : Germ (𝓝 (Fin.append b u)) ℂ) = _
    rw [C.coefficient_germ,coeff,← P.zero_coefficient i sign]
    rfl
  have aligned : f ∘ complexifyLinear q =ᶠ[𝓝 u] Complex.ofReal ∘ g := by
    have tend : Tendsto (fun w : Space q => Fin.append b w) (𝓝 u) (𝓝 (Fin.append b u)) :=
      appendR.continuousAt
    filter_upwards [same.comp_tendsto tend] with w hw
    have read : Fin.append t (complexifyLinear q w) = fun r => ((Fin.append b w r : ℝ) : ℂ) := by
      funext r
      induction r using Fin.addCases <;> simp [t,complexifyLinear_apply,Hilbert16.Blueprint.complexify]
    change C.value (Fin.append t (complexifyLinear q w)) = (P.limitingEquation (Fin.append b w) i : ℂ)
    rwa [read]
  have read := Hilbert16.CleanRoom.realDirectionalJet_of_germ
    (f := f) (g := g) (x := u) (by exact hf.differentiableAt.restrictScalars (𝕜 := ℝ)) hg.differentiableAt aligned l
  have row : fderiv ℝ g u = (ContinuousLinearMap.proj i : Space q →L[ℝ] ℝ).comp
    (fderiv ℝ (fun w => P.limitingEquation (Fin.append b w)) u) :=
    ((ContinuousLinearMap.proj i : Space q →L[ℝ] ℝ).hasFDerivAt.comp _ global.differentiableAt.hasFDerivAt).fderiv
  change terminalUnknownJet [l] C.value (fun r => ((Fin.append b u r : ℝ) : ℂ)) = _
  rw [← atBase,terminalUnknownJet_append C.domain_open C.analytic [l] t x mem]
  change unknownWirtingerJet [l] f x = _
  rw [unknownWirtingerJet_first hf]
  change complexIndependentJet [(l,false)] f (complexifyLinear q u) = _
  rw [read,row,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]

/-- Regularity of the given real limiting equation makes the ordinary
complex zero-child matrix nonsingular at the base. -/
theorem terminalOwningMatrix_regular :
    (terminalOwningMatrix P sign j last (fun r => ((Fin.append b u r : ℝ) : ℂ))).det ≠ 0 := by
  let J := fderiv ℝ (fun x => P.limitingEquation (Fin.append b x)) u
  let M : Matrix (Fin q) (Fin q) ℝ := fun i l => J (Pi.single l 1) i
  have mat : terminalOwningMatrix P sign j last (fun r => ((Fin.append b u r : ℝ) : ℂ)) =
      M.map Complex.ofReal := by
    ext i l
    exact terminalOwningMatrix_entry P sign j last i l
  have act (v : Space q) : M.mulVec v = J v := by
    funext i
    have expand : (∑ l : Fin q, v l • (Pi.single l 1 : Space q)) = v := by
      funext l
      rw [Finset.sum_apply,Finset.sum_eq_single l]
      · simp
      · intro r _ ne
        simp [Pi.single_apply,Ne.symm ne]
      · simp
    conv_rhs => rw [← expand]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,M]
    apply Finset.sum_congr rfl
    intro l _
    exact mul_comm _ _
  have inj : Function.Injective M.mulVec := by
    intro v w eq
    exact P.limiting_regular.1 ((act v).symm.trans (eq.trans (act w)))
  have unit : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp inj
  have ne : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp unit).ne_zero
  rw [mat]
  change (Complex.ofRealHom.mapMatrix M).det ≠ 0
  rw [← Complex.ofRealHom.map_det]
  change (M.det : ℂ) ≠ 0
  exact_mod_cast ne

#print axioms terminalOwningMatrix_entry
#print axioms terminalOwningMatrix_regular

end Hilbert16.Blueprint
