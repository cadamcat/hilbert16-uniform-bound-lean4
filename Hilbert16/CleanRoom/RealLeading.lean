import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The real analytic germ of a positive slot -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- On a fixed ordinary slice the normalized values are real.
Their limit is the selected holomorphic representative evaluated
at that same real point, so its imaginary part vanishes locally.
Source: `03-separation.tex:228–253`, `04-calculus.tex:561–586`. -/
theorem Target.real_germ (P : RealPacketField T F n b) (A : PacketRegimeWitness P.core)
    {R : PacketRequest m n k b} {ν : Retest.FlagExponent m}
    (conv : ∀ Q : PacketTargets P.core R, Tendsto
      (fun a => Q.normalizedValue ν a - Q.coefficientValue ν a) atTop (𝓝 0)) :
    ∃ (g : Space n → ℝ) (analytic : AnalyticAt ℝ g b),
      (P.core.tree.array true).coeff ν = realCoefficientGerm g analytic := by
  let c := (P.core.tree.array true).coeff ν
  let f := ComplexOrdinaryGerm.representative c
  let G := fun t : Space n => (f t).re
  have analytic : AnalyticAt ℝ G b :=
    (Complex.reCLM.analyticAt _).comp (ComplexOrdinaryGerm.analytic_representative c)
  let ref := P.core.coefficient true (exponentCoordinates m ν)
  have heq : ∀ᶠ t in 𝓝 b, f t = ref.value (fun j => (t j : ℂ)) :=
    Germ.coe_eq.mp ((ComplexOrdinaryGerm.germ_representative c).trans
      (show ((fun t : Space n => ref.value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) = c.val
        from ref.coefficient_germ.trans (by rw [exponentOfCoordinates_coordinates])).symm)
  refine ⟨G,analytic,?_⟩
  apply Subtype.ext
  change c.val = ((fun t => (G t : ℂ)) : Germ (𝓝 b) ℂ)
  rw [← ComplexOrdinaryGerm.germ_representative c]
  apply Germ.coe_eq.mpr
  filter_upwards [heq, Target.nearby P.core A R] with t same h
  obtain ⟨s,_,Q,points⟩ := h
  have fixed (a : ℕ) : Q.coefficientValue ν a = f t := by
    simp only [PacketTargets.coefficientValue,points,Fin.append_left,same,ref]
  have lim : Tendsto (Q.normalizedValue ν) atTop (𝓝 (f t)) := by
    have tend := (conv Q).add_const (f t)
    simpa only [fixed,sub_add_cancel,zero_add] using tend
  have zero : (f t).im = 0 := by
    have imag := (Complex.continuous_im.tendsto _).comp lim
    apply tendsto_nhds_unique imag
    exact tendsto_const_nhds.congr fun a => (Target.normalized_real (P := P) Q ν a).symm
  exact Complex.ext rfl (zero.trans (Complex.ofReal_im _).symm)

/-- Positivity and the leading comparison identify both
determinations at order zero, including the case of absent
zero coefficient. Source: `04-calculus.tex:561–586`. -/
theorem real_zero_coefficient (P : RealPacketField T F n b) (A : PacketRegimeWitness P.core)
    (pos : P.Positive) (leading : ¬ P.core.tree.array.IsZero → LeadingSeparation P.core) :
    ∃ (g : Space n → ℝ) (analytic : AnalyticAt ℝ g b),
      ∀ sign, (P.core.tree.array sign).coeff 0 = realCoefficientGerm g analytic := by
  have absent (hz : ∀ sign, (P.core.tree.array sign).coeff 0 = 0) :
      ∃ (g : Space n → ℝ) (analytic : AnalyticAt ℝ g b),
        ∀ sign, (P.core.tree.array sign).coeff 0 = realCoefficientGerm g analytic := by
    refine ⟨fun _ => 0, analyticAt_const, fun sign => ?_⟩
    rw [hz sign]
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun _ => Complex.ofReal_zero.symm
  by_cases zero : P.core.tree.array.IsZero
  · exact absent fun sign => zero sign 0
  obtain ⟨ν,⟨sg,nonzero⟩,first,pair,compare⟩ := leading zero
  have nonneg : 0 ≤ ν := le_of_not_gt fun lt => nonzero (pos sg ν lt)
  rcases nonneg.eq_or_lt with same | lt
  · subst ν
    obtain ⟨_,_,_,conv⟩ := compare (PacketRequest.nonempty m n k b).some
    obtain ⟨g,hg,eq⟩ := Target.real_germ P A conv
    refine ⟨g,hg,?_⟩
    intro sign
    cases sign
    · exact pair.symm.trans eq
    · exact eq
  · exact absent fun sign => first sign _ lt

#print axioms Target.real_germ
#print axioms real_zero_coefficient

end Hilbert16.CleanRoom
