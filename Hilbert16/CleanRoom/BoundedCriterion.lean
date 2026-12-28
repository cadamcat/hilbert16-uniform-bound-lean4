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
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.EliminationCenterPackages.Pending.FlagMonomialDecay
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The real boundedness criterion for positivity of a raw scalar -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {R : PacketRequest m n k b}
  {ν : Retest.FlagExponent m}

theorem Target.negative_tends_zero (Q : PacketTargets P.core R)
    (neg : ν < 0) {M : ℝ} (bounded : ∀ᶠ a in atTop, |P.value (Q.point a)| ≤ M) :
    Tendsto (Q.normalizedValue ν) atTop (𝓝 0) := by
  have decay := Hilbert16.EliminationCenterPackages.flag_monomial_tendsto_zero
    Q.flag (-ν) (neg_pos.mpr neg)
  have exponents : exponentCoordinates m (-ν) = -exponentCoordinates m ν := by
    have eq := negate_order (exponentCoordinates m ν)
    rw [exponentOfCoordinates_coordinates] at eq
    rw [← eq, exponentCoordinates_ofCoordinates]
  apply squeeze_zero_norm' _ (by simpa only [zero_mul] using decay.mul_const M)
  filter_upwards [bounded] with a ha
  rw [Target.normalized (P := P), Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  simpa only [exponents, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg] using
    mul_le_mul_of_nonneg_left ha
      (Real.exp_nonneg (∑ j, exponentCoordinates m ν j * Q.flag.scale a j))

/-- If a negative exponent were first, its nonzero analytic
coefficient would vanish at every ordinary point near the base.
The bound is used only along the free inputs of the given regime.
Source: `04-calculus.tex:561–566,607–615`. -/
theorem positive_of_local_bound (P : RealPacketField T F n b) (A : PacketRegimeWitness P.core)
    (bounded : PacketFormula.BoundedNear A.point b P.value)
    (leading : ¬ P.core.tree.array.IsZero → LeadingSeparation P.core) : P.Positive := by
  by_cases zero : P.core.tree.array.IsZero
  · exact fun sign μ _ => zero sign μ
  obtain ⟨ν,⟨sg,nonzero⟩,first,pair,compare⟩ := leading zero
  suffices 0 ≤ ν from fun sign μ hμ => first sign μ (hμ.trans_le this)
  by_contra! neg
  obtain ⟨r,M,hr,_,bound⟩ := bounded
  obtain ⟨Q,_,_,conv⟩ := compare (PacketRequest.nonempty m n k b).some
  let c := P.core.coefficient true (exponentCoordinates m ν)
  have germ : ((fun t : Space n => c.value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) = 0 := by
    apply Germ.coe_eq.mpr
    filter_upwards [Target.nearby P.core A Q, ball_mem_nhds b hr] with t available ht
    obtain ⟨s,hs,S,eq⟩ := available
    have small : ∀ᶠ a in atTop, |P.value (S.point a)| ≤ M := by
      filter_upwards [hs.tendsto_atTop.eventually bound] with a hb
      rw [eq]
      exact hb t ht
    have value := (Target.negative_tends_zero S neg small).sub (conv S)
    have lim : Tendsto (fun _ : ℕ => c.value (fun j => (t j : ℂ))) atTop (𝓝 0) := by
      rw [sub_zero] at value
      apply value.congr
      intro a
      rw [sub_sub_cancel]
      simp only [PacketTargets.coefficientValue,eq,Fin.append_left,c]
    exact tendsto_nhds_unique tendsto_const_nhds lim
  have vanished : (P.core.tree.array true).coeff ν = 0 := by
    apply Subtype.ext
    have eq := c.coefficient_germ.symm.trans germ
    rw [exponentOfCoordinates_coordinates] at eq
    exact eq
  apply nonzero
  cases sg
  · exact pair.symm.trans vanished
  · exact vanished

#print axioms Target.negative_tends_zero
#print axioms positive_of_local_bound

end Hilbert16.CleanRoom
