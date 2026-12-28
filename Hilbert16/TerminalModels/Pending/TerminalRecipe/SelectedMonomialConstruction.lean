import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.OrdinaryProducers.SameRoomDerivative
import Hilbert16.PacketCalculus.RealMonomial
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The real field of the selected current monomial

The actual monomial supplies its real field, exact packet data, selected
histories, evaluation map and canonical Taylor array before any refinement
or ordinary substitution is considered.
-/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The real operand of one actual current-monomial packet. Its selected core,
data and histories remain attached to that same packet.
Source: `04-calculus.tex:315–354`; `11-counting.tex:872–879`. -/
structure MonomialFieldConstruction {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (exponent : Space m) (M : MonomialPacket P.core exponent) where
  field : RealPacketField Tag F n b
  core : field.core = M.core
  data : HEq field.data M.data
  path_supply : HEq field.path_supply M.path_supply
  flag : SamePacketFlag P field
  value : ∀ x ∈ field.core.realDomain,
    field.value x = Real.exp (-∑ j, exponent j * P.scale x j)
  taylor_array : (Hilbert16.ExponentialMonomial.taylorTree P.core exponent).array =
    field.core.tree.array
  evaluationMap : PreparedPacketEvaluationMap P.core field.core

/-- Expose the selected monomial as an actual real field with its original
core, data and path supply, together with its canonical formal array.
Source: `04-calculus.tex:315–354`; `11-counting.tex:872–879`. -/
def canonicalMonomialConstruction {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (exponent : Space m) (M : MonomialPacket P.core exponent)
    (taylor_unit : M.formalUnit = Hilbert16.ExponentialMonomial.taylorUnit P.core exponent) :
    MonomialFieldConstruction P exponent M := by
  let val : Space (n + k) → ℝ :=
    fun x => Real.exp (-∑ j, exponent j * P.core.realScaleFunction x j)
  have hval : AnalyticOnNhd ℝ val P.core.realDomain := by
    intro x hx
    apply AnalyticAt.rexp'
    apply AnalyticAt.neg
    apply Finset.analyticAt_fun_sum
    intro j _
    exact analyticAt_const.mul
      (((ContinuousLinearMap.proj j : Space m →L[ℝ] ℝ).analyticAt _).comp
        (P.core.realScale_analytic x hx))
  let Q : RealPacketField Tag F n b :=
    { core := M.core
      data := M.data
      path_supply := M.path_supply
      value := val
      analytic := hval.mono M.actual.restriction.real_subset
      actual := by
        intro x hx
        rw [M.real_identity]
        simp only [Hilbert16.PacketCalculus.real_scale_complex, val, Complex.ofReal_exp,
          Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul] }
  have hflag : SamePacketFlag P Q :=
    Hilbert16.OrdinaryProducers.samePacketFlag_of_restriction P Q M.actual.restriction
      M.free_domain
  have hsub : Q.core.realDomain ⊆ P.core.realDomain := M.actual.restriction.real_subset
  have hQ_arr : (Hilbert16.ExponentialMonomial.taylorTree P.core exponent).array
      = Q.core.tree.array := by
    funext sign
    apply Hilbert16.Retest.CoefficientArray.toHahnSeries_injective
    rw [Hilbert16.ExponentialMonomial.taylorTree_formal P.core exponent sign]
    have h1 := M.formal sign
    rw [taylor_unit] at h1
    exact h1.symm
  refine
    { field := Q
      core := rfl
      data := HEq.rfl
      path_supply := HEq.rfl
      flag := hflag
      value := ?_
      taylor_array := hQ_arr
      evaluationMap := M.evaluationMap }
  intro x hx
  change val x = _
  simp only [val, ← RealPacketField.scale_eq_realScale P (hsub hx)]

end Hilbert16.TerminalModels.TerminalRecipe
