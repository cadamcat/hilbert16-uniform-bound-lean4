import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.HeldPreparationLists
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestCanonicalConstantSources
import Hilbert16.CleanRoom.Tools.RetestCanonicalProductSources
import Hilbert16.CleanRoom.Tools.RetestCanonicalSumSources
import Hilbert16.CleanRoom.Tools.RetestOperationalDerivative
import Hilbert16.CleanRoom.Tools.RetestOperationalPolynomial
import Hilbert16.CleanRoom.Tools.RetestOperationalSourceChoices
import Hilbert16.IndependentDerivatives.SourceControls.ArithmeticBackstep
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.ConstTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.ElementaryBackstep
import Hilbert16.IndependentDerivatives.SourceControls.NormalTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.IndependentDerivatives.SourceControls.ProductTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.SumTail
import Hilbert16.IndependentDerivatives.SourceControls.SumTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailAtlas
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.TailKeepsHeldDemands
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailDemandWords
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Operational coefficients with canonical joint source bounds -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols
open Set Classical Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives
open Hilbert16.InversePackets

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π π' : Space p.val}

/-- Coefficients whose actual source factors and canonical transitions
are paid by the same controlled family bounds. -/
structure CanonicalCoefficientTail (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) where
  coef : CoefTail C D p π
  theta : PacketRequest m n k b → ℝ
  positive : ∀ R, 0 < theta R
  transport : SourceTruncatedTailFactorTransport coef.tail theta
  stable : TailBackstepStable coef.tail
  readsWords : TailDemandReadsWords coef.tail

namespace CanonicalCoefficientTail

theorem factors (x : CanonicalCoefficientTail C D p π) : TailFactorTransport x.coef.tail x.theta := by
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨TB,origin,_⟩ := x.transport R hR hG W hW ι A E B K hK hside
  exact ⟨TB,origin⟩

def controlled (x : CanonicalCoefficientTail C D p 0) : ControlledCoefficientTail C D p :=
  ⟨x.coef,⟨x.theta,x.positive,x.factors,x.stable⟩⟩

def constant (π : Space p.val) (c : ℂ) : CanonicalCoefficientTail C D p π :=
  ⟨CoefTail.const C D p π c,fun _ => 1,fun _ => zero_lt_one,
    constTail_sourceTruncated C D p π c,constTail_backstep C D p π c,constTailCoreOf_readsWords c⟩

def add (x y : CanonicalCoefficientTail C D p π) : CanonicalCoefficientTail C D p π where
  coef := ⟨_,canonicalSumTail x.coef.tail y.coef.tail,
    sumTailCoreOf_keepsOrders x.coef.tail y.coef.tail x.coef.keeps y.coef.keeps⟩
  theta := fun R => min (x.theta (summandRequest x.coef.tail.atlas y.coef.tail.atlas R))
    (y.theta (summandRequest x.coef.tail.atlas y.coef.tail.atlas R))
  positive := fun _ => lt_min (x.positive _) (y.positive _)
  transport := canonicalSumTail_factorTransport x.coef.tail y.coef.tail x.theta y.theta x.factors y.factors
  stable := canonicalSumTail_backstep _ _ x.stable y.stable
  readsWords := sumTailCoreOf_readsWords _ _ x.readsWords y.readsWords

/-- The selected normalized product uses canonical transitions on both
fixed real exponent prefixes. -/
def mul (x : CanonicalCoefficientTail C D p π) (y : CanonicalCoefficientTail C D p π')
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l) : CanonicalCoefficientTail C D p (π + π') := by
  let X := normalTailCoreOf x.coef.tail
  let Y := normalTailCoreOf y.coef.tail
  have nx := (normalTailCoreOf_spec x.coef.tail).2.1
  have ny := (normalTailCoreOf_spec y.coef.tail).2.1
  have fx := normalTail_factorTransport x.coef.tail x.theta x.factors
  have fy := normalTail_factorTransport y.coef.tail y.theta y.factors
  let control := normalProductControl_of_origins nx ny fx fy
  let T := canonicalNormalProductTail X Y nx ny hπ hπ' control
  refine ⟨⟨_,T,(productTailCoreOf_spec x.coef.tail y.coef.tail hπ hπ' control).2 x.coef.keeps y.coef.keeps⟩,
    fun R => min (x.theta (factorRequest X.atlas Y.atlas true R)) (y.theta (factorRequest X.atlas Y.atlas false R)) / 2,
    fun R => div_pos (lt_min (x.positive _) (y.positive _)) (by norm_num),?_,?_,?_⟩
  · exact canonicalNormalProductTail_factorTransport X Y nx ny hπ hπ' x.theta y.theta fx fy
  · exact canonicalNormalProductTail_backstep X Y nx ny hπ hπ' control
      (normalTail_backstep _ x.stable) (normalTail_backstep _ y.stable)
  · exact normalProductTailCoreOf_readsWords X Y nx ny hπ hπ' control
      (normalTailCoreOf_readsWords x.readsWords) (normalTailCoreOf_readsWords y.readsWords)

def cast (h : π = π') (x : CanonicalCoefficientTail C D p π) : CanonicalCoefficientTail C D p π' := h ▸ x

theorem cast_fn (h : π = π') (x : CanonicalCoefficientTail C D p π) :
    (x.cast h).coef.fn = x.coef.fn := by subst h; rfl

theorem cast_array (h : π = π') (x : CanonicalCoefficientTail C D p π) :
    (x.cast h).coef.tail.atlas.tree.array = x.coef.tail.atlas.tree.array := by subst h; rfl

theorem add_array (x y : CanonicalCoefficientTail C D p π) :
    (x.add y).coef.tail.atlas.tree.array = x.coef.tail.atlas.tree.array + y.coef.tail.atlas.tree.array :=
  CoefTail.add_array x.coef y.coef

theorem mul_array (x : CanonicalCoefficientTail C D p π) (y : CanonicalCoefficientTail C D p π')
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l) :
    (x.mul y hπ hπ').coef.tail.atlas.tree.array = x.coef.tail.atlas.tree.array * y.coef.tail.atlas.tree.array :=
  CoefTail.mul_array x.coef y.coef hπ hπ' (tailProductControl_of_origins x.factors y.factors)

theorem mul_fn (x : CanonicalCoefficientTail C D p π) (y : CanonicalCoefficientTail C D p π')
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l) :
    (x.mul y hπ hπ').coef.fn = fun sign => liftedMul (x.coef.fn sign) (y.coef.fn sign) := rfl

/-- Every selected zero-prefix coefficient has its full actual later data. -/
theorem exists_laterData (x : CanonicalCoefficientTail C D p 0)
    (laws : x.coef.tail.KeepsHeldDemands) (planHeld : PlanKeepsHeld D) :
    Nonempty (LaterTailData C (operationalLaterTailAtlas x.coef.tail)) :=
  exists_source_truncated_later_tail_data C D p _ x.coef.tail laws x.readsWords planHeld x.stable
    (OperationalLaterTailData.supportedChoices_of_sourceTruncated x.coef.tail x.stable x.transport)

/-- A controlled independent derivative is again a coefficient with the
canonical joint source bound. -/
theorem exists_derivative (x : CanonicalCoefficientTail C D p 0)
    (slot : ComplexDerivativeSlot (n+k)) :
    ∃ y : CanonicalCoefficientTail C D p 0,
      y.coef.fn = (fun sign => liftedIndependentJet (x.coef.fn sign) [slot]) ∧
      (∀ sign, (y.coef.tail.atlas.tree.array sign).toHahnSeries =
        differentiatedArraySeries (Hilbert16.RetestCompatibility.DerivativePassive.retainedSymbols C D)
          slot sign (x.coef.tail.atlas.tree.array sign)) := by
  obtain ⟨y,θ,raw,array,pos,transport,stable,reads⟩ := x.controlled.exists_derivative slot
  exact ⟨⟨y,θ,pos,transport,stable,reads x.readsWords⟩,raw,array⟩

#print axioms add
#print axioms mul
#print axioms exists_laterData
#print axioms exists_derivative

end CanonicalCoefficientTail
end Hilbert16.OwningSymbols
