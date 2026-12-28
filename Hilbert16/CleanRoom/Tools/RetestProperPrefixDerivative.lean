import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestCanonicalCoefficientAlgebra
import Hilbert16.CleanRoom.Tools.RetestOriginalSubtreeCore
import Hilbert16.CleanRoom.Tools.RetestOriginalSubtreeFactors
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundReachable
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeBackstep
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.ElementaryBackstep
import Hilbert16.IndependentDerivatives.SourceControls.PrefixTail
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailDemandWords
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Independent derivatives of actual coefficients at arbitrary prefixes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols
open Set Classical Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest
  Hilbert16.IndependentDerivatives Hilbert16.InversePackets
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}

/-- The derivative of an extracted coefficient uses only the rates at
or after its own remaining flag depth. Earlier extracted factors are
not factors of the raw coefficient being differentiated. -/
def properPrefixDerivativeSeries (symbols : OwningDerivativeSymbols C) (slot : ComplexDerivativeSlot (n+k))
    (sign : Bool) (A : Hilbert16.Retest.CoefficientArray m (ComplexOrdinaryGerm b)) : HahnSeries (FlagExponent m) (ComplexOrdinaryGerm b) :=
  (slotDerivativeArray slot A).toHahnSeries + ∑ q : Fin m, if p ≤ q then
    (exponentWeightArray q A).toHahnSeries * ((symbols q slot).atlas.tree.array sign).toHahnSeries else 0

/-- The actual independent derivative of any source-controlled
coefficient at a proper prefix has a canonical selected full bound
and precisely the differentiated later series. -/
theorem exists_properPrefixDerivative (x : CoefTail C D p π)
    (θ : PacketRequest m n k b → ℝ) (positive : ∀ R, 0 < θ R)
    (transport : TailFactorTransport x.tail θ) (stable : TailBackstepStable x.tail)
    (reads : TailDemandReadsWords x.tail)
    (slot : ComplexDerivativeSlot (n+k)) :
    ∃ y : CanonicalCoefficientTail C D p π,
      y.coef.fn = (fun sign => liftedIndependentJet (x.fn sign) [slot]) ∧
      (∀ sign, (y.coef.tail.atlas.tree.array sign).toHahnSeries =
        properPrefixDerivativeSeries (p := p) (retainedSymbols C D) slot sign (x.tail.atlas.tree.array sign)) := by
  let T := prefixTailCoreOf x.tail
  have root := (prefixTailCoreOf_spec x.tail).1
  let σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot :=
    fun q _ => retainedSymbols C D q slot
  choose θs hposs sources back using (fun (q : Fin m) (_ : p ≤ q) => retainedSymbols_sources C D q slot)
  have sourceT : TailFactorTransport T θ := prefixTail_factorTransport x.tail θ transport
  let control := derivativeProductControl_of_origins T slot σ sourceT sources
  let Y := derivativeTailCoreOf T slot σ root control
  have keeps : Y.KeepsOrders := (derivativeTailCoreOf_spec T slot σ root control).2
    ((prefixTailCoreOf_spec x.tail).2.2 x.keeps)
    (fun q h R hR => (retainedOwningTail C D q slot).keeps R (TailRequest.toPrefix hR))
  let y : CoefTail C D p π := ⟨_,Y,keeps⟩
  let θ' := fun R => derivativeSourceMinimum T slot σ θ θs R / 2
  obtain ⟨pos,src⟩ := derivativeTail_source_controls T slot σ root θ θs positive hposs sourceT sources
  have backY : TailBackstepStable Y := derivativeTail_backstep T slot σ root control
    (prefixTail_backstep x.tail stable) back
  refine ⟨⟨y,θ',pos,src,backY,derivativeTailCoreOf_retained_readsWords x.tail slot root control reads⟩,rfl,?_⟩
  intro sign
  have series := (derivativeTailCoreOf_spec T slot σ root control).1 sign
  have array : T.atlas.tree.array sign = x.tail.atlas.tree.array sign := by
    apply Hilbert16.Retest.CoefficientArray.ext
    funext ν
    exact (prefixTailCoreOf_spec x.tail).2.1 sign ν
  rw [array] at series
  exact series

/-- Every further independent derivative of a canonical proper-prefix
coefficient retains canonical source controls as well. -/
theorem CanonicalCoefficientTail.exists_properDerivative (x : CanonicalCoefficientTail C D p π)
    (slot : ComplexDerivativeSlot (n+k)) :
    ∃ y : CanonicalCoefficientTail C D p π,
      y.coef.fn = (fun sign => liftedIndependentJet (x.coef.fn sign) [slot]) ∧
      (∀ sign, (y.coef.tail.atlas.tree.array sign).toHahnSeries =
        properPrefixDerivativeSeries (p := p) (retainedSymbols C D) slot sign (x.coef.tail.atlas.tree.array sign)) :=
  exists_properPrefixDerivative x.coef x.theta x.positive x.factors x.stable x.readsWords slot

/-- A direct actual first derivative of the original restricted raw
child, with canonical sources and full formal later derivatives. -/
theorem exists_originalSubtreeDerivative (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (π : Space p.val) (slot : ComplexDerivativeSlot (n+k)) :
    ∃ y : CanonicalCoefficientTail C D p π,
      y.coef.fn = (fun sign => liftedIndependentJet (C.raw sign ⟨p.castSucc,π⟩) [slot]) ∧
      (∀ sign, (y.coef.tail.atlas.tree.array sign).toHahnSeries = properPrefixDerivativeSeries
        (p := p) (retainedSymbols C D) slot sign ((originalSubtreeCore C D p hp π).atlas.tree.array sign)) := by
  let x : CoefTail C D p π := ⟨_,originalSubtreeCore C D p hp π,originalSubtreeCore_keeps C D p hp π⟩
  exact exists_properPrefixDerivative x (fun _ => 1) (fun _ => zero_lt_one)
    (originalSubtree_factorTransport C D p hp π) (originalSubtree_backstep C D p hp π)
    (originalSubtreeCore_readsWords C D p hp π) slot

#print axioms exists_properPrefixDerivative
#print axioms exists_originalSubtreeDerivative

end Hilbert16.OwningSymbols
