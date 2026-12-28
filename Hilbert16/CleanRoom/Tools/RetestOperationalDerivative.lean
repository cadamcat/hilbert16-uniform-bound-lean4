import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.Tools.RetestOperationalPolynomial
import Hilbert16.CleanRoom.Tools.RetestOperationalPolynomialValues
import Hilbert16.CleanRoom.Tools.RetestOperationalSourceChoices
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundReachable
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeBackstep
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.ElementaryBackstep
import Hilbert16.IndependentDerivatives.SourceControls.PrefixTail
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailAtlas
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.Pending.TailKeepsHeldDemands
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailDemandWords
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Exact operational derivatives with the selected owning symbols -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols.ControlledCoefficientTail
open Set Classical Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest
  Hilbert16.IndependentDerivatives Hilbert16.InversePackets
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}

/-- Every operational coefficient derivative uses the same canonical
owning symbols and retains a single jointly controlled source choice.
Its actual final source truncations qualify it for full later data. -/
theorem exists_derivative (x : ControlledCoefficientTail C D p)
    (slot : ComplexDerivativeSlot (n+k)) :
    ∃ (y : CoefTail C D p 0) (θ : PacketRequest m n k b → ℝ),
      y.fn = (fun sign => liftedIndependentJet (x.coef.fn sign) [slot]) ∧
      (∀ sign, (y.tail.atlas.tree.array sign).toHahnSeries =
        differentiatedArraySeries (retainedSymbols C D) slot sign (x.coef.tail.atlas.tree.array sign)) ∧
      (∀ R, 0 < θ R) ∧ SourceTruncatedTailFactorTransport y.tail θ ∧ TailBackstepStable y.tail ∧
      (TailDemandReadsWords x.coef.tail → TailDemandReadsWords y.tail) := by
  let T := prefixTailCoreOf x.coef.tail
  have root := (prefixTailCoreOf_spec x.coef.tail).1
  let σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot :=
    fun q _ => retainedSymbols C D q slot
  obtain ⟨θx,hposx,sourcex,backx⟩ := x.controls
  choose θs hposs sources back using (fun (q : Fin m) (_ : p ≤ q) => retainedSymbols_sources C D q slot)
  have sourceT : TailFactorTransport T θx := prefixTail_factorTransport x.coef.tail θx sourcex
  let control := derivativeProductControl_of_origins T slot σ sourceT sources
  let Y := derivativeTailCoreOf T slot σ root control
  have keeps : Y.KeepsOrders := (derivativeTailCoreOf_spec T slot σ root control).2
    ((prefixTailCoreOf_spec x.coef.tail).2.2 x.coef.keeps)
    (fun q h R hR => (retainedOwningTail C D q slot).keeps R (TailRequest.toPrefix hR))
  let y : CoefTail C D p 0 := ⟨_,Y,keeps⟩
  let θ := fun R => derivativeSourceMinimum T slot σ θx θs R / 2
  obtain ⟨positive,transport⟩ := derivativeTail_source_controls T slot σ root θx θs hposx hposs sourceT sources
  have backY : TailBackstepStable Y := derivativeTail_backstep T slot σ root control
    (prefixTail_backstep x.coef.tail backx) back
  refine ⟨y,θ,rfl,?_,positive,transport,backY,
    derivativeTailCoreOf_retained_readsWords x.coef.tail slot root control⟩
  intro sign
  have series := (derivativeTailCoreOf_spec T slot σ root control).1 sign
  change (Y.atlas.tree.array sign).toHahnSeries = _
  rw [series]
  have array : T.atlas.tree.array sign = x.coef.tail.atlas.tree.array sign := by
    apply CoefficientArray.ext
    funext ν
    exact (prefixTailCoreOf_spec x.coef.tail).2.1 sign ν
  rw [array]
  unfold differentiatedArraySeries
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  split_ifs with h
  · rfl
  · have weight : exponentWeightArray q (x.coef.tail.atlas.tree.array sign) = 0 := by
      apply CoefficientArray.ext
      funext ν
      by_cases zero : (x.coef.tail.atlas.tree.array sign).coeff ν = 0
      · change _ * (x.coef.tail.atlas.tree.array sign).coeff ν = 0
        rw [zero,mul_zero]
      · have early : q.val < p.val := lt_of_not_ge h
        have exp := x.coef.tail.prefix_support sign ν zero q early
        change ComplexOrdinaryGerm.ofFun (fun _ => (exponentCoordinates m ν q : ℂ)) analyticAt_const *
          (x.coef.tail.atlas.tree.array sign).coeff ν = 0
        have z : ComplexOrdinaryGerm.ofFun (x := b)
            (fun _ => (exponentCoordinates m ν q : ℂ)) analyticAt_const = 0 := by
          apply Subtype.ext
          rw [exp]
          rfl
        rw [z,zero_mul]
    rw [weight,CoefficientArray.toHahnSeries_zero,zero_mul]

/-- The selected derivative is itself an actual controlled operational
coefficient, available for further successive differentiations. -/
theorem exists_derivative_controlled (x : ControlledCoefficientTail C D p)
    (slot : ComplexDerivativeSlot (n+k)) (reads : TailDemandReadsWords x.coef.tail) :
    ∃ y : ControlledCoefficientTail C D p,
      y.coef.fn = (fun sign => liftedIndependentJet (x.coef.fn sign) [slot]) ∧
      (∀ sign, (y.coef.tail.atlas.tree.array sign).toHahnSeries =
        differentiatedArraySeries (retainedSymbols C D) slot sign (x.coef.tail.atlas.tree.array sign)) ∧
      (y.coef.tail.KeepsHeldDemands → PlanKeepsHeld D →
        Nonempty (LaterTailData C (operationalLaterTailAtlas y.coef.tail))) := by
  obtain ⟨y,θ,raw,array,pos,transport,stable,words⟩ := exists_derivative x slot
  have factors : TailFactorTransport y.tail θ := by
    intro R hR hG W hW ι A E B K hK hside
    obtain ⟨TB,origin,_⟩ := transport R hR hG W hW ι A E B K hK hside
    exact ⟨TB,origin⟩
  refine ⟨⟨y,⟨θ,pos,factors,stable⟩⟩,raw,array,fun laws planHeld => ?_⟩
  exact exists_source_truncated_later_tail_data C D p _ y.tail laws (words reads) planHeld stable
    (OperationalLaterTailData.supportedChoices_of_sourceTruncated y.tail stable transport)

#print axioms exists_derivative_controlled

end Hilbert16.OwningSymbols.ControlledCoefficientTail
