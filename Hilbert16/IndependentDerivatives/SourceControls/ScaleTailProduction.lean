import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.IndependentDerivatives.SourceControls.ArithmeticBackstep
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DisplayedBackstep
import Hilbert16.IndependentDerivatives.SourceControls.ExponentialTailProduction
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeCore
import Hilbert16.IndependentDerivatives.SourceControls.MonomialTailProduction
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.OrdinaryCongruenceTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesCoefficientCast
import Hilbert16.IndependentDerivatives.SourceControls.ProductTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.ScaleProduct
import Hilbert16.OwningSymbols.Pending.TailCongr
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Current scale tails with retained original sources

Source: 03-separation.tex:174–204; 04-calculus.tex:315–354,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
  Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Construct the scale tail from its certified background exponential and
later monomial, retaining the literal product through prefix equality and
congruence. Its positive factor precedes each controlled family. The original finite formulas are retained on longer
backward intervals, 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,315–354,356–402. -/
theorem scaleTail_with_source_controls
    (C : PacketCore Tag F n b) (D : PacketData C) (p l : Fin m)
    (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) (hdep : l ∉ Set.range F.freeNode) :
    ∃ T : PacketTailCore C D p 0 (fun sign => bandScale C sign p l),
      T.KeepsOrders ∧ ∃ theta : PacketRequest m n k b → ℝ,
        (∀ R, 0 < theta R) ∧ TailFactorTransport T theta ∧ TailBackstepStable T := by
  obtain ⟨T₁, hT₁, theta₁, hpositive₁, hfactor₁, stable₁⟩ :=
    expBackgroundTail_with_source_controls C D p hp l
  obtain ⟨scaleCoeff, scaleRep, hT₂, hfactor₂, _⟩ := laterMonomialTail_with_source_controls
    C D p hp (laterShiftExponent F l 1)
    (fun j hj => laterShiftExponent_early F l j 1
      (Fin.le_iff_val_le_val.mpr (by omega)))
  let T₂ := displayedMonomialTailCoreOf C D p hp (laterShiftExponent F l 1)
    (fun j hj => laterShiftExponent_early F l j 1
      (Fin.le_iff_val_le_val.mpr (by omega))) scaleCoeff scaleRep
  have hfactor₂' : TailFactorTransport T₂ (fun _ => (1 / 2 : ℝ)) := by
    intro R hR hG W hW ι A E B K hK hside
    obtain ⟨TB, hTB, _⟩ := hfactor₂ R hR hG W hW ι A E B K hK hside
    exact ⟨TB, hTB⟩
  let x : CoefTail C D p 0 := ⟨_, T₁, hT₁⟩
  let y : CoefTail C D p 0 := ⟨_, T₂, hT₂⟩
  have paid : TailProductControl x.tail y.tail := tailProductControl_of_origins hfactor₁ hfactor₂'
  let thetaProduct : PacketRequest m n k b → ℝ := fun R =>
    min (theta₁ (factorRequest (normalTailCoreOf T₁).atlas (normalTailCoreOf T₂).atlas true R))
      (1 / 2 : ℝ) / 2
  have hproduct : CoefTailSourceControls (productCoefOf x y (fun _ => le_rfl) (fun _ => le_rfl) paid) := by
    refine ⟨thetaProduct, ?_, ?_, ?_⟩
    · intro R
      exact div_pos (lt_min (hpositive₁ _) (by norm_num)) (by norm_num)
    · exact productCoefOf_factorTransport x y (fun _ => le_rfl) (fun _ => le_rfl)
        theta₁ (fun _ => (1 / 2 : ℝ)) hfactor₁ hfactor₂'
    · exact productTail_backstep T₁ T₂ (fun _ => le_rfl) (fun _ => le_rfl) paid stable₁
        (displayedMonomial_backstep C D p hp (laterShiftExponent F l 1)
          (fun j hj => laterShiftExponent_early F l j 1
            (Fin.le_iff_val_le_val.mpr (by omega))) scaleCoeff scaleRep)
  have h00 : (0 : Space p.val) + 0 = 0 := add_zero 0
  let z := (productCoefOf x y (fun _ => le_rfl) (fun _ => le_rfl) paid).cast h00
  obtain ⟨theta, hpositive, hfactor, stable⟩ := coefTailCast_source_controls h00 _ hproduct
  have hg : ∀ sign, LiftedGermEquiv (z.fn sign) (bandScale C sign p l) := by
    intro sign
    dsimp only [z]
    rw [CoefTail.cast_fn]
    exact (scaleProduct_spec C sign p l hdep hl).1
  have hind := fun sign => (scaleProduct_spec C sign p l hdep hl).2.1
  have hform := fun sign => (scaleProduct_spec C sign p l hdep hl).2.2
  refine ⟨congrTailCoreOf z.tail hp hg hind hform,
    (congrTailCoreOf_spec z.tail hp hg hind hform).2 z.keeps,
    theta, hpositive, ?_, congrTail_backstep z.tail hp hg hind hform stable⟩
  exact congrTail_factorTransport z.tail hp hg hind hform theta hfactor

/-- Select the scale tail together with its source supplier before erasing
that supplier from the coefficient record.
See 04-calculus.tex:314–350,363–385,407–429. -/
def scaleCoefOf (C : PacketCore Tag F n b) (D : PacketData C) (p l : Fin m)
    (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) (hdep : l ∉ Set.range F.freeNode) :
    CoefTail C D p 0 where
  fn := fun sign => bandScale C sign p l
  tail := (scaleTail_with_source_controls C D p l hp hl hdep).choose
  keeps := (scaleTail_with_source_controls C D p l hp hl hdep).choose_spec.1

/-- The actual selected scale coefficient retains its paired full source
bounds with a positive request factor, before any family is chosen. -/
theorem scaleCoefOf_source_controls (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1)
    (hdep : l ∉ Set.range F.freeNode) :
    CoefTailSourceControls (scaleCoefOf C D p l hp hl hdep) :=
  (scaleTail_with_source_controls C D p l hp hl hdep).choose_spec.2

end Hilbert16.IndependentDerivatives
