import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.IndependentDerivatives.SourceControls.ArithmeticBackstep
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DisplayedBackstep
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.OrdinaryCongruenceTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesCoefficientProduct
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesLater
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.IndependentDerivatives.SourceControls.ScaleTailProduction
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.PreparedSubtreeTail
import Hilbert16.OwningSymbols.Pending.ScaleProduct
import Hilbert16.OwningSymbols.Pending.TailCongr
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedMonomials
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesFunctions
/-! # Scale coefficients assembled from retained exponential and monomial tails -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
open Hilbert16.ExponentialMonomial Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A later monomial coefficient retaining its restricted Taylor tree.
See 04-calculus.tex:245–261,314–350,351–367. -/
def retainedMonomialCoef (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (γ : Space m)
    (hγ : ∀ j : Fin m, j.val < p.val → γ j = 0) : CoefTail C D p 0 :=
  ⟨_, retainedMonomialCore C D p hp γ hγ, retainedMonomialCore_keeps C D p hp γ hγ⟩

theorem retainedMonomialCoef_array (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (γ : Space m)
    (hγ : ∀ j : Fin m, j.val < p.val → γ j = 0)
    (sign : Bool) (ν : Retest.FlagExponent m) :
    ((retainedMonomialCoef C D p hp γ hγ).tail.atlas.tree.array sign).coeff ν =
      if ∀ (j : Fin m) (_ : j.val < p.val), exponentCoordinates m ν j = 0 then
        ((taylorTree C γ).array sign).coeff ν else 0 := by
  change (((retainedMonomialCore C D p hp γ hγ).atlas.tree.array sign).coeff ν) = _
  rw [retainedMonomialCore_atlas]
  exact (retainedMonomialTail_exists C D p hp γ hγ).choose_spec.2.2 sign ν

/-- The monomial factor in a dependent scale. -/
def retainedScaleMonomial (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) : CoefTail C D p 0 :=
  retainedMonomialCoef C D p hp (laterShiftExponent F l 1)
    (fun j hj => laterShiftExponent_early F l j 1 (Fin.le_iff_val_le_val.mpr (by omega)))

/-- The selected monomial has its own comparison at the earlier prefix.
Source: 04-calculus.tex:315–354,356–402,407–429. -/
theorem retainedScaleMonomial_sources (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) :
    CoefTailSourceControls (retainedScaleMonomial C D p l hp hl) :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num,
    retainedMonomialCore_sources C D p hp (laterShiftExponent F l 1)
      (fun j hj => laterShiftExponent_early F l j 1 (Fin.le_iff_val_le_val.mpr (by omega))),
    displayedMonomial_backstep C D p hp (laterShiftExponent F l 1)
      (fun j hj => laterShiftExponent_early F l j 1 (Fin.le_iff_val_le_val.mpr (by omega)))
      (monomialScaleData C (laterShiftExponent F l 1)).choose
      (monomialScaleData C (laterShiftExponent F l 1)).choose_spec.choose⟩

/-- The two actual coefficient sources supply the multiplier bounds.
Source: 04-calculus.tex:245–313,315–354,407–429. -/
theorem retainedScaleControl (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) :
    TailProductControl (retainedExpCoef C D p hp l).tail (retainedScaleMonomial C D p l hp hl).tail :=
  coefficientProductControl (retainedExpCoef_sources C D p hp l)
    (retainedScaleMonomial_sources C D p l hp hl)

/-- A scale coefficient with both formal factors fixed.
Source: 04-calculus.tex:245–313,315–354,407–429. -/
def retainedScaleCoef (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1)
    (hdep : l ∉ Set.range F.freeNode) : CoefTail C D p 0 :=
  let E := retainedExpCoef C D p hp l
  let M := retainedScaleMonomial C D p l hp hl
  let pay := retainedScaleControl C D p l hp hl
  ⟨_, retainedScaleProduct C D p l hp hl hdep E.tail M.tail pay,
    (retainedScaleProduct_spec C D p l hp hl hdep E.tail E.keeps M.tail M.keeps pay).1⟩

private theorem scaleSource_cast {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π π' : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    (h : π = π') (T : PacketTailCore C D p π g) (θ : PacketRequest m n k b → ℝ)
    (src : TailFactorTransport T θ) :
    TailFactorTransport (h ▸ T : PacketTailCore C D p π' g) θ := by
  cases h
  exact src

private theorem scaleBackstep_cast {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π π' : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    (h : π = π') (T : PacketTailCore C D p π g) (src : TailBackstepStable T) :
    TailBackstepStable (h ▸ T : PacketTailCore C D p π' g) := by
  cases h
  exact src

/-- The product factor passes through prefix transport and the scale
identity on the same determination. Source: 04-calculus.tex:315–354,407–429. -/
theorem retainedScaleCoef_sources (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1)
    (hdep : l ∉ Set.range F.freeNode) :
    CoefTailSourceControls (retainedScaleCoef C D p l hp hl hdep) := by
  let E := retainedExpCoef C D p hp l
  let M := retainedScaleMonomial C D p l hp hl
  let T := productTailCoreOf E.tail M.tail (fun _ => le_rfl) (fun _ => le_rfl)
    (retainedScaleControl C D p l hp hl)
  obtain ⟨θ, hθ, source, stable⟩ := coefTailProduct_source_controls E M (fun _ => le_rfl)
    (fun _ => le_rfl) (retainedExpCoef_sources C D p hp l)
    (retainedScaleMonomial_sources C D p l hp hl)
  have h00 : (0 : Space p.val) + 0 = 0 := add_zero 0
  have retained := congrTail_backstep (h := fun sign => bandScale C sign p l) (h00 ▸ T) hp
    (fun sign => (scaleProduct_spec C sign p l hdep hl).1)
    (fun sign => (scaleProduct_spec C sign p l hdep hl).2.1)
    (fun sign => (scaleProduct_spec C sign p l hdep hl).2.2)
    (scaleBackstep_cast h00 T stable)
  refine ⟨θ, hθ, ?_, retained⟩
  exact congrTail_factorTransport (g' := fun sign => bandScale C sign p l) (h00 ▸ T) hp
    (fun sign => (scaleProduct_spec C sign p l hdep hl).1)
    (fun sign => (scaleProduct_spec C sign p l hdep hl).2.1)
    (fun sign => (scaleProduct_spec C sign p l hdep hl).2.2)
    θ (scaleSource_cast h00 T θ source)

theorem retainedScaleCoef_array (C : PacketCore Tag F n b) (D : PacketData C)
    (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1)
    (hdep : l ∉ Set.range F.freeNode) :
    (retainedScaleCoef C D p l hp hl hdep).tail.atlas.tree.array =
      (retainedExpCoef C D p hp l).tail.atlas.tree.array *
      (retainedScaleMonomial C D p l hp hl).tail.atlas.tree.array :=
  (retainedScaleProduct_spec C D p l hp hl hdep
    (retainedExpCoef C D p hp l).tail (retainedExpCoef C D p hp l).keeps
    (retainedScaleMonomial C D p l hp hl).tail
    (retainedScaleMonomial C D p l hp hl).keeps (retainedScaleControl C D p l hp hl)).2

/-- The later scale with the retained coefficient. -/
def retainedScaleSeries (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (hl : i ≤ l)
    (hdep : l ∉ Set.range F.freeNode) : TailSeries C D i hi :=
  TailSeries.later (retainedScaleCoef C D (nextBand i hi) l (Nat.succ_pos _)
    (by have := Fin.le_iff_val_le_val.mp hl; simp only [nextBand]; omega) hdep)

/-- The later coefficient is reused at exponent zero and vanishes off
its support. Source: 04-calculus.tex:315–354,356–402,407–429. -/
theorem retainedScaleSeries_sources (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (hl : i ≤ l)
    (hdep : l ∉ Set.range F.freeNode) :
    TailSeriesSourceControls (retainedScaleSeries C D i hi l hl hdep) :=
  tailSeriesLater_source_controls (i := i) (hi := hi) _
    (retainedScaleCoef_sources C D (nextBand i hi) l (Nat.succ_pos _)
      (Nat.succ_le_succ (Fin.le_iff_val_le_val.mp hl)) hdep)

theorem retainedScaleSeries_same (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (hl : i ≤ l)
    (hdep : l ∉ Set.range F.freeNode) :
    SameFunctions (retainedScaleSeries C D i hi l hl hdep) (scaleSeries C D i hi l hl hdep) :=
  SameFunctions.later rfl

end Hilbert16.RetestCompatibility.DerivativePassive
