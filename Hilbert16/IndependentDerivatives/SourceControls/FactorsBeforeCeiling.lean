import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficientSeries
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.BandRootFactors
import Hilbert16.IndependentDerivatives.SourceControls.BandSourceFactors
import Hilbert16.IndependentDerivatives.SourceControls.ConstTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficientSeries
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTailItems
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.FiniteSumCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.InstalledProductTransport
import Hilbert16.IndependentDerivatives.SourceControls.InstalledSumTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.BandFactorMinimum
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.IndependentDerivatives.SourceControls.ZeroTailTransport
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandTailItems
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailAlgebraItems
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
/-! # Source factors fixed before the angular ceiling -/

set_option autoImplicit false

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π π' : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}

/-- Two numerical readings of a finite request have the same source
factor when they agree before the ceiling.
Source: `03-separation.tex:91–112,174–204`; `04-calculus.tex:34–77,407–432`. -/
def SourceFactorBeforeCeiling (factor : PacketRequest m n k b → ℝ) : Prop :=
  ∀ R R', R.SameBeforeCeiling R' → factor R = factor R'

/-- The literal tail has a positive source factor fixed before the
ceiling and paid by its selected full bounds. -/
def TailFactorsBeforeCeiling (T : PacketTailCore C D p π g) : Prop :=
  ∃ factor : PacketRequest m n k b → ℝ,
    (∀ R, 0 < factor R) ∧ SourceFactorBeforeCeiling factor ∧ TailFactorTransport T factor

/-- A positive constant factor supplies the same bound in every
numerical reading of the request. -/
theorem TailFactorsBeforeCeiling.of_constant {T : PacketTailCore C D p π g} {c : ℝ} (positive : 0 < c)
    (factor : TailFactorTransport T (fun _ => c)) : TailFactorsBeforeCeiling T :=
  ⟨fun _ => c, fun _ => positive, fun _ _ _ => rfl, factor⟩

theorem TailFactorsBeforeCeiling.zero (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) :
    TailFactorsBeforeCeiling (CoefTail.zero C D p π).tail :=
  .of_constant one_pos (coefTailZero_factorTransport C D p π)

theorem TailFactorsBeforeCeiling.const (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) (c : ℂ) :
    TailFactorsBeforeCeiling (CoefTail.const C D p π c).tail :=
  .of_constant one_pos (constCoef_factorTransport C D p π c)

/-- A finite sum keeps its factor when the summand requests vary only
in the numerical controls chosen after the ceiling. -/
theorem finiteSumSourceFactor_beforeCeiling (xs : List (CoefTail C D p π))
    (factor : CoefTail C D p π → PacketRequest m n k b → ℝ)
    (fixed : ∀ x ∈ xs, SourceFactorBeforeCeiling (factor x)) :
    SourceFactorBeforeCeiling (finiteSumSourceFactor C D p π factor xs) := by
  induction xs with
  | nil => exact fun _ _ _ => rfl
  | cons x xs ih =>
    intro R R' same
    have summands := sameBeforeCeiling_summandRequest x.tail.atlas (finiteSumCoefOf C D p π xs).tail.atlas same
    simp only [finiteSumSourceFactor, fixed x List.mem_cons_self _ _ summands,
      ih (fun y hy => fixed y (List.mem_cons_of_mem _ hy)) _ _ summands]

theorem TailFactorsBeforeCeiling.sum (xs : List (CoefTail C D p π))
    (fixed : ∀ x ∈ xs, TailFactorsBeforeCeiling x.tail) : TailFactorsBeforeCeiling (CoefTail.sum xs).tail := by
  classical
  let factor (x : CoefTail C D p π) := if h : x ∈ xs then (fixed x h).choose else fun _ => 1
  have factor_eq (x : CoefTail C D p π) (hx : x ∈ xs) : factor x = (fixed x hx).choose := dif_pos hx
  have hpos (x : CoefTail C D p π) (hx : x ∈ xs) : ∀ R, 0 < factor x R := by
    rw [factor_eq x hx]
    exact (fixed x hx).choose_spec.1
  have same (x : CoefTail C D p π) (hx : x ∈ xs) : SourceFactorBeforeCeiling (factor x) := by
    rw [factor_eq x hx]
    exact (fixed x hx).choose_spec.2.1
  have bounds (x : CoefTail C D p π) (hx : x ∈ xs) : TailFactorTransport x.tail (factor x) := by
    rw [factor_eq x hx]
    exact (fixed x hx).choose_spec.2.2
  obtain ⟨positive, transport⟩ := coefTailSum_source_controls C D p π xs factor hpos bounds
  exact ⟨_, positive, finiteSumSourceFactor_beforeCeiling xs factor same, transport⟩

/-- The two factor requests keep their pre-ceiling class. The same
normalized product uses their half minimum. -/
theorem TailFactorsBeforeCeiling.mul (x : CoefTail C D p π) (y : CoefTail C D p π')
    (hx : ∀ l, 0 ≤ π l) (hy : ∀ l, 0 ≤ π' l) (control : TailProductControl x.tail y.tail)
    (left : TailFactorsBeforeCeiling x.tail) (right : TailFactorsBeforeCeiling y.tail) :
    TailFactorsBeforeCeiling (x.mul y hx hy control).tail := by
  obtain ⟨f, f0, fSame, fBound⟩ := left
  obtain ⟨h, h0, hSame, hBound⟩ := right
  refine ⟨_, fun R => div_pos (lt_min (f0 _) (h0 _)) two_pos, ?_,
    coefTailMul_factorTransport x y hx hy f h fBound hBound⟩
  intro R R' same
  dsimp only
  rw [fSame _ _ (sameBeforeCeiling_factorRequest _ _ true same),
    hSame _ _ (sameBeforeCeiling_factorRequest _ _ false same)]

/-- The actual child keys and the class of each child request are
fixed before the ceiling, so their finite minimum is fixed as well. -/
theorem bandSourceFactor_beforeCeiling (i : Fin m) (π₀ : Space i.val)
    (root : PacketRequest m n k b → ℝ) (child : ℝ → PacketRequest m n k b → ℝ)
    (rootFixed : SourceFactorBeforeCeiling root) (childFixed : ∀ a, SourceFactorBeforeCeiling (child a)) :
    SourceFactorBeforeCeiling (bandSourceFactor i π₀ root child) := by
  intro R R' same
  have children : (fun a => child a (childReq i π₀ a R)) =
      (fun a => child a (childReq i π₀ a R')) :=
    funext fun a => childFixed a _ _ (sameBeforeCeiling_childReq i π₀ a same)
  simp only [bandSourceFactor, bandChildKeys_congr i same.labels same.transitions same.domainUses,
    children, rootFixed R R' same]

theorem TailFactorsBeforeCeiling.band {i : Fin m} {next : i.val + 1 < m} {π₀ : Space i.val}
    {root : Bool → LiftedFunction Tag (n + k)} {BD : BandData C D i next π₀ root}
    (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (factorRoot : PacketRequest m n k b → ℝ) (rootPositive : ∀ R, 0 < factorRoot R)
    (rootFixed : SourceFactorBeforeCeiling factorRoot) (rootBounds : BandRootFactorTransport RE factorRoot)
    (children : ∀ a, TailFactorsBeforeCeiling (BD.tail a)) :
    TailFactorsBeforeCeiling (bandTailCoreOf BA RE) := by
  choose factor positive fixed bounds using children
  exact ⟨_, fun R => (bandSourceFactor_spec i π₀ factorRoot factor R (rootPositive R)
    (fun a _ => positive a (childReq i π₀ a R))).1,
    bandSourceFactor_beforeCeiling i π₀ factorRoot factor rootFixed fixed,
    bandTail_factorTransport BA RE factorRoot factor rootPositive positive rootBounds bounds⟩

/-- The derivative reads the same tail request and the same symbol
requests before and after the ceiling. -/
theorem derivativeSourceMinimum_beforeCeiling (T : PacketTailCore C D p π g)
    (slot : ComplexDerivativeSlot (n + k)) (symbols : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    (factorT : PacketRequest m n k b → ℝ) (factorS : ∀ q : Fin m, p ≤ q → PacketRequest m n k b → ℝ)
    (tailFixed : SourceFactorBeforeCeiling factorT) (symbolsFixed : ∀ q h, SourceFactorBeforeCeiling (factorS q h)) :
    SourceFactorBeforeCeiling (derivativeSourceMinimum T slot symbols factorT factorS) := by
  intro R R' same
  unfold derivativeSourceMinimum
  congr 1
  funext o
  have tailSame := sameBeforeCeiling_derivTailRequest T.atlas (symAtlas T.atlas symbols) p π slot same
  cases o with
  | none => exact tailFixed _ _ tailSame
  | some q =>
    dsimp only
    split
    · exact symbolsFixed q _ _ _ (sameBeforeCeiling_derivSymbolRequest T.atlas (symAtlas T.atlas symbols) p π q same)
    · exact tailFixed _ _ tailSame

/-- The literal background derivative coefficient inherits factors
fixed before the ceiling from the later symbols. Outside the support
the coefficient is zero and uses factor one. -/
theorem derivativeSeriesOf_factorsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (i : Fin m) (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
    (hsource : LaterSlotSources C D i hi slot σ) (l : Fin m) (a : ℝ)
    (laterFactors : ∀ q h, TailFactorsBeforeCeiling (σ q h slot).toPacketTailCore) :
    TailFactorsBeforeCeiling ((derivativeSeriesOf C D i hi slot σ hsource l).coef a).tail := by
  classical
  change TailFactorsBeforeCeiling (if a ∈ (backgroundSeriesOf C D i hi l).support then
    derivativeCoefOf C D i hi slot σ hsource l a else zeroCoefOf C D _ _).tail
  by_cases inSupport : a ∈ (backgroundSeriesOf C D i hi l).support
  · rw [if_pos inSupport]
    choose factor positive fixed bounds using laterFactors
    obtain ⟨hpos, pay⟩ :=
      derivativeCoefOf_source_controls C D i hi slot σ hsource l a factor positive bounds
    refine ⟨_, hpos, ?_, ?_⟩
    · intro R R' same
      dsimp only
      rw [derivativeSourceMinimum_beforeCeiling (backgroundCoefOf C D i hi l a).tail slot
        (fun q h => (σ q h slot).toSymbol) (fun _ => 1) factor (fun _ _ _ => rfl) fixed _ _ same]
    · intro R hR hG W hW ι A E B K grow side
      obtain ⟨TB, bound, _⟩ := pay R hR hG W hW ι A E B K grow side
      exact ⟨TB, bound⟩
  · rw [if_neg inSupport]
    exact .of_constant one_pos (zeroTail_factorTransport C D _ _)

#print axioms TailFactorsBeforeCeiling.sum
#print axioms TailFactorsBeforeCeiling.mul
#print axioms TailFactorsBeforeCeiling.band
#print axioms derivativeSourceMinimum_beforeCeiling
#print axioms derivativeSeriesOf_factorsBeforeCeiling

end Hilbert16.IndependentDerivatives
