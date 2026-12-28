import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.BandRootFactors
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeWords
import Hilbert16.IndependentDerivatives.SourceControls.ElementaryBackstep
import Hilbert16.IndependentDerivatives.SourceControls.ExponentialBandControls
import Hilbert16.IndependentDerivatives.SourceControls.FreeTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPower
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesZero
import Hilbert16.IndependentDerivatives.SourceControls.PrefixTail
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.SumTail
import Hilbert16.IndependentDerivatives.SourceControls.SymbolBandRoot
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.IndependentDerivatives.SourceControls.ZeroTail
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandTailItems
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.Pending.FreeSymbolAtlas
import Hilbert16.OwningSymbols.Pending.TailConst
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailDemandWords
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.TailSideAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.DependentConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftedBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedDependent
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedRates
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesFunctions
/-! # A single descending family of retained owning symbols -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected symbols and their source comparisons descend together.
A free node retains its constant atlas, and a dependent node uses the
chosen tails for the same derivative slot on all later bands.
Source: 04-calculus.tex:315–354,356–402,407–429. The original finite formulas are retained on longer
backward intervals, 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,315–354,356–402. -/
def retainedOwningWithSources (C : PacketCore Tag F n b) (D : PacketData C)
    (j : Fin m) (slot : ComplexDerivativeSlot (n + k)) :
    {T : SymbolTail C D j slot // ∃ theta : PacketRequest m n k b → ℝ,
      (∀ R, 0 < theta R) ∧ TailFactorTransport T.toPacketTailCore theta ∧
        TailBackstepStable T.toPacketTailCore} :=
  if hj : j ∈ Set.range F.freeNode then
    ⟨selectedFreeTail C D j slot hj, fun _ => 1, fun _ => zero_lt_one,
      freeSymbolTail_factorTransport C D j slot hj.choose hj.choose_spec
        (freeSymbolAtlas_exists C j slot hj.choose hj.choose_spec).some,
      freeSymbol_backstep C D j slot hj.choose hj.choose_spec
        (freeSymbolAtlas_exists C j slot hj.choose hj.choose_spec).some⟩
  else
    let hi := dependent_has_next j hj
    let later := fun q (_ : nextBand j hi ≤ q) s => retainedOwningWithSources C D q s
    let σ := fun q h s => (later q h s).val
    have sources : LaterSlotSources C D j hi slot σ := fun q h => (later q h slot).property
    ⟨retainedDependent C D j slot hi hj σ sources,
      (retainedDependent_with_sources_items C D j slot hi hj σ sources).choose_spec.1.2⟩
termination_by m - j.val
decreasing_by
  have hqv := Fin.le_iff_val_le_val.mp ‹nextBand j (dependent_has_next j hj) ≤ q›
  change j.val + 1 ≤ q.val at hqv
  have := j.isLt
  have := q.isLt
  omega

/-- The actual owning tail, before forgetting its internal coefficient
choices. Source: 04-calculus.tex:315–354,356–402. -/
def retainedOwningTail (C : PacketCore Tag F n b) (D : PacketData C)
    (j : Fin m) (slot : ComplexDerivativeSlot (n + k)) : SymbolTail C D j slot :=
  (retainedOwningWithSources C D j slot).val

/-- The transports of the selected later series in the indicated slot.
Source: 04-calculus.tex:315–354,356–402,407–429. -/
theorem retainedLaterSources (C : PacketCore Tag F n b) (D : PacketData C)
    (j : Fin m) (hi : j.val + 1 < m) (slot : ComplexDerivativeSlot (n + k)) :
    LaterSlotSources C D j hi slot (fun q _ s => retainedOwningTail C D q s) :=
  fun q _ => (retainedOwningWithSources C D q slot).property

/-- The free branch is the original selected free symbol.
Source: 04-calculus.tex:356–363. -/
theorem retainedOwningTail_free (C : PacketCore Tag F n b) (D : PacketData C)
    (j : Fin m) (slot : ComplexDerivativeSlot (n + k)) (hj : j ∈ Set.range F.freeNode) :
    retainedOwningTail C D j slot = selectedFreeTail C D j slot hj := by
  unfold retainedOwningTail
  rw [retainedOwningWithSources.eq_def, dif_pos hj]

/-- At a dependent node the supplied later symbols are the selected
recursive values. Source: 04-calculus.tex:315–354,356–402. -/
theorem retainedOwningTail_dependent (C : PacketCore Tag F n b) (D : PacketData C)
    (j : Fin m) (slot : ComplexDerivativeSlot (n + k)) (hi : j.val + 1 < m)
    (hj : j ∉ Set.range F.freeNode) :
    retainedOwningTail C D j slot =
      retainedDependent C D j slot hi hj (fun q _ s => retainedOwningTail C D q s)
        (retainedLaterSources C D j hi slot) := by
  change (retainedOwningWithSources C D j slot).val = _
  rw [retainedOwningWithSources.eq_def, dif_neg hj]
  <;> rfl

def retainedSymbols (C : PacketCore Tag F n b) (D : PacketData C) :
    OwningDerivativeSymbols C := fun j slot => (retainedOwningTail C D j slot).toSymbol

/-- Conversion to the owning derivative symbol keeps the positive
factor for these same bounds. Source: 04-calculus.tex:356–402,407–429. The original finite formulas are retained on longer
backward intervals, 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,315–354,356–402. -/
theorem retainedSymbols_sources (C : PacketCore Tag F n b) (D : PacketData C)
    (j : Fin m) (slot : ComplexDerivativeSlot (n + k)) :
    ∃ theta : PacketRequest m n k b → ℝ, (∀ R, 0 < theta R) ∧
      OwningSymbolFactorTransport (retainedSymbols C D j slot) theta ∧
      SymbolBackstepStable (retainedSymbols C D j slot) := by
  obtain ⟨theta, pos, src, stable⟩ := (retainedOwningWithSources C D j slot).property
  exact ⟨theta, pos, symbolTail_factorTransport (retainedOwningTail C D j slot) theta src,
    symbolBackstep_of_tail (retainedOwningTail C D j slot) stable⟩

theorem retainedSymbols_free_zero (C : PacketCore Tag F n b) (D : PacketData C)
    (l : Fin k) (i : Fin n) (imaginary : Bool) :
    (retainedSymbols C D (F.freeNode l) (Fin.castAdd k i, imaginary)).atlas.tree.array.IsZero := by
  change (retainedOwningTail C D (F.freeNode l) (Fin.castAdd k i, imaginary)).atlas.tree.array.IsZero
  rw [retainedOwningTail_free C D _ _ ⟨l, rfl⟩]
  exact selectedFreeTail_zero C D _ i imaginary _

/-- Every dependent symbol retains the entire internal formal recipe.
Source: 04-calculus.tex:315–354,356–402. -/
theorem retainedSymbols_dependent_array (C : PacketCore Tag F n b) (D : PacketData C)
    (j : Fin m) (slot : ComplexDerivativeSlot (n + k)) (hi : j.val + 1 < m)
    (hj : j ∉ Set.range F.freeNode) (sign : Bool) (ν : Retest.FlagExponent m) :
    ((retainedSymbols C D j slot).atlas.tree.array sign).coeff ν =
      if ∀ (q : Fin m) (_ : q.val < j.val), exponentCoordinates m ν q = 0 then
        ((((retainedSymbolSeries C D j hi slot (fun q _ s => retainedOwningTail C D q s)
          (retainedLaterSources C D j hi slot)).coef
          (exponentCoordinates m ν j)).tail.atlas.tree.array sign).coeff ν)
      else 0 := by
  change ((retainedOwningTail C D j slot).atlas.tree.array sign).coeff ν = _
  rw [retainedOwningTail_dependent C D j slot hi hj]
  exact retainedDependent_array C D j slot hi hj _ (retainedLaterSources C D j hi slot) sign ν

end Hilbert16.RetestCompatibility.DerivativePassive

/-! # Derivative word bounds on the retained owning tails -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π π' : Space p.val} {g g' : Bool → LiftedFunction Tag (n + k)}

/-- The extra word length needed to prepare a tail is bounded independently
of its requested labels and transitions. -/
def PacketTailCore.WordsBounded (T : PacketTailCore C D p π g) (extra : ℕ) : Prop :=
  ∀ R hR, (T.demand R hR).derivatives ⊆ jetWords (n + k) (wordBound R + extra)

/-- The input words already fit the length bound used for the tail. -/
theorem requestWords_subset (R : PacketRequest m n k b) (extra : ℕ) :
    R.derivatives ⊆ jetWords (n + k) (wordBound R + extra) :=
  fun _ hw => mem_jetWords.mpr ((Finset.le_sup (f := List.length) hw).trans (Nat.le_add_right _ _))

theorem zeroTailCoreOf_wordsBounded (π : Space p.val) (extra : ℕ) :
    (Hilbert16.IndependentDerivatives.zeroTailCoreOf C D p π).WordsBounded extra :=
  fun R _ => requestWords_subset R extra

theorem constTailCoreOf_wordsBounded (π : Space p.val) (c : ℂ) (extra : ℕ) :
    (constTailCoreOf C D p π c).WordsBounded extra :=
  fun R _ => requestWords_subset R extra

theorem sumTailCoreOf_wordsBounded {T₁ : PacketTailCore C D p π g} {T₂ : PacketTailCore C D p π g'}
    {extra : ℕ} (h₁ : T₁.WordsBounded extra) (h₂ : T₂.WordsBounded extra) :
    (sumTailCoreOf T₁ T₂).WordsBounded extra := by
  intro R hR
  exact Finset.union_subset (Finset.union_subset (requestWords_subset R extra) (h₁ _ _)) (h₂ _ _)

theorem productTailCoreOf_wordsBounded
    {T₁ : PacketTailCore C D p π g} {T₂ : PacketTailCore C D p π' g'} {hπ : ∀ l, 0 ≤ π l}
    {hπ' : ∀ l, 0 ≤ π' l} {control : TailProductControl T₁ T₂} {extra : ℕ}
    (h₁ : T₁.WordsBounded extra) (h₂ : T₂.WordsBounded extra) :
    (productTailCoreOf T₁ T₂ hπ hπ' control).WordsBounded extra := by
  intro R hR
  exact Finset.union_subset (Finset.union_subset (requestWords_subset R extra) (h₁ _ _)) (h₂ _ _)

/-- A coefficient's prepared words satisfy its tail's bound. -/
def CoefTail.WordsBounded (x : CoefTail C D p π) (extra : ℕ) : Prop := x.tail.WordsBounded extra

theorem CoefTail.zero_wordsBounded (extra : ℕ) : (CoefTail.zero C D p π).WordsBounded extra :=
  zeroTailCoreOf_wordsBounded π extra

theorem CoefTail.const_wordsBounded (c : ℂ) (extra : ℕ) : (CoefTail.const C D p π c).WordsBounded extra :=
  constTailCoreOf_wordsBounded π c extra

theorem CoefTail.cast_wordsBounded {same : π = π'} {x : CoefTail C D p π} {extra : ℕ}
    (hx : x.WordsBounded extra) : (x.cast same).WordsBounded extra := by
  subst same
  exact hx

theorem CoefTail.add_wordsBounded {x y : CoefTail C D p π} {extra : ℕ}
    (hx : x.WordsBounded extra) (hy : y.WordsBounded extra) : (x.add y).WordsBounded extra :=
  sumTailCoreOf_wordsBounded hx hy

theorem CoefTail.mul_wordsBounded {x : CoefTail C D p π} {y : CoefTail C D p π'} {hπ : ∀ l, 0 ≤ π l}
    {hπ' : ∀ l, 0 ≤ π' l} {control : TailProductControl x.tail y.tail} {extra : ℕ}
    (hx : x.WordsBounded extra) (hy : y.WordsBounded extra) : (x.mul y hπ hπ' control).WordsBounded extra :=
  productTailCoreOf_wordsBounded (control := control) hx hy

theorem CoefTail.sum_wordsBounded (xs : List (CoefTail C D p π)) {extra : ℕ}
    (h : ∀ x ∈ xs, x.WordsBounded extra) : (CoefTail.sum xs).WordsBounded extra := by
  induction xs with
  | nil => exact CoefTail.zero_wordsBounded extra
  | cons x xs ih => exact CoefTail.add_wordsBounded (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

namespace TailSeries

variable {i : Fin m} {hi : i.val + 1 < m} {extra : ℕ}

/-- A bound for the prepared words of every coefficient of a band series. -/
def WordsBounded (x : TailSeries C D i hi) (extra : ℕ) : Prop := ∀ a, (x.coef a).WordsBounded extra

theorem zero_wordsBounded : (zero C D i hi).WordsBounded extra := fun _ => CoefTail.zero_wordsBounded extra

theorem add_wordsBounded {x y : TailSeries C D i hi} (hx : x.WordsBounded extra) (hy : y.WordsBounded extra) :
    (x.add y).WordsBounded extra := fun a => CoefTail.add_wordsBounded (hx a) (hy a)

theorem listSum_wordsBounded (xs : List (TailSeries C D i hi)) (h : ∀ x ∈ xs, x.WordsBounded extra) :
    (listSum C D i hi xs).WordsBounded extra := by
  induction xs with
  | nil => exact zero_wordsBounded
  | cons x xs ih => exact add_wordsBounded (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem later_wordsBounded {y : CoefTail C D ⟨i.val + 1, hi⟩ 0} (hy : y.WordsBounded extra) :
    (later y).WordsBounded extra := by
  intro a
  dsimp only [later]
  split
  · exact CoefTail.cast_wordsBounded hy
  · exact CoefTail.zero_wordsBounded extra

theorem constant_wordsBounded (c : ℂ) : (constant C D i hi c).WordsBounded extra :=
  later_wordsBounded (CoefTail.const_wordsBounded c extra)

theorem scale_wordsBounded (c : ℂ) {x : TailSeries C D i hi} (hx : x.WordsBounded extra) :
    (scale c x).WordsBounded extra := by
  intro a
  dsimp only [scale]
  split
  · exact CoefTail.cast_wordsBounded (CoefTail.mul_wordsBounded (CoefTail.const_wordsBounded c extra) (hx a))
  · exact CoefTail.zero_wordsBounded extra

theorem posPart_wordsBounded {x : TailSeries C D i hi} (hx : x.WordsBounded extra) : x.posPart.WordsBounded extra := by
  intro a
  dsimp only [posPart]
  split
  · exact CoefTail.zero_wordsBounded extra
  · exact hx a

theorem euler_wordsBounded {x : TailSeries C D i hi} (hx : x.WordsBounded extra) : x.euler.WordsBounded extra := by
  intro a
  dsimp only [euler]
  split
  · exact CoefTail.cast_wordsBounded (CoefTail.mul_wordsBounded (CoefTail.const_wordsBounded a extra) (hx a))
  · exact CoefTail.zero_wordsBounded extra

theorem mul_wordsBounded {x y : TailSeries C D i hi} {control : x.ProductControl y}
    (hx : x.WordsBounded extra) (hy : y.WordsBounded extra) : (x.mul y control).WordsBounded extra := by
  intro a
  apply CoefTail.sum_wordsBounded
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact CoefTail.cast_wordsBounded (CoefTail.mul_wordsBounded (hx _) (hy _))

theorem pow_wordsBounded {x : TailSeries C D i hi} (hx : x.WordsBounded extra) :
    ∀ (ℓ : ℕ) (control : x.PowerControl ℓ), (x.pow ℓ control).WordsBounded extra := by
  intro ℓ
  induction ℓ with
  | zero => exact fun _ => constant_wordsBounded 1
  | succ ℓ ih => exact fun control => mul_wordsBounded (control := control.2 control.1) (ih control.1) hx

theorem locSum_wordsBounded {s : ℕ → TailSeries C D i hi} {δ : ℝ} {hδ : 0 < δ}
    {hs : ∀ n, ∀ a ∈ (s n).support, n * δ ≤ a} (h : ∀ n, (s n).WordsBounded extra) :
    (locSum s δ hδ hs).WordsBounded extra := by
  intro a
  apply CoefTail.sum_wordsBounded
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact h q a

theorem geom_wordsBounded {x : TailSeries C D i hi} {hx : x.Positive} {control : ∀ n, x.PowerControl n}
    (h : x.WordsBounded extra) : (x.geom hx control).WordsBounded extra :=
  locSum_wordsBounded fun n => pow_wordsBounded h n (control n)

theorem exp_wordsBounded {x : TailSeries C D i hi} {hx : x.Positive} {control : ∀ n, x.PowerControl n}
    (h : x.WordsBounded extra) : (x.exp hx control).WordsBounded extra :=
  locSum_wordsBounded fun n => scale_wordsBounded _ (pow_wordsBounded h n (control n))

end TailSeries

section Band

open private joinReqs demandParts childDemand joinReqs_mem_derivatives
  from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {i : Fin m} {hi : i.val + 1 < m} {π₀ : Space i.val}
  {root : Bool → LiftedFunction Tag (n + k)} {BD : BandData C D i hi π₀ root}

/-- A new item can select another child tail. The common bound on all
children pays its words before that item is requested. -/
theorem bandTailCoreOf_wordsBounded (BA : BandAtlas BD) (RE : BandRootEstimates BA) {extra : ℕ}
    (hRE : ∀ R hR, (RE.demand R hR).derivatives ⊆ jetWords (n + k) (wordBound R + extra))
    (hChildren : ∀ a, (BD.tail a).WordsBounded extra) : (bandTailCoreOf BA RE).WordsBounded extra := by
  intro R hR word hw
  change word ∈ (joinReqs (tailRequested i π₀ R) (demandParts BA RE R hR)).derivatives at hw
  rcases (joinReqs_mem_derivatives _ _ word).mp hw with hw | ⟨request, member, paid⟩
  · exact requestWords_subset R extra hw
  · simp only [demandParts, List.mem_cons, List.mem_map] at member
    rcases member with rfl | ⟨a, _, rfl⟩
    · exact hRE R hR paid
    · exact hChildren a (childReq i π₀ a R) _ paid

end Band

#print axioms TailSeries.exp_wordsBounded
#print axioms bandTailCoreOf_wordsBounded

end Hilbert16.OwningSymbols

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The undifferentiated background only asks for the input words, including
when its atlas is augmented by a retained prefix. -/
theorem backgroundCoefOf_wordsBounded (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (a : ℝ) (extra : ℕ) :
    (backgroundCoefOf C D i hi l a).WordsBounded extra :=
  fun R _ => requestWords_subset R extra

theorem backgroundSeries_wordsBounded (i : Fin m) (hi : i.val + 1 < m) (l : Fin m) (extra : ℕ) :
    (backgroundSeries C D i hi l).WordsBounded extra := by
  intro a
  dsimp only [backgroundSeries]
  split
  · exact fun R _ => requestWords_subset R extra
  · exact CoefTail.zero_wordsBounded extra

private theorem slotWords_length_le (R : PacketRequest m n k b) (slot : ComplexDerivativeSlot (n + k)) :
    (slotWords slot R.derivatives).sup List.length ≤ wordBound R + 1 := by
  classical
  apply Finset.sup_le
  intro word hw
  rw [slotWords, Finset.mem_union, Finset.mem_image] at hw
  rcases hw with hw | ⟨w, hw, rfl⟩
  · exact (Finset.le_sup (f := List.length) hw).trans (Nat.le_succ _)
  · change (w ++ [slot]).length ≤ R.derivatives.sup List.length + 1
    rw [List.length_append, List.length_singleton]
    exact Nat.add_le_add_right (Finset.le_sup (f := List.length) hw) 1

section Derivative

variable {p : Fin m} {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
  (T : PacketTailCore C D p π g) (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)

/-- The coefficient derivative extends the underlying words by one slot, and
queries each owning symbol with the original words. -/
theorem derivativeTailCoreOf_wordsBounded
    (root : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π)
    (control : DerivativeProductControl T slot σ) (base : T.WordsBounded 0)
    (symbol : ∀ q h (R : PacketRequest m n k b) hR,
      ((σ q h).demand R hR).derivatives ⊆ jetWords (n + k) (wordBound R + 1)) :
    (derivativeTailCoreOf T slot σ root control).WordsBounded 1 := by
  intro R hR
  have tail : (derivTailDemand T slot σ R hR).derivatives ⊆ jetWords (n + k) (wordBound R + 1) := by
    intro word hw
    have bound := base (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R) _ hw
    apply mem_jetWords.mpr
    exact ((mem_jetWords.mp bound).trans (Nat.le_of_eq (Nat.add_zero _))).trans (slotWords_length_le R slot)
  have allSymbols (l : List {q : Fin m // q ∈ bandsFrom p}) :
      (l.foldr (fun q acc => unionReq (symbolDemandAt T slot σ R q) acc) (tailRequested p π R)).derivatives ⊆
        jetWords (n + k) (wordBound R + 1) := by
    induction l with
    | nil => exact requestWords_subset R 1
    | cons q qs ih =>
      have words : (symbolDemandAt T slot σ R q).derivatives ⊆ jetWords (n + k) (wordBound R + 1) :=
        symbol q.val (mem_bandsFrom q.property) _ _
      exact Finset.union_subset words ih
  exact Finset.union_subset (Finset.union_subset (requestWords_subset R 1) tail) (allSymbols _)

end Derivative

section Series

variable (i : Fin m) (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
  (hsource : LaterSlotSources C D i hi slot σ)

/-- The differentiated background series has the same one-slot allowance
at every coefficient. -/
theorem derivativeSeries_wordsBounded (l : Fin m)
    (hσ : ∀ q h, (σ q h slot).toPacketTailCore.WordsBounded 1) :
    (derivativeSeries C D i hi slot σ hsource l).WordsBounded 1 := by
  intro a
  dsimp only [derivativeSeries]
  split
  · refine derivativeTailCoreOf_wordsBounded _ _ _
      (backgroundCoefOf_spec C D i hi l a).2.1
      (derivativeCoefControl C D i hi slot σ l a hsource) (backgroundCoefOf_wordsBounded i hi l a 0) ?_
    intro q h R hR
    exact hσ q h R (TailRequest.toPrefix hR)
  · exact CoefTail.zero_wordsBounded 1

end Series

#print axioms derivativeTailCoreOf_wordsBounded
#print axioms derivativeSeries_wordsBounded

end Hilbert16.IndependentDerivatives

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m)

theorem rateIncrement_wordsBounded (Z : Fin m → TailSeries C D i hi) (hZ : ∀ q, (Z q).WordsBounded 1) (l : Fin m) :
    (rateIncrement C D i hi Z l).WordsBounded 1 := by
  refine TailSeries.add_wordsBounded (TailSeries.listSum_wordsBounded _ ?_)
    (TailSeries.posPart_wordsBounded (backgroundSeries_wordsBounded i hi l 1))
  intro x hx
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
  exact TailSeries.scale_wordsBounded _ (TailSeries.posPart_wordsBounded (hZ q))

theorem scaleDescent_wordsBounded (later : LaterScaleSeries C D i hi)
    (hlater : ∀ l hl hdep, (later l hl hdep).val.WordsBounded 1) :
    ∀ d l, (scaleDescent C D i hi later d l).val.WordsBounded 1 := by
  intro d
  induction d with
  | zero => exact fun _ => TailSeries.zero_wordsBounded
  | succ d ih =>
    intro l
    dsimp only [scaleDescent]
    split
    · generalize_proofs
      exact TailSeries.mul_wordsBounded (control := by assumption) (hlater _ _ _)
        (TailSeries.exp_wordsBounded (hx := by assumption) (control := by assumption)
          (rateIncrement_wordsBounded C D i hi _ ih l))
    · exact TailSeries.zero_wordsBounded

variable (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
  (hsource : LaterSlotSources C D i hi slot σ)

theorem affineDescent_wordsBounded (later : LaterScaleSeries C D i hi)
    (hlater : ∀ l hl hdep, (later l hl hdep).val.WordsBounded 1) (hσ : ∀ q h, (σ q h slot).toPacketTailCore.WordsBounded 1) :
    ∀ d l, (affineDescent C D i hi slot σ hsource later d l).val.1.WordsBounded 1 ∧
      (affineDescent C D i hi slot σ hsource later d l).val.2.WordsBounded 1 := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨TailSeries.zero_wordsBounded, TailSeries.zero_wordsBounded⟩
  | succ d ih =>
    intro l
    dsimp only [affineDescent]
    split
    · exact ⟨TailSeries.constant_wordsBounded _, TailSeries.zero_wordsBounded⟩
    · have hA : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.1),
          x.WordsBounded 1 := by
        intro x hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact TailSeries.scale_wordsBounded _ (ih q).1
      have hB : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ) (affineDescent C D i hi slot σ hsource later d q).val.2),
          x.WordsBounded 1 := by
        intro x hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
        exact TailSeries.scale_wordsBounded _ (ih q).2
      generalize_proofs
      exact ⟨TailSeries.mul_wordsBounded (control := by assumption) (scaleDescent_wordsBounded C D i hi later hlater m l)
          (TailSeries.add_wordsBounded (TailSeries.listSum_wordsBounded _ hA)
            (derivativeSeries_wordsBounded i hi slot σ hsource l hσ)),
        TailSeries.mul_wordsBounded (control := by assumption) (scaleDescent_wordsBounded C D i hi later hlater m l)
          (TailSeries.add_wordsBounded (TailSeries.listSum_wordsBounded _ hB)
            (TailSeries.scale_wordsBounded _ (TailSeries.euler_wordsBounded (backgroundSeries_wordsBounded i hi l 1))))⟩

theorem symbolDescent_wordsBounded (later : LaterScaleSeries C D i hi)
    (hlater : ∀ l hl hdep, (later l hl hdep).val.WordsBounded 1) (hσ : ∀ q h, (σ q h slot).toPacketTailCore.WordsBounded 1) :
    (symbolDescent C D i hi slot σ hsource later).val.WordsBounded 1 := by
  have h := affineDescent_wordsBounded C D i hi slot σ hsource later hlater hσ m i
  dsimp only [symbolDescent]
  generalize_proofs
  exact TailSeries.scale_wordsBounded _ (TailSeries.mul_wordsBounded (control := by assumption) h.1
    (TailSeries.geom_wordsBounded (hx := by assumption) (control := by assumption) h.2))

end Hilbert16.OwningSymbols

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives
open Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (D : PacketData C)

private theorem lastExp_wordsBounded (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    (expBackgroundLastTailCoreOf C D p hp0 hlast l).WordsBounded 1 :=
  fun R _ => requestWords_subset R 1

/-- The selected exponential steps read at most one more derivative at any
child. Their root demand already includes the whole allowance. -/
theorem retainedExpCoef_wordsBounded (p : Fin m) (hp0 : 0 < p.val) (l : Fin m) :
    (retainedExpCoef C D p hp0 l).tail.WordsBounded 1 := by
  by_cases hlast : p.val + 1 = m
  · change (retainedExpWithSources C D p hp0 l).val.WordsBounded 1
    rw [retainedExpWithSources.eq_def, dif_pos hlast]
    exact lastExp_wordsBounded C D p hp0 hlast l
  · have hp : p.val + 1 < m := by have := p.isLt; omega
    have ih := retainedExpCoef_wordsBounded (nextBand p hp) (Nat.succ_pos _) l
    rw [retainedExpCoef_step_tail C D p hp0 hp l]
    unfold retainedExpStep
    apply bandTailCoreOf_wordsBounded
    · intro R hR
      rw [(expBackgroundBandEstimates_with_source_controls_items C D p hp hp0 l _ _ rfl _).choose_spec.2.2.2.2 R hR]
      exact Finset.Subset.rfl
    · intro a
      exact (TailSeries.mul_wordsBounded (TailSeries.later_wordsBounded ih)
        (TailSeries.exp_wordsBounded (TailSeries.posPart_wordsBounded (backgroundSeries_wordsBounded p hp l 1)))) a
termination_by m - p.val

private theorem tailCore_cast_wordsBounded {p : Fin m} {π π' : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    (h : π = π') {T : PacketTailCore C D p π g} {extra : ℕ} (hT : T.WordsBounded extra) :
    (h ▸ T : PacketTailCore C D p π' g).WordsBounded extra := by
  subst h
  exact hT

private theorem retainedScaleMonomial_wordsBounded (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1) :
    (retainedScaleMonomial C D p l hp hl).tail.WordsBounded 1 :=
  fun R _ => requestWords_subset R 1

private theorem retainedScaleProduct_wordsBounded (p l : Fin m) (hp : 0 < p.val) (hl : p.val ≤ l.val + 1)
    (hdep : l ∉ Set.range F.freeNode)
    (Texp : PacketTailCore C D p 0 (fun sign => liftedExp (C.background sign p l)))
    (Tmon : PacketTailCore C D p 0 (fun sign => bandMonomial C sign p (laterShiftExponent F l 1)))
    (control : TailProductControl Texp Tmon) (hE : Texp.WordsBounded 1) (hM : Tmon.WordsBounded 1) :
    (retainedScaleProduct C D p l hp hl hdep Texp Tmon control).WordsBounded 1 := by
  have product := tailCore_cast_wordsBounded C D (add_zero (0 : Space p.val))
    (productTailCoreOf_wordsBounded (hπ := fun _ => le_rfl) (hπ' := fun _ => le_rfl) (control := control) hE hM)
  exact product

theorem retainedScaleCoef_wordsBounded (p l : Fin m) (hp : 0 < p.val)
    (hl : p.val ≤ l.val + 1) (hdep : l ∉ Set.range F.freeNode) :
    (retainedScaleCoef C D p l hp hl hdep).tail.WordsBounded 1 :=
  retainedScaleProduct_wordsBounded C D p l hp hl hdep _ _ (retainedScaleControl C D p l hp hl)
    (retainedExpCoef_wordsBounded C D p hp l) (retainedScaleMonomial_wordsBounded C D p l hp hl)

section Symbol

variable (i : Fin m) (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
  (hsource : LaterSlotSources C D i hi slot σ)

/-- Every retained coefficient of a dependent owning symbol, including a
coefficient first selected by a later item, is paid by one extra word slot. -/
theorem retainedSymbolSeries_wordsBounded (hσ : ∀ q h, (σ q h slot).toPacketTailCore.WordsBounded 1) :
    (retainedSymbolSeries C D i hi slot σ hsource).WordsBounded 1 := by
  apply symbolDescent_wordsBounded C D i hi slot σ hsource _ _ hσ
  intro l hl hdep
  exact TailSeries.later_wordsBounded (retainedScaleCoef_wordsBounded C D (nextBand i hi) l (Nat.succ_pos _)
    (by have := Fin.le_iff_val_le_val.mp hl; change i.val + 1 ≤ l.val + 1; omega) hdep)

open private joinReqs demandParts joinReqs_mem_derivatives
  from Hilbert16.OwningSymbols.Pending.BandTailCore

/-- The root of the dependent owning tail includes every word in the bound.
The recursive child demands contribute only words already in that set. -/
theorem retainedDependent_words_eq (hj : i ∉ Set.range F.freeNode)
    (hσ : ∀ q h, (σ q h slot).toPacketTailCore.WordsBounded 1)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i 0 R) :
    ((retainedDependent C D i slot hi hj σ hsource).toPacketTailCore.demand R hR).derivatives =
      jetWords (n + k) (wordBound R + 1) := by
  have core := (retainedDependent_with_sources_items C D i slot hi hj σ hsource).choose_spec.2.2.2
  change ((retainedDependent_with_sources_items C D i slot hi hj σ hsource).choose.toPacketTailCore.demand R hR).derivatives = _
  rw [core]
  apply Finset.Subset.antisymm
  · apply bandTailCoreOf_wordsBounded
    · intro Q hQ
      exact Finset.Subset.rfl
    · exact retainedSymbolSeries_wordsBounded C D i hi slot σ hsource hσ
  · intro word hw
    apply (joinReqs_mem_derivatives _ _ word).mpr
    exact Or.inr ⟨_, List.mem_cons_self, hw⟩

end Symbol

/-- The retained owning symbols use the same one-slot allowance at every
band, by descending from the later selected symbols in the coefficients. -/
theorem retainedOwningTail_wordsBounded (i : Fin m) (slot : ComplexDerivativeSlot (n + k)) :
    (retainedOwningTail C D i slot).toPacketTailCore.WordsBounded 1 := by
  by_cases free : i ∈ Set.range F.freeNode
  · rw [retainedOwningTail_free C D i slot free]
    exact fun R _ => requestWords_subset R 1
  · have hi := dependent_has_next i free
    rw [retainedOwningTail_dependent C D i slot hi free]
    intro R hR
    rw [retainedDependent_words_eq C D i hi slot _ (retainedLaterSources C D i hi slot) free
      (fun q h => retainedOwningTail_wordsBounded q slot) R hR]
termination_by m - i.val
decreasing_by
  have hqv := Fin.le_iff_val_le_val.mp ‹nextBand i _ ≤ q›
  change i.val + 1 ≤ q.val at hqv
  have := i.isLt
  have := q.isLt
  omega

/-- At each band, retaining the selected symbol makes its prepared words
monotone in the asked words, independently of labels or transitions. -/
theorem retainedSymbols_words_mono (i : Fin m) (slot : ComplexDerivativeSlot (n + k))
    {R Q : PacketRequest m n k b} (hR : TailRequest i R) (hQ : TailRequest i Q)
    (sub : R.derivatives ⊆ Q.derivatives) :
    ((retainedSymbols C D i slot).demand R hR).derivatives ⊆ ((retainedSymbols C D i slot).demand Q hQ).derivatives := by
  change ((retainedOwningTail C D i slot).toPacketTailCore.demand R (TailRequest.toPrefix hR)).derivatives ⊆
    ((retainedOwningTail C D i slot).toPacketTailCore.demand Q (TailRequest.toPrefix hQ)).derivatives
  by_cases free : i ∈ Set.range F.freeNode
  · rw [retainedOwningTail_free C D i slot free]
    exact sub
  · have hi := dependent_has_next i free
    rw [retainedOwningTail_dependent C D i slot hi free]
    have children : ∀ (q : Fin m) (_ : nextBand i hi ≤ q),
        (retainedOwningTail C D q slot).toPacketTailCore.WordsBounded 1 :=
      fun q _ => retainedOwningTail_wordsBounded C D q slot
    rw [retainedDependent_words_eq C D i hi slot _ (retainedLaterSources C D i hi slot) free children R _,
      retainedDependent_words_eq C D i hi slot _ (retainedLaterSources C D i hi slot) free children Q _]
    exact fun _ hw => mem_jetWords.mpr ((mem_jetWords.mp hw).trans (Nat.add_le_add_right (Finset.sup_mono sub) 1))

#print axioms retainedExpCoef_wordsBounded
#print axioms retainedDependent_words_eq
#print axioms retainedSymbols_words_mono

end Hilbert16.RetestCompatibility.DerivativePassive

/-! # Derivative words with the retained owning symbols -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}

set_option maxHeartbeats 1000000 in
open Hilbert16.RetestCompatibility.DerivativePassive in
/-- The retained owning symbols preserve word inclusion when the
coefficient input does. -/
theorem derivativeTailCoreOf_retained_readsWords
    (T : PacketTailCore C D p π g) (slot : ComplexDerivativeSlot (n + k))
    (root : ∀ sign, reachableRawPrefix (prefixTailCoreOf T).atlas.tree sign (Nat.le_of_lt p.isLt) π)
    (control : DerivativeProductControl (prefixTailCoreOf T) slot
      (fun q _ => retainedSymbols C D q slot))
    (base : TailDemandReadsWords T) :
    TailDemandReadsWords (derivativeTailCoreOf (prefixTailCoreOf T) slot
      (fun q _ => retainedSymbols C D q slot) root control) := by
  let symbols : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot :=
    fun q _ => retainedSymbols C D q slot
  have baseWords : TailDemandReadsWords (prefixTailCoreOf T) := base
  apply derivativeTailCoreOf_readsWords (prefixTailCoreOf T) slot symbols root control baseWords
  intro q h R Q r s subset
  exact retainedSymbols_words_mono C D q slot r s subset

open Hilbert16.RetestCompatibility.DerivativePassive in
theorem retainedOwningTail_readsWords (i : Fin m) (slot : ComplexDerivativeSlot (n + k)) :
    TailDemandReadsWords (retainedOwningTail C D i slot).toPacketTailCore := by
  intro R Q r q subset
  exact retainedSymbols_words_mono C D i slot
    (show TailRequest i R from r) (show TailRequest i Q from q) subset

end Hilbert16.OwningSymbols
