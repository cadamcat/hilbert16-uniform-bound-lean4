import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Pending.FreeSymbolAtlas
import Hilbert16.OwningSymbols.Pending.TailConst
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.DependentConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.FreeArrays
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedDependent
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedRates
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
/-! # Later owning symbols vanish in an earlier free slot

A dependent logarithm is a combination of the later exponentials plus its background, and the background of a band does not
depend on a free input whose node comes before the band. So in the free slot of a node, the owning symbol of every later band is
formally zero: its affine part is built only from the later affine parts, from the derivatives of the background coefficients,
whose ordinary germs have no derivative in a free slot, and from the slot constants of the other free nodes, which vanish.
Source: `04-calculus.tex:315–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem _root_.Hilbert16.Blueprint.PairedArray.IsZero.eq_zero {A : PairedArray m n b} (h : A.IsZero) : A = 0 :=
  funext fun sign => Retest.CoefficientArray.ext (funext (h sign))

theorem pairedArray_isZero_of_eq {A : PairedArray m n b} (h : A = 0) : A.IsZero :=
  fun sign ν => by rw [h]; rfl

theorem _root_.Hilbert16.Blueprint.PairedArray.IsZero.add {A B : PairedArray m n b} (hA : A.IsZero) (hB : B.IsZero) : (A + B).IsZero := by
  rw [hA.eq_zero, hB.eq_zero, add_zero]
  exact pairedArray_isZero_of_eq rfl

theorem _root_.Hilbert16.Blueprint.PairedArray.IsZero.mul_left {A : PairedArray m n b} (hA : A.IsZero) (B : PairedArray m n b) : (A * B).IsZero := by
  rw [hA.eq_zero, zero_mul]
  exact pairedArray_isZero_of_eq rfl

theorem _root_.Hilbert16.Blueprint.PairedArray.IsZero.mul_right (A : PairedArray m n b) {B : PairedArray m n b} (hB : B.IsZero) : (A * B).IsZero := by
  rw [hB.eq_zero, mul_zero]
  exact pairedArray_isZero_of_eq rfl

/-- The slot derivative of the coefficient germs vanishes in a free slot. -/
theorem slotDerivativeArray_free (l₀ : Fin k) (im : Bool) (A : Retest.CoefficientArray m (ComplexOrdinaryGerm b)) :
    (slotDerivativeArray (Fin.natAdd n l₀, im) A).toHahnSeries = 0 := by
  refine HahnSeries.ext (funext fun ν => ?_)
  show coefficientSlotDerivative (Fin.natAdd n l₀, im) (A.coeff ν) = (0 : ComplexOrdinaryGerm b)
  unfold coefficientSlotDerivative
  rw [dif_neg (by simp)]

/-- The free input of one free node has no derivative in the free slot of another. -/
theorem freeSymbolValue_other {l₀ l : Fin k} (h : l ≠ l₀) (im : Bool) :
    freeSymbolValue (Fin.natAdd n l₀, im) l = 0 := by
  have hne : Fin.natAdd n l ≠ Fin.natAdd n l₀ := fun e => h (Fin.ext (by
    have hv := congrArg Fin.val e
    simp only [Fin.val_natAdd] at hv
    omega))
  simp [freeSymbolValue, hne]

/-- The slot constant of a free node other than the node of the slot vanishes. -/
theorem freeSlotConstant_other {l₀ : Fin k} {l : Fin m} (hl : l ≠ F.freeNode l₀) (im : Bool) :
    freeSlotConstant (F := F) (Fin.natAdd n l₀, im) l = 0 := by
  unfold freeSlotConstant
  split
  · rename_i h
    have hr : h.choose ≠ l₀ := fun e => hl (by rw [← h.choose_spec, e])
    have hne : Fin.natAdd n h.choose ≠ Fin.natAdd n l₀ := fun e => hr (Fin.ext (by
      have hv := congrArg Fin.val e
      simp only [Fin.val_natAdd] at hv
      omega))
    simp only [complexIndependentJet]
    rw [(hasFDerivAt_apply (𝕜 := ℝ) (Fin.natAdd n h.choose) (0 : ComplexSpace (n + k))).fderiv]
    simp [hne]
  · rfl

end Hilbert16.RetestCompatibility.DerivativePassive

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Series

variable {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/-- A tail series whose coefficient tails have zero arrays. -/
def TailSeries.ArraysZero (x : TailSeries C D i hi) : Prop := ∀ a, (x.coef a).tail.atlas.tree.array.IsZero

namespace TailSeries

theorem zero_arraysZero : (zero C D i hi).ArraysZero := fun _ => by
  show (CoefTail.zero C D _ _).tail.atlas.tree.array.IsZero
  rw [CoefTail.zero_array]
  exact pairedArray_isZero_of_eq rfl

theorem add_arraysZero {x y : TailSeries C D i hi} (hx : x.ArraysZero) (hy : y.ArraysZero) : (x.add y).ArraysZero := by
  intro a
  show ((x.coef a).add (y.coef a)).tail.atlas.tree.array.IsZero
  rw [CoefTail.add_array]
  exact (hx a).add (hy a)

theorem listSum_arraysZero (xs : List (TailSeries C D i hi)) (h : ∀ x ∈ xs, x.ArraysZero) :
    (listSum C D i hi xs).ArraysZero := by
  induction xs with
  | nil => exact zero_arraysZero
  | cons x xs ih => exact add_arraysZero (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem later_arraysZero {y : CoefTail C D ⟨i.val + 1, hi⟩ 0} (hy : y.tail.atlas.tree.array.IsZero) :
    (later y).ArraysZero := by
  intro a
  dsimp only [later]
  by_cases h : a = 0
  · rw [dif_pos h, CoefTail.cast_array]
    exact hy
  · rw [dif_neg h, CoefTail.zero_array]
    exact pairedArray_isZero_of_eq rfl

theorem const_zero_isZero (p : Fin m) (π : Space p.val) : (CoefTail.const C D p π 0).tail.atlas.tree.array.IsZero := by
  intro sign ν
  have h0 : ComplexOrdinaryGerm.ofFun (fun _ : Space n => (0 : ℂ)) analyticAt_const = (0 : ComplexOrdinaryGerm b) := by
    apply Subtype.ext
    exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl)
  change (HahnSeries.single _ (ComplexOrdinaryGerm.ofFun (fun _ : Space n => (0 : ℂ)) analyticAt_const)).coeff ν = 0
  rw [h0]
  simp

theorem constant_zero_arraysZero : (constant C D i hi 0).ArraysZero :=
  later_arraysZero (const_zero_isZero _ _)

theorem _root_.Hilbert16.OwningSymbols.CoefTail.mul_isZero_right {p : Fin m} {π π' : Space p.val}
    (x : CoefTail C D p π) (y : CoefTail C D p π') (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (control : IndependentDerivatives.TailProductControl x.tail y.tail) (hy : y.tail.atlas.tree.array.IsZero) :
    (x.mul y hπ hπ' control).tail.atlas.tree.array.IsZero := by
  rw [CoefTail.mul_array]
  exact PairedArray.IsZero.mul_right _ hy

theorem scale_arraysZero (c : ℂ) {x : TailSeries C D i hi} (hx : x.ArraysZero) : (scale c x).ArraysZero := by
  intro a
  dsimp only [scale]
  by_cases h : a ∈ x.support
  · rw [dif_pos h, CoefTail.cast_array]
    exact CoefTail.mul_isZero_right _ _ _ _ _ (hx a)
  · rw [dif_neg h, CoefTail.zero_array]
    exact pairedArray_isZero_of_eq rfl

theorem mul_arraysZero_left {x y : TailSeries C D i hi} {control : x.ProductControl y} (hx : x.ArraysZero) :
    (x.mul y control).ArraysZero := by
  intro a
  apply pairedArray_isZero_of_eq
  apply sum_array_zero
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  rw [CoefTail.cast_array, CoefTail.mul_array]
  exact ((hx _).mul_left _).eq_zero

theorem mul_arraysZero_right {x y : TailSeries C D i hi} {control : x.ProductControl y} (hy : y.ArraysZero) :
    (x.mul y control).ArraysZero := by
  intro a
  apply pairedArray_isZero_of_eq
  apply sum_array_zero
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  rw [CoefTail.cast_array, CoefTail.mul_array]
  exact (PairedArray.IsZero.mul_right _ (hy _)).eq_zero

end TailSeries

end Series

end Hilbert16.OwningSymbols

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Band

variable (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val + 1 < m) (l₀ : Fin k) (im : Bool)
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
  (hsource : LaterSlotSources C D i hi (Fin.natAdd n l₀, im) σ)

/-- The derivative of a background coefficient in a free slot has a zero array when the later symbols at the slot do. -/
theorem derivativeCoefOf_freeSlot_zero (l : Fin m) (a : ℝ)
    (hσ : ∀ q h, (σ q h (Fin.natAdd n l₀, im)).atlas.tree.array.IsZero) :
    (derivativeCoefOf C D i hi (Fin.natAdd n l₀, im) σ hsource l a).tail.atlas.tree.array.IsZero := by
  intro sign ν
  have hs := (derivativeTailCoreOf_spec (backgroundCoefOf C D i hi l a).tail (Fin.natAdd n l₀, im)
    (fun q h => (σ q h (Fin.natAdd n l₀, im)).toSymbol) (backgroundCoefOf_spec C D i hi l a).2.1
    (derivativeCoefControl C D i hi (Fin.natAdd n l₀, im) σ l a hsource)).1 sign
  rw [slotDerivativeArray_free, zero_add] at hs
  have hsum : (∑ q : Fin m, if h : nextBand i hi ≤ q then
      (exponentWeightArray q ((backgroundCoefOf C D i hi l a).tail.atlas.tree.array sign)).toHahnSeries *
        (((fun q h => (σ q h (Fin.natAdd n l₀, im)).toSymbol) q h).atlas.tree.array sign).toHahnSeries else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    split
    · rename_i h
      have e : ((σ q h (Fin.natAdd n l₀, im)).toSymbol.atlas.tree.array sign) = 0 :=
        ((hσ q h).eq_zero ▸ rfl : (σ q h (Fin.natAdd n l₀, im)).atlas.tree.array sign = 0)
      simp only [e, Retest.CoefficientArray.toHahnSeries_zero, mul_zero]
    · rfl
  rw [hsum] at hs
  exact congrArg (fun s => HahnSeries.coeff s ν) hs

theorem derivativeSeries_freeSlot_zero (l : Fin m)
    (hσ : ∀ q h, (σ q h (Fin.natAdd n l₀, im)).atlas.tree.array.IsZero) :
    (derivativeSeries C D i hi (Fin.natAdd n l₀, im) σ hsource l).ArraysZero := by
  intro a
  dsimp only [derivativeSeries]
  by_cases h : a ∈ (backgroundSeries C D i hi l).support
  · rw [if_pos h]
    exact derivativeCoefOf_freeSlot_zero C D i hi l₀ im σ hsource l a hσ
  · rw [if_neg h, CoefTail.zero_array]
    exact pairedArray_isZero_of_eq rfl

/-- In the free slot of a node, the affine part of every band after the node vanishes.
Source: `04-calculus.tex:315–354,356–402`. -/
theorem affineDescent_freeSlot_zero (later : LaterScaleSeries C D i hi)
    (hσ : ∀ q h, (σ q h (Fin.natAdd n l₀, im)).atlas.tree.array.IsZero) :
    ∀ d (l : Fin m), F.freeNode l₀ < l →
      (affineDescent C D i hi (Fin.natAdd n l₀, im) σ hsource later d l).val.1.ArraysZero := by
  intro d
  induction d with
  | zero => exact fun _ _ => TailSeries.zero_arraysZero
  | succ d ih =>
    intro l hl
    dsimp only [affineDescent]
    split
    · show (TailSeries.constant C D i hi (freeSlotConstant (F := F) (Fin.natAdd n l₀, im) l)).ArraysZero
      rw [freeSlotConstant_other (ne_of_gt hl) im]
      exact TailSeries.constant_zero_arraysZero
    · have hA : ∀ x ∈ ((Finset.univ.filter (l < ·)).toList.map fun q =>
          TailSeries.scale (F.coefficient l q : ℂ)
            (affineDescent C D i hi (Fin.natAdd n l₀, im) σ hsource later d q).val.1), x.ArraysZero := by
        intro x hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        have hlq : l < q := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
        exact TailSeries.scale_arraysZero _ (ih q (lt_trans hl hlq))
      generalize_proofs
      exact TailSeries.mul_arraysZero_right (control := by assumption) (TailSeries.add_arraysZero (TailSeries.listSum_arraysZero _ hA)
        (derivativeSeries_freeSlot_zero C D i hi l₀ im σ hsource l hσ))

/-- In the free slot of a node, the symbol series of every band after the node vanishes. -/
theorem symbolDescent_freeSlot_zero (later : LaterScaleSeries C D i hi) (hi₀ : F.freeNode l₀ < i)
    (hσ : ∀ q h, (σ q h (Fin.natAdd n l₀, im)).atlas.tree.array.IsZero) :
    (symbolDescent C D i hi (Fin.natAdd n l₀, im) σ hsource later).val.ArraysZero := by
  have h := affineDescent_freeSlot_zero C D i hi l₀ im σ hsource later hσ m i hi₀
  dsimp only [symbolDescent]
  generalize_proofs
  exact TailSeries.scale_arraysZero _ (TailSeries.mul_arraysZero_left h)

end Band

/-- In the free slot of a node, every retained owning tail of a later band has a zero array.
Source: `04-calculus.tex:315–402`. -/
theorem retainedOwningTail_freeSlot_zero (C : PacketCore Tag F n b) (D : PacketData C) (l₀ : Fin k) (im : Bool) (j : Fin m)
    (hj : F.freeNode l₀ < j) : (retainedOwningTail C D j (Fin.natAdd n l₀, im)).atlas.tree.array.IsZero := by
  by_cases hfree : j ∈ Set.range F.freeNode
  · rw [retainedOwningTail_free C D j _ hfree]
    have hr : hfree.choose ≠ l₀ := fun e => (ne_of_gt hj) (by rw [← hfree.choose_spec, e])
    exact freeAtlas_zero C j _ (freeSymbolAtlas_exists C j _ hfree.choose hfree.choose_spec).some
      (freeSymbolValue_other hr im)
  · have hi := dependent_has_next j hfree
    rw [retainedOwningTail_dependent C D j _ hi hfree]
    intro sign ν
    rw [retainedDependent_array C D j _ hi hfree _ (retainedLaterSources C D j hi _) sign ν]
    split
    · exact symbolDescent_freeSlot_zero C D j hi l₀ im _ (retainedLaterSources C D j hi _) _ hj
        (fun q h => retainedOwningTail_freeSlot_zero C D l₀ im q
          (lt_trans hj (lt_of_lt_of_le (Fin.lt_def.mpr (by change j.val < j.val + 1; omega)) h))) _ sign ν
    · rfl
termination_by m - j.val
decreasing_by
  have hqv := Fin.le_iff_val_le_val.mp ‹nextBand j _ ≤ q›
  change j.val + 1 ≤ q.val at hqv
  have := j.isLt
  have := q.isLt
  omega

/-- In the free slot of a node, every retained owning symbol of a later band has a zero array. -/
theorem retainedSymbols_freeSlot_zero (C : PacketCore Tag F n b) (D : PacketData C) (l₀ : Fin k) (im : Bool) (j : Fin m)
    (hj : F.freeNode l₀ < j) : (retainedSymbols C D j (Fin.natAdd n l₀, im)).atlas.tree.array.IsZero :=
  retainedOwningTail_freeSlot_zero C D l₀ im j hj

#print axioms retainedSymbols_freeSlot_zero

end Hilbert16.RetestCompatibility.DerivativePassive
