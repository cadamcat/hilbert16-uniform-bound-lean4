import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestTailScaleAtlas
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The independent ambient unknown derivative on signed coefficient arrays -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical Hilbert16.Retest

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}

/-- The selected unknown slot differentiates along its own original ordinary basis direction. -/
theorem coefficientSlotDerivative_unknown (i : Fin q) (imaginary : Bool)
    (c : ComplexOrdinaryGerm (Fin.append b u)) :
    coefficientSlotDerivative (unknownDerivativeSlot n k i imaginary) c =
      ComplexOrdinaryGerm.ofFun (fun _ => if imaginary then Complex.I else 1) analyticAt_const *
        ComplexOrdinaryGerm.directionalDerivative (Pi.single (Fin.natAdd n i) 1) c := by
  unfold unknownDerivativeSlot coefficientSlotDerivative
  have lt : (Fin.castAdd k (Fin.natAdd n i)).val < n+q := (Fin.natAdd n i).isLt
  rw [dif_pos lt]
  rfl

#print axioms unknownArrayJet_zero

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D) {q : ℕ} {u : Space q}
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)

local notation "oldArray" => Retest.CoefficientArray E.m (ComplexOrdinaryGerm (Fin.append E.b u))
local notation "newArray" => Retest.CoefficientArray D.m (ComplexOrdinaryGerm (Fin.append D.b u))
local notation "pull" => ComplexOrdinaryGerm.pullback π (π.analyticAt _) base
local notation "reindex" => p.independentReindexSeries π base

private theorem unknownDirection_append (n : ℕ) (i : Fin q) :
    Fin.append (0 : Space n) (Pi.single i (1 : ℝ)) = Pi.single (Fin.natAdd n i) 1 := by
  funext l
  refine Fin.addCases (fun j => ?_) (fun j => ?_) l
  · have ne : Fin.castAdd q j ≠ Fin.natAdd n i := by
      intro eq
      have := congrArg Fin.val eq
      simp at this
      omega
    simp [Fin.append_left,Pi.single_apply,ne]
  · have eq : Fin.natAdd n j = Fin.natAdd n i ↔ j = i := by
      constructor
      · intro same
        apply Fin.ext
        have vals := congrArg Fin.val same
        simp at vals
        omega
      · intro same; rw [same]
    simp [Fin.append_right,Pi.single_apply,eq]

/-- The retained ordinary pullback fixes every ambient unknown direction. -/
theorem independentUnknownDirection_map
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (i : Fin q) : π (Pi.single (Fin.natAdd D.n i) 1) = Pi.single (Fin.natAdd E.n i) 1 := by
  rw [← unknownDirection_append D.n i,select]
  change Fin.append (0 : Space E.n) (Pi.single i 1) = _
  exact unknownDirection_append E.n i

/-- Differentiating the original ordinary coefficient along the unknown
coordinate commutes with the input pullback. -/
theorem independentUnknownDerivative_pullback
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (i : Fin q) (c : ComplexOrdinaryGerm (Fin.append E.b u)) :
    ComplexOrdinaryGerm.directionalDerivative (Pi.single (Fin.natAdd D.n i) 1) (pull c) =
      pull (ComplexOrdinaryGerm.directionalDerivative (Pi.single (Fin.natAdd E.n i) 1) c) := by
  apply Subtype.ext
  rw [ComplexOrdinaryGerm.directionalDerivative_pullback]
  let f := ComplexOrdinaryGerm.representative c
  have coeff : (ComplexOrdinaryGerm.directionalDerivative (Pi.single (Fin.natAdd E.n i) 1) c).val =
      ((fun z => fderiv ℝ f z (Pi.single (Fin.natAdd E.n i) 1)) : Filter.Germ (nhds (Fin.append E.b u)) ℂ) := by
    conv_lhs => rw [← ComplexOrdinaryGerm.ofFun_representative c,ComplexOrdinaryGerm.directionalDerivative_ofFun]
  change _ = (ComplexOrdinaryGerm.directionalDerivative (Pi.single (Fin.natAdd E.n i) 1) c).val.compTendsto
    π (base ▸ π.continuous.continuousAt)
  rw [coeff,Filter.Germ.coe_compTendsto]
  congr 1
  funext z
  rw [π.fderiv,p.independentUnknownDirection_map π select]
  rfl

/-- The real or imaginary independent unknown coefficient derivative is
retained in the full ordinary input block. -/
theorem unknownSlotDerivative_pullback
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (i : Fin q) (imaginary : Bool) (c : ComplexOrdinaryGerm (Fin.append E.b u)) :
    coefficientSlotDerivative (unknownDerivativeSlot D.n D.k i imaginary) (pull c) =
      pull (coefficientSlotDerivative (unknownDerivativeSlot E.n E.k i imaginary) c) := by
  rw [coefficientSlotDerivative_unknown,coefficientSlotDerivative_unknown,map_mul,
    p.independentUnknownDerivative_pullback π base select]
  rfl

/-- The coefficient derivative in a full ambient unknown direction is
retained at every exponent, with zero at all new exponents. -/
theorem unknownSlotDerivativeArray_series
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (i : Fin q) (imaginary : Bool) {X : oldArray} {Y : newArray}
    (retained : Y.toHahnSeries = reindex X.toHahnSeries) :
    (slotDerivativeArray (unknownDerivativeSlot D.n D.k i imaginary) Y).toHahnSeries =
      reindex (slotDerivativeArray (unknownDerivativeSlot E.n E.k i imaginary) X).toHahnSeries := by
  apply HahnSeries.ext
  funext ν
  by_cases kept : ν ∈ range (raiseExponent p.node)
  · obtain ⟨μ,rfl⟩ := kept
    have read := congrArg (fun z => z.coeff (raiseExponent p.node μ)) retained
    rw [p.independentReindex_retained] at read ⊢
    change Y.coeff (raiseExponent p.node μ) = pull (X.coeff μ) at read
    change coefficientSlotDerivative (unknownDerivativeSlot D.n D.k i imaginary) (Y.coeff (raiseExponent p.node μ)) =
      pull (coefficientSlotDerivative (unknownDerivativeSlot E.n E.k i imaginary) (X.coeff μ))
    rw [read,p.unknownSlotDerivative_pullback π base select]
  · have read := congrArg (fun z => z.coeff ν) retained
    rw [p.independentReindex_new _ _ _ kept] at read ⊢
    change Y.coeff ν = 0 at read
    change coefficientSlotDerivative (unknownDerivativeSlot D.n D.k i imaginary) (Y.coeff ν) = 0
    rw [read,coefficientSlotDerivative_zero]

/-- Every retained exponent weight commutes with the independent ambient
series pullback. -/
theorem independentExponentWeight_series (j : Fin E.m) {X : oldArray} {Y : newArray}
    (retained : Y.toHahnSeries = reindex X.toHahnSeries) :
    (exponentWeightArray (p.node j) Y).toHahnSeries = reindex (exponentWeightArray j X).toHahnSeries := by
  apply HahnSeries.ext
  funext ν
  by_cases kept : ν ∈ range (raiseExponent p.node)
  · obtain ⟨μ,rfl⟩ := kept
    have read := congrArg (fun z => z.coeff (raiseExponent p.node μ)) retained
    rw [p.independentReindex_retained] at read ⊢
    change Y.coeff (raiseExponent p.node μ) = pull (X.coeff μ) at read
    change _ * Y.coeff (raiseExponent p.node μ) = pull (_ * X.coeff μ)
    rw [read,map_mul]
    congr 1
    simp only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_old]
    rfl
  · have read := congrArg (fun z => z.coeff ν) retained
    rw [p.independentReindex_new _ _ _ kept] at read ⊢
    change Y.coeff ν = 0 at read
    change _ * Y.coeff ν = 0
    rw [read,mul_zero]

/-- A new index has zero Euler weight on every retained array. -/
theorem independentExponentWeight_fresh {j : Fin D.m} (fresh : j ∉ range p.node) {X : oldArray} {Y : newArray}
    (retained : Y.toHahnSeries = reindex X.toHahnSeries) :
    (exponentWeightArray j Y).toHahnSeries = 0 := by
  apply HahnSeries.ext
  funext ν
  by_cases kept : ν ∈ range (raiseExponent p.node)
  · obtain ⟨μ,rfl⟩ := kept
    change ComplexOrdinaryGerm.ofFun (fun _ => (exponentCoordinates D.m (raiseExponent p.node μ) j : ℂ)) analyticAt_const * _ = 0
    rw [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_new _ _ _ fresh,Complex.ofReal_zero]
    exact zero_mul _
  · have read := congrArg (fun z => z.coeff ν) retained
    rw [p.independentReindex_new _ _ _ kept] at read
    change Y.coeff ν = 0 at read
    change _ * Y.coeff ν = 0
    rw [read,mul_zero]

/-- The independent ambient series retention preserves a single exponent
and its ordinary coefficient. -/
theorem independentReindex_single (ν : FlagExponent E.m) (c : ComplexOrdinaryGerm (Fin.append E.b u)) :
    reindex (HahnSeries.single ν c) = HahnSeries.single (raiseExponent p.node ν) (pull c) := by
  apply HahnSeries.ext
  funext w
  by_cases kept : w ∈ range (raiseExponent p.node)
  · obtain ⟨v,rfl⟩ := kept
    rw [p.independentReindex_retained,HahnSeries.coeff_single,HahnSeries.coeff_single]
    by_cases h : v = ν
    · subst v; simp
    · simp [h,(raiseExponent_strictMono p.node).injective.ne h]
  · rw [p.independentReindex_new _ _ _ kept,HahnSeries.coeff_single]
    exact (if_neg (fun eq => kept ⟨ν,eq.symm⟩)).symm

/-- Complex scalars of an independent Taylor weight are retained. -/
theorem independentReindex_constant (c : ℂ) :
    reindex (Retest.CoefficientArray.constantHom E.m _ (tailScalarGerm (Fin.append E.b u) c)).toHahnSeries =
      (Retest.CoefficientArray.constantHom D.m _ (tailScalarGerm (Fin.append D.b u) c)).toHahnSeries := by
  rw [← Retest.CoefficientArray.single_zero_exponent,← Retest.CoefficientArray.single_zero_exponent]
  change reindex (HahnSeries.single 0 (tailScalarGerm _ c)) = HahnSeries.single 0 (tailScalarGerm _ c)
  rw [p.independentReindex_single,show raiseExponent p.node 0 = 0 from (raiseExponentAdd p.node).map_zero]
  rfl

variable {TU TW : Type}
  {CU : PacketCore TU E.F (E.n+q) (Fin.append E.b u)} {CW : PacketCore TW D.F (D.n+q) (Fin.append D.b u)}
  (SU : OwningDerivativeSymbols CU) (SW : OwningDerivativeSymbols CW)

/-- With the actual ambient owning-symbol arrays matched, the complete
independent derivative rule retains every formal coefficient, including
all effects of the dependent backgrounds. -/
theorem unknownSlotArrayDerivative_series
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (i : Fin q) (imaginary sign : Bool) {X : oldArray} {Y : newArray}
    (retained : Y.toHahnSeries = reindex X.toHahnSeries)
    (symbols : ∀ j, ((SW (p.node j) (unknownDerivativeSlot D.n D.k i imaginary)).atlas.tree.array sign).toHahnSeries =
      reindex ((SU j (unknownDerivativeSlot E.n E.k i imaginary)).atlas.tree.array sign).toHahnSeries) :
    (unknownSlotArrayDerivative SW i imaginary sign Y).toHahnSeries =
      reindex (unknownSlotArrayDerivative SU i imaginary sign X).toHahnSeries := by
  classical
  change Retest.CoefficientArray.toHahnSeriesHom (unknownSlotArrayDerivative SW i imaginary sign Y) =
    reindex (Retest.CoefficientArray.toHahnSeriesHom (unknownSlotArrayDerivative SU i imaginary sign X))
  simp only [unknownSlotArrayDerivative,map_add,map_sum,map_mul,Retest.CoefficientArray.toHahnSeriesHom_apply,
    p.unknownSlotDerivativeArray_series π base select i imaginary retained]
  congr 1
  let used := Finset.univ.map p.node.toEmbedding
  symm
  calc
    _ = ∑ j ∈ used, (exponentWeightArray j Y).toHahnSeries *
        ((SW j (unknownDerivativeSlot D.n D.k i imaginary)).atlas.tree.array sign).toHahnSeries := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j hj
      change reindex (exponentWeightArray j X).toHahnSeries *
        reindex ((SU j (unknownDerivativeSlot E.n E.k i imaginary)).atlas.tree.array sign).toHahnSeries = _
      exact congrArg₂ (· * ·) (p.independentExponentWeight_series π base j retained).symm (symbols j).symm
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ used)
      intro j _ outside
      have fresh : j ∉ range p.node := by
        rintro ⟨l,rfl⟩
        exact outside (Finset.mem_map.mpr ⟨l,Finset.mem_univ _,rfl⟩)
      rw [p.independentExponentWeight_fresh π base fresh retained,zero_mul]

/-- Every finite original unknown Taylor word preserves the full retained
signed formal array when its actual owning symbols are compared. -/
theorem unknownArrayJet_series
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (sign : Bool) (word : List (Fin q)) {X : oldArray} {Y : newArray}
    (retained : Y.toHahnSeries = reindex X.toHahnSeries)
    (symbols : ∀ i j imaginary, ((SW (p.node j) (unknownDerivativeSlot D.n D.k i imaginary)).atlas.tree.array sign).toHahnSeries =
      reindex ((SU j (unknownDerivativeSlot E.n E.k i imaginary)).atlas.tree.array sign).toHahnSeries) :
    (unknownArrayJet SW sign word Y).toHahnSeries = reindex (unknownArrayJet SU sign word X).toHahnSeries := by
  induction word with
  | nil => exact retained
  | cons i word ih =>
    change Retest.CoefficientArray.toHahnSeriesHom (unknownWirtingerArrayDerivative SW i sign (unknownArrayJet SW sign word Y)) =
      reindex (Retest.CoefficientArray.toHahnSeriesHom (unknownWirtingerArrayDerivative SU i sign (unknownArrayJet SU sign word X)))
    simp only [unknownWirtingerArrayDerivative,map_mul,map_sub,Retest.CoefficientArray.toHahnSeriesHom_apply,
      p.independentReindex_constant π base,
      p.unknownSlotArrayDerivative_series π base SU SW select i false sign ih (fun j => symbols i j false),
      p.unknownSlotArrayDerivative_series π base SU SW select i true sign ih (fun j => symbols i j true)]

#print axioms independentUnknownDerivative_pullback
#print axioms unknownArrayJet_series

end Hilbert16.CleanRoom.Retention
