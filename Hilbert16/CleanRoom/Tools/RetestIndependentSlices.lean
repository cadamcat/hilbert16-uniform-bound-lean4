import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestImplicitActualRules
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.PacketCalculus.RawProductCoefficients
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Formal extraction of an independent input coefficient at a band -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical

variable {m : ℕ} {R : Type*} [CommRing R]

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D)
  {q : ℕ} {u : Space q}
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)

/-- Formal retention of an independent input series, keeping the full
unknown block within the ordinary coefficient ring. -/
def independentReindexSeries : HahnSeries (Retest.FlagExponent E.m) (ComplexOrdinaryGerm (Fin.append E.b u)) →+*
    HahnSeries (Retest.FlagExponent D.m) (ComplexOrdinaryGerm (Fin.append D.b u)) := by
  let exponents := HahnSeries.embDomainRingHom (R := ComplexOrdinaryGerm (Fin.append E.b u))
    (raiseExponentAdd p.node) (raiseExponent_strictMono p.node).injective
    (fun x y => (raiseExponent_strictMono p.node).le_iff_le)
  let coeff := ComplexOrdinaryGerm.pullback π (π.analyticAt _) base
  let coefficientMap : HahnSeries (Retest.FlagExponent D.m) (ComplexOrdinaryGerm (Fin.append E.b u)) →+*
      HahnSeries (Retest.FlagExponent D.m) (ComplexOrdinaryGerm (Fin.append D.b u)) :=
    { toFun := fun X => X.map coeff
      map_zero' := HahnSeries.map_zero coeff.toZeroHom
      map_one' := HahnSeries.map_one coeff.toMonoidWithZeroHom
      map_add' X Y := HahnSeries.map_add coeff.toAddMonoidHom
      map_mul' X Y := HahnSeries.map_mul coeff.toNonUnitalRingHom }
  exact coefficientMap.comp exponents

local notation "oldSeries" => HahnSeries (Retest.FlagExponent E.m) (ComplexOrdinaryGerm (Fin.append E.b u))
local notation "newSeries" => HahnSeries (Retest.FlagExponent D.m) (ComplexOrdinaryGerm (Fin.append D.b u))

theorem independentReindex_retained (X : oldSeries) (ν : Retest.FlagExponent E.m) :
    (p.independentReindexSeries π base X).coeff (raiseExponent p.node ν) =
      ComplexOrdinaryGerm.pullback π (π.analyticAt _) base (X.coeff ν) := by
  let e := OrderEmbedding.ofStrictMono (raiseExponent p.node) (raiseExponent_strictMono p.node)
  change ComplexOrdinaryGerm.pullback π (π.analyticAt _) base ((HahnSeries.embDomain e X).coeff (e ν)) = _
  rw [HahnSeries.embDomain_coeff]

theorem independentReindex_new (X : oldSeries) {ν : Retest.FlagExponent D.m} (fresh : ν ∉ range (raiseExponent p.node)) :
    (p.independentReindexSeries π base X).coeff ν = 0 := by
  change ComplexOrdinaryGerm.pullback π (π.analyticAt _) base ((HahnSeries.embDomain
    (OrderEmbedding.ofStrictMono (raiseExponent p.node) (raiseExponent_strictMono p.node)) X).coeff ν) = _
  rw [HahnSeries.embDomain_of_notMem_range fresh,map_zero]

/-- Formal independent coefficient retention is equality of these two
actual Hahn series, separately in each sign. -/
theorem independentArrays_iff_series
    (X : PacketTree E.m (E.n+q) (Fin.append E.b u)) (Y : PacketTree D.m (D.n+q) (Fin.append D.b u)) :
    p.IndependentArrays π base X Y ↔ ∀ sign,
      (Y.array sign).toHahnSeries = p.independentReindexSeries π base ((X.array sign).toHahnSeries) := by
  constructor
  · intro retained sign
    apply HahnSeries.ext
    funext ν
    by_cases h : ν ∈ range (raiseExponent p.node)
    · obtain ⟨r,rfl⟩ := h
      rw [p.independentReindex_retained]
      exact retained.1 sign r
    · rw [p.independentReindex_new _ _ _ h]
      exact retained.2 sign ν h
  · intro series
    constructor
    · intro sign ν
      have read := congrArg (fun z : newSeries => z.coeff (raiseExponent p.node ν)) (series sign)
      rw [p.independentReindex_retained] at read
      exact read
    · intro sign ν fresh
      have read := congrArg (fun z : newSeries => z.coeff ν) (series sign)
      rw [p.independentReindex_new _ _ _ fresh] at read
      exact read

/-- A retained owning exponent keeps exactly the full earlier prefix
condition, including the owning coordinate itself. -/
theorem owning_prefix_zero (j : Fin E.m) (ν : Retest.FlagExponent E.m) :
    (∀ l : Fin D.m, l.val ≤ (p.node j).val → exponentCoordinates D.m (raiseExponent p.node ν) l = 0) ↔
      ∀ l : Fin E.m, l.val ≤ j.val → exponentCoordinates E.m ν l = 0 := by
  constructor
  · intro h l hl
    have read := h (p.node l) (p.node.monotone hl)
    simpa [raiseExponent,extendScaleCoefficient_old] using read
  · intro h l hl
    by_cases kept : l ∈ range p.node
    · obtain ⟨r,rfl⟩ := kept
      have old : r.val ≤ j.val := p.node.le_iff_le.mp hl
      simpa [raiseExponent,extendScaleCoefficient_old] using h r old
    · simp [raiseExponent,extendScaleCoefficient_new _ _ _ kept]

/-- Updating the retained owning exponent commutes with the zero
extension of the complete exponent vector. -/
theorem updateOwning_raise (j : Fin E.m) (a : ℝ) (ν : Retest.FlagExponent E.m) :
    exponentOfCoordinates D.m (Function.update (exponentCoordinates D.m (raiseExponent p.node ν)) (p.node j) a) =
      raiseExponent p.node (exponentOfCoordinates E.m (Function.update (exponentCoordinates E.m ν) j a)) := by
  apply (exponentCoordinateEquiv D.m).symm.injective
  simp only [exponentCoordinateEquiv,Equiv.coe_fn_symm_mk,exponentCoordinates_ofCoordinates,raiseExponent]
  funext l
  by_cases kept : l ∈ range p.node
  · obtain ⟨r,rfl⟩ := kept
    by_cases eq : r = j
    · subst r
      simp
    · simp [Function.update_of_ne,eq,p.node.injective.ne eq,extendScaleCoefficient_old]
  · have ne : l ≠ p.node j := fun eq => kept ⟨j,eq.symm⟩
    rw [Function.update_of_ne ne,extendScaleCoefficient_new _ _ _ kept,extendScaleCoefficient_new _ _ _ kept]

/-- The formal raw coefficient of a retained owning band commutes with
zero insertion and ordinary pullback on the independent coefficient ring. -/
theorem independentReindex_owningSlice (j : Fin E.m) (a : ℝ) (X : oldSeries) :
    owningSlice (p.node j) a (p.independentReindexSeries π base X) =
      p.independentReindexSeries π base (owningSlice j a X) := by
  apply HahnSeries.ext
  funext ν
  rw [owningSlice_coeff]
  by_cases kept : ν ∈ range (raiseExponent p.node)
  · obtain ⟨r,rfl⟩ := kept
    rw [p.independentReindex_retained,owningSlice_coeff]
    by_cases h : ∀ l : Fin E.m, l.val ≤ j.val → exponentCoordinates E.m r l = 0
    · rw [if_pos ((p.owning_prefix_zero j r).mpr h),if_pos h,p.updateOwning_raise,p.independentReindex_retained]
    · rw [if_neg (mt (p.owning_prefix_zero j r).mp h),if_neg h,map_zero]
  · rw [p.independentReindex_new _ _ _ kept]
    split_ifs with h
    · apply p.independentReindex_new
      rintro ⟨r,eq⟩
      apply kept
      apply raiseExponent_of_supported p.node ν
      intro l fresh
      have ne : l ≠ p.node j := fun eq => fresh ⟨j,eq.symm⟩
      have read := congrArg (fun e => exponentCoordinates D.m e l) eq
      simpa only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_new _ _ _ fresh,
        Function.update_of_ne ne] using read.symm
    · rfl

/-- A nonzero extraction at a fresh band vanishes on an inserted series. -/
theorem independentReindex_owningSlice_inserted_nonzero (j : Fin D.m)
    (fresh : j ∉ range p.node) (a : ℝ) (nonzero : a ≠ 0) (X : oldSeries) :
    owningSlice j a (p.independentReindexSeries π base X) = 0 := by
  apply HahnSeries.ext
  funext ν
  rw [owningSlice_coeff,HahnSeries.coeff_zero]
  split_ifs
  · apply p.independentReindex_new
    rintro ⟨r,eq⟩
    have read := congrArg (fun e => exponentCoordinates D.m e j) eq
    rw [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_new _ _ _ fresh,
      exponentCoordinates_ofCoordinates,Function.update_self] at read
    exact nonzero read.symm
  · rfl

/-- A zero extraction at a fresh band keeps the full series when all
its earlier exponent coordinates have already been reset. -/
theorem independentReindex_owningSlice_inserted_zero (j : Fin D.m)
    (fresh : j ∉ range p.node) (X : oldSeries)
    (earlier : ∀ ν, X.coeff ν ≠ 0 → ∀ l : Fin E.m, (p.node l).val ≤ j.val →
      exponentCoordinates E.m ν l = 0) :
    owningSlice j 0 (p.independentReindexSeries π base X) = p.independentReindexSeries π base X := by
  apply HahnSeries.ext
  funext ν
  rw [owningSlice_coeff]
  by_cases kept : ν ∈ range (raiseExponent p.node)
  · obtain ⟨r,rfl⟩ := kept
    have coord : exponentCoordinates D.m (raiseExponent p.node r) j = 0 := by
      simp [raiseExponent,extendScaleCoefficient_new _ _ _ fresh]
    have eq : Function.update (exponentCoordinates D.m (raiseExponent p.node r)) j 0 =
        exponentCoordinates D.m (raiseExponent p.node r) := by
      rw [← coord]
      exact Function.update_eq_self _ _
    rw [eq,exponentOfCoordinates_coordinates]
    split_ifs with h
    · rfl
    · rw [p.independentReindex_retained]
      have zero : X.coeff r = 0 := by
        by_contra hn
        apply h
        intro l hl
        by_cases present : l ∈ range p.node
        · obtain ⟨i,rfl⟩ := present
          simpa [raiseExponent,extendScaleCoefficient_old] using earlier r hn i hl
        · simp [raiseExponent,extendScaleCoefficient_new _ _ _ present]
      rw [zero,map_zero]
  · rw [p.independentReindex_new _ _ _ kept]
    split_ifs with h
    · have eq : Function.update (exponentCoordinates D.m ν) j 0 = exponentCoordinates D.m ν := by
        rw [← h j le_rfl]
        exact Function.update_eq_self _ _
      rw [eq,exponentOfCoordinates_coordinates,p.independentReindex_new _ _ _ kept]
    · rfl

#print axioms independentReindex_owningSlice_inserted_nonzero
#print axioms independentReindex_owningSlice_inserted_zero
#print axioms independentArrays_iff_series
#print axioms independentReindex_owningSlice

end Hilbert16.CleanRoom.Retention
