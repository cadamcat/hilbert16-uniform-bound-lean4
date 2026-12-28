import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained terms in the independent derivative rule -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

/-- Ordinary differentiation in a retained direction commutes with the
pullback of an analytic coefficient germ. -/
theorem coefficientPullback_derivative (j : Fin E.n) (c : ComplexOrdinaryGerm E.b) :
    ComplexOrdinaryGerm.directionalDerivative (Pi.single (p.ordinary j) 1) (p.coefficientPullback c) =
      p.coefficientPullback (ComplexOrdinaryGerm.directionalDerivative (Pi.single j 1) c) := by
  let L := coordinateSelector (𝕜 := ℝ) p.ordinary
  have atBase : L D.b = E.b := funext p.base
  have single : L (Pi.single (p.ordinary j) 1) = Pi.single j 1 := by
    classical
    funext l
    simp [L,coordinateSelector_apply,Pi.single_apply,p.ordinary.injective.eq_iff]
  apply Subtype.ext
  change (ComplexOrdinaryGerm.directionalDerivative (Pi.single (p.ordinary j) 1)
    (ComplexOrdinaryGerm.pullback L (L.analyticAt _) atBase c)).val = _
  rw [ComplexOrdinaryGerm.directionalDerivative_pullback,p.coefficientPullback_val]
  let f := ComplexOrdinaryGerm.representative c
  let dc := ComplexOrdinaryGerm.directionalDerivative (Pi.single j 1) c
  have germ : dc.val = ((fun x => fderiv ℝ f x (Pi.single j 1)) : Germ (𝓝 E.b) ℂ) := by
    dsimp [dc]
    conv_lhs => rw [← ComplexOrdinaryGerm.ofFun_representative c,ComplexOrdinaryGerm.directionalDerivative_ofFun]
  have near := Germ.coe_eq.mp ((Quotient.out_eq dc.val).trans germ)
  have tend : Tendsto L (𝓝 D.b) (𝓝 E.b) := by
    have h := L.continuous.continuousAt (x := D.b) |>.tendsto
    rwa [atBase] at h
  apply Germ.coe_eq.mpr
  filter_upwards [tend.eventually near] with x hx
  rw [L.hasFDerivAt.fderiv,single]
  exact hx.symm

/-- The coefficient derivative in a retained independent input commutes
with ordinary pullback; on free inputs the coefficient derivative is zero. -/
theorem coefficientSlotDerivative_pullback (i : Fin (E.n+E.k)) (c : ComplexOrdinaryGerm E.b) :
    coefficientSlotDerivative (p.position i,false) (p.coefficientPullback c) =
      p.coefficientPullback (coefficientSlotDerivative (i,false) c) := by
  induction i using Fin.addCases with
  | left j =>
    have oldLt : (Fin.castAdd E.k j).val < E.n := j.isLt
    have newLt : (Fin.castAdd D.k (p.ordinary j)).val < D.n := (p.ordinary j).isLt
    simp only [Retention.position,Fin.addCases_left,coefficientSlotDerivative,dif_pos oldLt,dif_pos newLt,if_false]
    change (1 : ComplexOrdinaryGerm D.b) * ComplexOrdinaryGerm.directionalDerivative (Pi.single (p.ordinary j) 1) (p.coefficientPullback c) =
      p.coefficientPullback ((1 : ComplexOrdinaryGerm E.b) * ComplexOrdinaryGerm.directionalDerivative (Pi.single j 1) c)
    rw [one_mul,one_mul,p.coefficientPullback_derivative]
  | right j =>
    have oldNot : ¬ (Fin.natAdd E.n j).val < E.n := by simp
    have newNot : ¬ (Fin.natAdd D.n (p.free j)).val < D.n := by simp
    simp only [Retention.position,Fin.addCases_right,coefficientSlotDerivative,dif_neg oldNot,dif_neg newNot,map_zero]

/-- Signed exponent arrays retain the ordinary coefficient derivative. -/
theorem slotDerivativeArray_series (i : Fin (E.n+E.k))
    {X : Retest.CoefficientArray E.m (ComplexOrdinaryGerm E.b)}
    {Y : Retest.CoefficientArray D.m (ComplexOrdinaryGerm D.b)}
    (retained : Y.toHahnSeries = p.reindexSeries X.toHahnSeries) :
    (slotDerivativeArray (p.position i,false) Y).toHahnSeries =
      p.reindexSeries (slotDerivativeArray (i,false) X).toHahnSeries := by
  apply HahnSeries.ext
  funext ν
  by_cases kept : ν ∈ range (raiseExponent p.node)
  · obtain ⟨μ,rfl⟩ := kept
    have read := congrArg (fun z => z.coeff (raiseExponent p.node μ)) retained
    rw [p.reindexSeries_retained] at read
    rw [p.reindexSeries_retained]
    change coefficientSlotDerivative (p.position i,false) (Y.coeff (raiseExponent p.node μ)) =
      p.coefficientPullback (coefficientSlotDerivative (i,false) (X.coeff μ))
    change Y.coeff (raiseExponent p.node μ) = p.coefficientPullback (X.coeff μ) at read
    rw [read,p.coefficientSlotDerivative_pullback]
  · have read := congrArg (fun z => z.coeff ν) retained
    rw [p.reindexSeries_new _ kept] at read
    rw [p.reindexSeries_new _ kept]
    change coefficientSlotDerivative (p.position i,false) (Y.coeff ν) = 0
    change Y.coeff ν = 0 at read
    rw [read,coefficientSlotDerivative_zero]

/-- Multiplication of each terminal coefficient by a retained exponent
commutes with insertion and pullback. -/
theorem exponentWeightArray_series (j : Fin E.m)
    {X : Retest.CoefficientArray E.m (ComplexOrdinaryGerm E.b)}
    {Y : Retest.CoefficientArray D.m (ComplexOrdinaryGerm D.b)}
    (retained : Y.toHahnSeries = p.reindexSeries X.toHahnSeries) :
    (exponentWeightArray (p.node j) Y).toHahnSeries = p.reindexSeries (exponentWeightArray j X).toHahnSeries := by
  apply HahnSeries.ext
  funext ν
  by_cases kept : ν ∈ range (raiseExponent p.node)
  · obtain ⟨μ,rfl⟩ := kept
    have read := congrArg (fun z => z.coeff (raiseExponent p.node μ)) retained
    rw [p.reindexSeries_retained] at read
    rw [p.reindexSeries_retained]
    change _ * Y.coeff (raiseExponent p.node μ) = p.coefficientPullback (_ * X.coeff μ)
    change Y.coeff (raiseExponent p.node μ) = p.coefficientPullback (X.coeff μ) at read
    rw [read,map_mul]
    congr 1
    simp only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_old]
    rfl
  · have read := congrArg (fun z => z.coeff ν) retained
    rw [p.reindexSeries_new _ kept] at read
    rw [p.reindexSeries_new _ kept]
    change _ * Y.coeff ν = 0
    change Y.coeff ν = 0 at read
    rw [read,mul_zero]

/-- A new exponent is zero in every retained coefficient. -/
theorem exponentWeightArray_inserted {j : Fin D.m} (fresh : j ∉ range p.node)
    {X : Retest.CoefficientArray E.m (ComplexOrdinaryGerm E.b)}
    {Y : Retest.CoefficientArray D.m (ComplexOrdinaryGerm D.b)}
    (retained : Y.toHahnSeries = p.reindexSeries X.toHahnSeries) :
    (exponentWeightArray j Y).toHahnSeries = 0 := by
  apply HahnSeries.ext
  funext ν
  by_cases kept : ν ∈ range (raiseExponent p.node)
  · obtain ⟨μ,rfl⟩ := kept
    change ComplexOrdinaryGerm.ofFun (fun _ => (exponentCoordinates D.m (raiseExponent p.node μ) j : ℂ)) analyticAt_const * _ = 0
    rw [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_new _ _ _ fresh,Complex.ofReal_zero]
    exact zero_mul _
  · have read := congrArg (fun z => z.coeff ν) retained
    rw [p.reindexSeries_new _ kept] at read
    change _ * Y.coeff ν = 0
    change Y.coeff ν = 0 at read
    rw [read,mul_zero]

/-- With the owning-band symbol series compared, the actual independent
monomial derivative rule gives every terminal coefficient of the
retained differentiated function. -/
theorem differentiatedArraySeries_of_symbols {C : PacketCore E.Tag E.F E.n E.b}
    {C' : PacketCore D.Tag D.F D.n D.b} (S : OwningDerivativeSymbols C) (S' : OwningDerivativeSymbols C')
    (i : Fin (E.n+E.k)) (sign : Bool)
    {X : Retest.CoefficientArray E.m (ComplexOrdinaryGerm E.b)}
    {Y : Retest.CoefficientArray D.m (ComplexOrdinaryGerm D.b)}
    (retained : Y.toHahnSeries = p.reindexSeries X.toHahnSeries)
    (symbols : ∀ j, ((S' (p.node j) (p.position i,false)).atlas.tree.array sign).toHahnSeries =
      p.reindexSeries ((S j (i,false)).atlas.tree.array sign).toHahnSeries) :
    differentiatedArraySeries S' (p.position i,false) sign Y = p.reindexSeries (differentiatedArraySeries S (i,false) sign X) := by
  classical
  rw [differentiatedArraySeries,differentiatedArraySeries,map_add,p.slotDerivativeArray_series i retained,map_sum]
  congr 1
  let used := Finset.univ.map p.node.toEmbedding
  symm
  calc
    _ = ∑ j ∈ used, (exponentWeightArray j Y).toHahnSeries *
        ((S' j (p.position i,false)).atlas.tree.array sign).toHahnSeries := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j hj
      change p.reindexSeries ((exponentWeightArray j X).toHahnSeries * ((S j (i,false)).atlas.tree.array sign).toHahnSeries) =
        (exponentWeightArray (p.node j) Y).toHahnSeries * ((S' (p.node j) (p.position i,false)).atlas.tree.array sign).toHahnSeries
      rw [map_mul,p.exponentWeightArray_series j retained,symbols]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ used)
      intro j _ outside
      have fresh : j ∉ range p.node := by
        rintro ⟨l,rfl⟩
        exact outside (Finset.mem_map.mpr ⟨l,Finset.mem_univ _,rfl⟩)
      rw [p.exponentWeightArray_inserted fresh retained,zero_mul]

#print axioms coefficientPullback_derivative
#print axioms differentiatedArraySeries_of_symbols

end Hilbert16.CleanRoom.Retention
