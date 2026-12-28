import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestIndependentExpDescent
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestIndependentSymbolDescent
import Hilbert16.CleanRoom.Tools.RetestIndependentTailArithmetic
import Hilbert16.CleanRoom.Tools.RetestScaleFactors
import Hilbert16.CleanRoom.Tools.RetestTailArithmetic
import Hilbert16.CleanRoom.Tools.RetestTailZero
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveScales
/-! # The selected later-scale factors in the retained owning-symbol rule -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols Hilbert16.ExponentialMonomial Hilbert16.FlagSequences
open Hilbert16.RetestCompatibility.DerivativePassive Hilbert16.LocalElimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {r : ℕ} {u : Space r} {TU TW : Type}
  {C : PacketCore TU E.F (E.n+r) (Fin.append E.b u)}
  {C' : PacketCore TW D.F (D.n+r) (Fin.append D.b u)}
  (π : Space (D.n+r) →L[ℝ] Space (E.n+r)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  (L : PacketData C) (L' : PacketData C')

/-- Restricting the two displayed monomials to aligned zero prefixes
retains their full formal arrays. -/
theorem independentRetainedScaleMonomial_series (i : Fin E.m) (hi : i.val+1 < E.m) (hi' : (p.node i).val+1 < D.m)
    (l : Fin E.m) (hl : i ≤ l) (dep : l ∉ range E.F.freeNode) (hl' : p.node i ≤ p.node l)
    (monomial : ∀ γ sign, ((taylorTree C' (extendScaleCoefficient p.node γ)).array sign).toHahnSeries =
      p.independentReindexSeries π base (((taylorTree C γ).array sign).toHahnSeries)) (sign : Bool) :
    ((retainedScaleMonomial C' L' (nextBand (p.node i) hi') (p.node l) (Nat.succ_pos _)
      (Nat.succ_le_succ (Fin.le_iff_val_le_val.mp hl'))).tail.atlas.tree.array sign).toHahnSeries =
      p.independentReindexSeries π base (((retainedScaleMonomial C L (nextBand i hi) l (Nat.succ_pos _)
        (Nat.succ_le_succ (Fin.le_iff_val_le_val.mp hl))).tail.atlas.tree.array sign).toHahnSeries) := by
  classical
  apply HahnSeries.ext
  funext ν
  by_cases kept : ν ∈ range (raiseExponent p.node)
  · obtain ⟨μ,rfl⟩ := kept
    rw [p.independentReindex_retained π base]
    change ((retainedScaleMonomial C' L' (nextBand (p.node i) hi') (p.node l) (Nat.succ_pos _)
      (Nat.succ_le_succ (Fin.le_iff_val_le_val.mp hl'))).tail.atlas.tree.array sign).coeff (raiseExponent p.node μ) =
      (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base) (((retainedScaleMonomial C L (nextBand i hi) l (Nat.succ_pos _)
        (Nat.succ_le_succ (Fin.le_iff_val_le_val.mp hl))).tail.atlas.tree.array sign).coeff μ)
    unfold retainedScaleMonomial
    rw [retainedMonomialCoef_array,retainedMonomialCoef_array]
    have same : (∀ q : Fin D.m, q.val < (nextBand (p.node i) hi').val → exponentCoordinates D.m (raiseExponent p.node μ) q = 0) ↔
        (∀ q : Fin E.m, q.val < (nextBand i hi).val → exponentCoordinates E.m μ q = 0) := by
      constructor
      · intro h q lt
        have le : q ≤ i := Fin.le_iff_val_le_val.mpr (by change q.val < i.val+1 at lt; omega)
        have read := h (p.node q) (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (p.node.monotone le)))
        simpa only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_old] using read
      · intro h q lt
        by_cases hit : q ∈ range p.node
        · obtain ⟨j,rfl⟩ := hit
          have le : p.node j ≤ p.node i := Fin.le_iff_val_le_val.mpr (by change (p.node j).val < (p.node i).val+1 at lt; omega)
          have old := p.node.le_iff_le.mp le
          simpa only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_old] using
            h j (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp old))
        · simp only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_new _ _ _ hit]
    by_cases h : ∀ q : Fin E.m, q.val < (nextBand i hi).val → exponentCoordinates E.m μ q = 0
    · rw [if_pos h,if_pos (same.mpr h)]
      have eq := congrArg (fun z => z.coeff (raiseExponent p.node μ)) (monomial (laterShiftExponent E.F l 1) sign)
      rw [p.independentReindex_retained π base,p.laterShiftExponent_retained l dep] at eq
      exact eq
    · rw [if_neg h,if_neg (mt same.mp h),map_zero]
  · rw [p.independentReindex_new π base _ kept]
    change ((retainedScaleMonomial C' L' (nextBand (p.node i) hi') (p.node l) (Nat.succ_pos _)
      (Nat.succ_le_succ (Fin.le_iff_val_le_val.mp hl'))).tail.atlas.tree.array sign).coeff ν = _
    unfold retainedScaleMonomial
    rw [retainedMonomialCoef_array]
    split_ifs
    · have eq := congrArg (fun z => z.coeff ν) (monomial (laterShiftExponent E.F l 1) sign)
      rw [p.independentReindex_new π base _ kept,p.laterShiftExponent_retained l dep] at eq
      exact eq
    · rfl

/-- The actual chosen later-scale coefficient is the product of the
selected background exponential and the displayed later monomial. -/
theorem independentRetainedScaleSeries_of_monomial
    (background : ∀ l ∉ range E.F.freeNode, ∀ sign,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (monomial : ∀ γ sign, ((taylorTree C' (extendScaleCoefficient p.node γ)).array sign).toHahnSeries =
      p.independentReindexSeries π base (((taylorTree C γ).array sign).toHahnSeries))
    (i : Fin E.m) (hi : i.val+1 < E.m) (hi' : (p.node i).val+1 < D.m)
    (l : Fin E.m) (hl : i ≤ l) (dep : l ∉ range E.F.freeNode) (hl' : p.node i ≤ p.node l) (dep' : p.node l ∉ range D.F.freeNode) :
    p.IndependentTailSeriesRetained π base (retainedScaleSeries C L i hi l hl dep)
      (retainedScaleSeries C' L' (p.node i) hi' (p.node l) hl' dep') := by
  intro a sign
  unfold retainedScaleSeries
  rw [TailSeries.hahnCoefficient_later,TailSeries.hahnCoefficient_later]
  split_ifs
  · rw [retainedScaleCoef_array,retainedScaleCoef_array]
    change ((_ * _ : Retest.CoefficientArray D.m (ComplexOrdinaryGerm (Fin.append D.b u)))).toHahnSeries =
      p.independentReindexSeries π base ((_ * _ : Retest.CoefficientArray E.m (ComplexOrdinaryGerm (Fin.append E.b u)))).toHahnSeries
    rw [Retest.CoefficientArray.toHahnSeries_mul,Retest.CoefficientArray.toHahnSeries_mul,map_mul]
    have aligned : ∀ q : Fin E.m, q.val < (nextBand i hi).val ↔ (p.node q).val < (nextBand (p.node i) hi').val := by
      intro q
      change q.val < i.val+1 ↔ (p.node q).val < (p.node i).val+1
      simp only [Nat.lt_succ_iff]
      exact p.node.le_iff_le.symm
    rw [p.independentRetainedExpCoef_series π base L L' l (background l dep) (nextBand i hi) (nextBand (p.node i) hi')
      (Nat.succ_pos _) (Nat.succ_pos _) aligned sign,p.independentRetainedScaleMonomial_series π base L L' i hi hi' l hl dep hl' monomial sign]
  · exact (map_zero _).symm

#print axioms independentRetainedScaleSeries_of_monomial

end Hilbert16.CleanRoom.Retention
