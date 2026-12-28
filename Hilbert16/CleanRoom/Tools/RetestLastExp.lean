import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestLastExpArithmetic
import Hilbert16.CleanRoom.Tools.RetestLastExpCompare
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedLastExp
/-! # The retained final band of the actual background exponential -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols Hilbert16.FlagSequences
open Hilbert16.RetestCompatibility.DerivativePassive
open private LeafSeries.coef LeafCoef.germ lastBackgroundSeries lastExpSeries lastLeaf lastLeaf_self lastLeaf_ne expGerm
  from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {C : PacketCore E.Tag E.F E.n E.b} {C' : PacketCore D.Tag D.F D.n D.b}
  (i l : Fin E.m)

/-- The full exponent of an extracted terminal coefficient retains its
one nonzero coordinate. -/
theorem raiseExponent_lastLeaf (a : ℝ) :
    raiseExponent p.node (exponentOfCoordinates E.m (lastLeaf i a)) =
      exponentOfCoordinates D.m (lastLeaf (p.node i) a) := by
  unfold raiseExponent
  rw [exponentCoordinates_ofCoordinates]
  congr 1
  funext j
  by_cases kept : j ∈ range p.node
  · obtain ⟨q,rfl⟩ := kept
    rw [extendScaleCoefficient_old]
    by_cases h : q = i
    · subst q
      rw [lastLeaf_self,lastLeaf_self]
    · rw [lastLeaf_ne i a h,lastLeaf_ne (p.node i) a (fun eq => h (p.node.injective eq))]
  · rw [extendScaleCoefficient_new _ _ _ kept]
    exact (lastLeaf_ne (p.node i) a (fun h => kept ⟨i,h.symm⟩)).symm

/-- The actual final-band coefficient exponential obeys ordinary germ
pullback, with both its constant and positive Taylor coefficients. -/
theorem lastExpCoefficient_retained
    (background : ∀ sign, ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (sign : Bool) (a : ℝ) :
    lastExpCoefficient C' (p.node i) (p.node l) sign a =
      p.coefficientPullback (lastExpCoefficient C i l sign a) := by
  have keep : LeafSeriesRetained p.coefficientPullback (lastBackgroundSeries C i l sign)
      (lastBackgroundSeries C' (p.node i) (p.node l) sign) := by
    intro a
    rw [lastBackground_germ,lastBackground_germ]
    have read := congrArg (fun z => z.coeff (raiseExponent p.node (exponentOfCoordinates E.m (lastLeaf i a)))) (background sign)
    rw [p.reindexSeries_retained,p.raiseExponent_lastLeaf] at read
    exact read
  have constants (z : ℂ) : p.coefficientPullback (ComplexOrdinaryGerm.ofFun (fun _ : Space E.n => z) analyticAt_const) =
      ComplexOrdinaryGerm.ofFun (fun _ : Space D.n => z) analyticAt_const := rfl
  have exponential (g : ComplexOrdinaryGerm E.b) : p.coefficientPullback (expGerm g) = expGerm (p.coefficientPullback g) :=
    expGerm_pullback (coordinateSelector (𝕜 := ℝ) p.ordinary) (funext p.base) g
  exact lastExpSeries_retained _ keep constants exponential a

/-- At a retained final band on both charts the actual selected
exponential tail arrays agree at every exponent. -/
theorem retainedExpCoef_last_series (L : PacketData C) (L' : PacketData C')
    (pos : 0 < i.val) (pos' : 0 < (p.node i).val) (last : i.val+1 = E.m) (last' : (p.node i).val+1 = D.m)
    (background : ∀ sign, ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries) (sign : Bool) :
    ((retainedExpCoef C' L' (p.node i) pos' (p.node l)).tail.atlas.tree.array sign).toHahnSeries =
      p.reindexSeries (((retainedExpCoef C L i pos l).tail.atlas.tree.array sign).toHahnSeries) := by
  classical
  apply HahnSeries.ext
  funext ν
  by_cases kept : ν ∈ range (raiseExponent p.node)
  · obtain ⟨μ,rfl⟩ := kept
    rw [p.reindexSeries_retained]
    change ((retainedExpCoef C' L' (p.node i) pos' (p.node l)).tail.atlas.tree.array sign).coeff (raiseExponent p.node μ) =
      p.coefficientPullback (((retainedExpCoef C L i pos l).tail.atlas.tree.array sign).coeff μ)
    rw [retainedExpCoef_last C L i pos last l sign,retainedExpCoef_last C' L' (p.node i) pos' last' (p.node l) sign]
    have same : (∀ q : Fin D.m, q ≠ p.node i → exponentCoordinates D.m (raiseExponent p.node μ) q = 0) ↔
        (∀ q : Fin E.m, q ≠ i → exponentCoordinates E.m μ q = 0) := by
      constructor
      · intro h q ne
        have read := h (p.node q) (fun eq => ne (p.node.injective eq))
        simpa only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_old] using read
      · intro h q ne
        by_cases hit : q ∈ range p.node
        · obtain ⟨j,rfl⟩ := hit
          simpa only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_old] using h j (fun eq => ne (congrArg p.node eq))
        · simp only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_new _ _ _ hit]
    by_cases h : ∀ q : Fin E.m, q ≠ i → exponentCoordinates E.m μ q = 0
    · rw [if_pos h,if_pos (same.mpr h)]
      rw [show exponentCoordinates D.m (raiseExponent p.node μ) (p.node i) = exponentCoordinates E.m μ i from by
        simp only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_old]]
      exact p.lastExpCoefficient_retained i l background sign _
    · rw [if_neg h,if_neg (mt same.mp h),map_zero]
  · rw [p.reindexSeries_new _ kept]
    change ((retainedExpCoef C' L' (p.node i) pos' (p.node l)).tail.atlas.tree.array sign).coeff ν = 0
    rw [retainedExpCoef_last C' L' (p.node i) pos' last' (p.node l) sign]
    split_ifs with h
    · have rangeν : ν ∈ range (raiseExponent p.node) := raiseExponent_of_supported p.node ν
        (fun j fresh => h j (fun eq => fresh ⟨i,eq.symm⟩))
      exact (kept rangeν).elim
    · rfl

#print axioms lastExpCoefficient_retained
#print axioms retainedExpCoef_last_series

end Hilbert16.CleanRoom.Retention
