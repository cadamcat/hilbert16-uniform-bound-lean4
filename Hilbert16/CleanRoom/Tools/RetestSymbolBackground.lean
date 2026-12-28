import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestGraftedSeries
import Hilbert16.CleanRoom.Tools.RetestTailArithmetic
import Hilbert16.CleanRoom.Tools.RetestTailArithmeticCompare
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Pending.BackgroundChildArray
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained coefficients of the background series in an owning symbol -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols
open Set Classical Hilbert16.Blueprint Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val+1 < m)

/-- The selected background coefficient is the restriction of the
original signed array to the full extracted prefix. -/
theorem backgroundCoef_coeff (l : Fin m) (a : ℝ) (sign : Bool) (ν : Retest.FlagExponent m) :
    ((backgroundCoef C D i hi l a).tail.atlas.tree.array sign).coeff ν =
      if (∀ q : Fin m, q.val < i.val → exponentCoordinates m ν q = 0) ∧
          exponentCoordinates m ν i = a then ((C.backgroundAtlas l).tree.array sign).coeff ν else 0 := by
  have read := (backgroundCoefOf_spec C D i hi l a).2.2.1 sign ν
  change ((backgroundCoef C D i hi l a).tail.atlas.tree.array sign).coeff ν = _ at read
  rw [read]
  have prefixEq : (∀ (j : Fin m) (hj : j.val < (nextBand i hi).val),
      exponentCoordinates m ν j = childPrefix i a ⟨j.val,hj⟩) ↔
      (∀ q : Fin m, q.val < i.val → exponentCoordinates m ν q = 0) ∧
        exponentCoordinates m ν i = a := by
    constructor
    · intro h
      constructor
      · intro q hq
        have e := h q (by change q.val < i.val+1; omega)
        rw [show (⟨q.val,_⟩ : Fin (i.val+1)) = Fin.castSucc ⟨q.val,hq⟩ from rfl,childPrefix,Fin.snoc_castSucc] at e
        exact e
      · have e := h i (Nat.lt_succ_self _)
        rw [show (⟨i.val,_⟩ : Fin (i.val+1)) = Fin.last i.val from rfl,childPrefix,Fin.snoc_last] at e
        exact e
    · rintro ⟨before,atRate⟩ q hq
      by_cases lt : q.val < i.val
      · rw [before q lt,show (⟨q.val,hq⟩ : Fin (i.val+1)) = Fin.castSucc ⟨q.val,lt⟩ from rfl,childPrefix,Fin.snoc_castSucc]
        rfl
      · have eq : q = i := Fin.ext (by change q.val < i.val+1 at hq; omega)
        subst q
        rw [show (⟨i.val,hq⟩ : Fin (i.val+1)) = Fin.last i.val from rfl,childPrefix,Fin.snoc_last]
        exact atRate
  by_cases h : (∀ q : Fin m, q.val < i.val → exponentCoordinates m ν q = 0) ∧ exponentCoordinates m ν i = a
  · rw [if_pos h,if_pos (prefixEq.mpr h)]
  · rw [if_neg h,if_neg (mt prefixEq.mp h)]

/-- The actual series gives the same coefficient even if the child is
absent from both syntactic supports. -/
theorem backgroundSeries_coef_array (l : Fin m) (a : ℝ) :
    ((backgroundSeries C D i hi l).coef a).tail.atlas.tree.array =
      (backgroundCoef C D i hi l a).tail.atlas.tree.array := by
  classical
  simp only [backgroundSeries]
  by_cases h : a ∈ (C.backgroundAtlas l).tree.children true i 0 ∪ (C.backgroundAtlas l).tree.children false i 0
  · erw [if_pos h]
  · erw [if_neg h]
    rw [CoefTail.zero_array]
    symm
    apply backgroundChild_array_zero C l i hi a
    · intro sign hz
      cases sign
      · exact h (Or.inr hz)
      · exact h (Or.inl hz)
    · exact (backgroundCoefOf_spec C D i hi l a).2.2.1

#print axioms backgroundCoef_coeff
#print axioms backgroundSeries_coef_array

end Hilbert16.OwningSymbols

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {C : PacketCore E.Tag E.F E.n E.b} {C' : PacketCore D.Tag D.F D.n D.b}
  (L : PacketData C) (L' : PacketData C') (i : Fin E.m)
  (hi : i.val+1 < E.m) (hi' : (p.node i).val+1 < D.m)

/-- Extracting a current-background coefficient at a retained owning
band commutes with the full retained array map. -/
theorem backgroundCoef_retained (l : Fin E.m)
    (retained : ∀ sign, ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (a : ℝ) (sign : Bool) :
    ((backgroundCoef C' L' (p.node i) hi' (p.node l) a).tail.atlas.tree.array sign).toHahnSeries =
      p.reindexSeries (((backgroundCoef C L i hi l a).tail.atlas.tree.array sign).toHahnSeries) := by
  classical
  apply HahnSeries.ext
  funext ν
  by_cases kept : ν ∈ range (raiseExponent p.node)
  · obtain ⟨μ,rfl⟩ := kept
    rw [p.reindexSeries_retained]
    change ((backgroundCoef C' L' (p.node i) hi' (p.node l) a).tail.atlas.tree.array sign).coeff (raiseExponent p.node μ) =
      p.coefficientPullback (((backgroundCoef C L i hi l a).tail.atlas.tree.array sign).coeff μ)
    rw [backgroundCoef_coeff,backgroundCoef_coeff]
    have ex : exponentCoordinates D.m (raiseExponent p.node μ) (p.node i) = exponentCoordinates E.m μ i := by
      simp only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_old]
    have iff : ((∀ q : Fin D.m, q.val < (p.node i).val → exponentCoordinates D.m (raiseExponent p.node μ) q = 0) ∧
          exponentCoordinates D.m (raiseExponent p.node μ) (p.node i) = a) ↔
        ((∀ q : Fin E.m, q.val < i.val → exponentCoordinates E.m μ q = 0) ∧ exponentCoordinates E.m μ i = a) := by
      exact and_congr (p.exponent_prefix_zero i μ) (by rw [ex])
    by_cases h : (∀ q : Fin E.m, q.val < i.val → exponentCoordinates E.m μ q = 0) ∧ exponentCoordinates E.m μ i = a
    · rw [if_pos h,if_pos (iff.mpr h)]
      have eq := congrArg (fun z => z.coeff (raiseExponent p.node μ)) (retained sign)
      rw [p.reindexSeries_retained] at eq
      exact eq
    · rw [if_neg h,if_neg (mt iff.mp h),map_zero]
  · rw [p.reindexSeries_new _ kept]
    change ((backgroundCoef C' L' (p.node i) hi' (p.node l) a).tail.atlas.tree.array sign).coeff ν = 0
    rw [backgroundCoef_coeff]
    split_ifs
    · have eq := congrArg (fun z => z.coeff ν) (retained sign)
      rw [p.reindexSeries_new _ kept] at eq
      exact eq
    · rfl

/-- The full owning-band background series retains each actual
coefficient, whether or not its syntactic child occurs. -/
theorem backgroundSeries_retained (l : Fin E.m)
    (retained : ∀ sign, ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries) :
    p.TailSeriesRetained (backgroundSeries C L i hi l) (backgroundSeries C' L' (p.node i) hi' (p.node l)) := by
  intro a sign
  unfold TailSeries.hahnCoefficient
  rw [backgroundSeries_coef_array,backgroundSeries_coef_array]
  exact p.backgroundCoef_retained L L' i hi hi' l retained a sign

#print axioms backgroundCoef_retained
#print axioms backgroundSeries_retained

end Hilbert16.CleanRoom.Retention
