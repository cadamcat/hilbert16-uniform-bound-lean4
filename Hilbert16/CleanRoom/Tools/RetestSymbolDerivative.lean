import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestDerivativeArrays
import Hilbert16.CleanRoom.Tools.RetestSymbolBackground
import Hilbert16.CleanRoom.Tools.RetestTailArithmetic
import Hilbert16.CleanRoom.Tools.RetestTailArithmeticCompare
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The later-symbol contributions to retained background derivatives -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols
open Set Classical Hilbert16.Blueprint Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m) (hi : i.val+1 < m)
  (slot : ComplexDerivativeSlot (n+k))
  (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ t : ComplexDerivativeSlot (n+k), SymbolTail C D q t)
  (src : LaterSlotSources C D i hi slot σ)

/-- The selected derivative series retains the actual differentiated
coefficient even when the background child is absent from both signs. -/
theorem derivativeSeries_coef_array (l : Fin m) (a : ℝ) :
    ((derivativeSeries C D i hi slot σ src l).coef a).tail.atlas.tree.array =
      (derivativeCoef C D i hi slot σ src l a).tail.atlas.tree.array := by
  classical
  simp only [derivativeSeries]
  by_cases h : a ∈ (backgroundSeries C D i hi l).support
  · erw [if_pos h]
  · erw [if_neg h]
    rw [CoefTail.zero_array]
    symm
    apply derivativeCoefOf_absent C D i hi slot σ src l a
    intro sign hz
    cases sign
    · exact h (Or.inr hz)
    · exact h (Or.inl hz)

end Hilbert16.OwningSymbols

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {C : PacketCore E.Tag E.F E.n E.b} {C' : PacketCore D.Tag D.F D.n D.b}
  (L : PacketData C) (L' : PacketData C') (i : Fin E.m)
  (hi : i.val+1 < E.m) (hi' : (p.node i).val+1 < D.m)
  (slot : Fin (E.n+E.k))
  (σ : ∀ q : Fin E.m, nextBand i hi ≤ q → ∀ t : ComplexDerivativeSlot (E.n+E.k), SymbolTail C L q t)
  (σ' : ∀ q : Fin D.m, nextBand (p.node i) hi' ≤ q → ∀ t : ComplexDerivativeSlot (D.n+D.k), SymbolTail C' L' q t)
  (src : LaterSlotSources C L i hi (slot,false) σ)
  (src' : LaterSlotSources C' L' (p.node i) hi' (p.position slot,false) σ')

/-- The selected differentiated background coefficient uses the ordinary
coefficient derivative and only the symbols strictly after its own band.
An inserted node has zero exponent weight. -/
theorem derivativeCoef_retained (l : Fin E.m)
    (retained : ∀ sign, ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (later : ∀ (q : Fin E.m) (h : nextBand i hi ≤ q) (h' : nextBand (p.node i) hi' ≤ p.node q) (sign : Bool),
      ((σ' (p.node q) h' (p.position slot,false)).atlas.tree.array sign).toHahnSeries =
        p.reindexSeries ((σ q h (slot,false)).atlas.tree.array sign).toHahnSeries)
    (a : ℝ) (sign : Bool) :
    ((derivativeCoef C' L' (p.node i) hi' (p.position slot,false) σ' src' (p.node l) a).tail.atlas.tree.array sign).toHahnSeries =
      p.reindexSeries (((derivativeCoef C L i hi (slot,false) σ src l a).tail.atlas.tree.array sign).toHahnSeries) := by
  classical
  unfold derivativeCoef
  rw [derivativeCoefOf_array,derivativeCoefOf_array,map_add,map_sum]
  let X := (backgroundCoefOf C L i hi l a).tail.atlas.tree.array sign
  let Y := (backgroundCoefOf C' L' (p.node i) hi' (p.node l) a).tail.atlas.tree.array sign
  have keep : Y.toHahnSeries = p.reindexSeries X.toHahnSeries :=
    p.backgroundCoef_retained L L' i hi hi' l retained a sign
  rw [p.slotDerivativeArray_series slot keep]
  congr 1
  let nodes := Finset.univ.map p.node.toEmbedding
  let f := fun q : Fin D.m => if h : nextBand (p.node i) hi' ≤ q then
    (exponentWeightArray q Y).toHahnSeries * ((σ' q h (p.position slot,false)).atlas.tree.array sign).toHahnSeries else 0
  let g := fun q : Fin E.m => p.reindexSeries (if h : nextBand i hi ≤ q then
    (exponentWeightArray q X).toHahnSeries * ((σ q h (slot,false)).atlas.tree.array sign).toHahnSeries else 0)
  change ∑ q, f q = ∑ q, g q
  calc
    _ = ∑ q ∈ nodes, f q := by
      symm
      apply Finset.sum_subset (Finset.subset_univ nodes)
      intro q _ hn
      have fresh : q ∉ range p.node := by
        rintro ⟨l,rfl⟩
        exact hn (Finset.mem_map.mpr ⟨l,Finset.mem_univ _,rfl⟩)
      dsimp [f]
      split_ifs
      · rw [p.exponentWeightArray_inserted fresh keep,zero_mul]
      · rfl
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro q _
      change f (p.node q) = g q
      have same : nextBand (p.node i) hi' ≤ p.node q ↔ nextBand i hi ≤ q := by
        change (p.node i).val+1 ≤ (p.node q).val ↔ i.val+1 ≤ q.val
        rw [Nat.succ_le_iff,Nat.succ_le_iff]
        exact p.node.lt_iff_lt
      dsimp [f,g]
      by_cases h : nextBand i hi ≤ q
      · rw [dif_pos h,dif_pos (same.mpr h),map_mul,p.exponentWeightArray_series q keep,later q h (same.mpr h) sign]
      · rw [dif_neg h,dif_neg (fun h' => h (same.mp h')),map_zero]

/-- The whole actual series of differentiated background coefficients
retains each signed array under the exponent insertion. -/
theorem derivativeSeries_retained (l : Fin E.m)
    (retained : ∀ sign, ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (later : ∀ (q : Fin E.m) (h : nextBand i hi ≤ q) (h' : nextBand (p.node i) hi' ≤ p.node q) (sign : Bool),
      ((σ' (p.node q) h' (p.position slot,false)).atlas.tree.array sign).toHahnSeries =
        p.reindexSeries ((σ q h (slot,false)).atlas.tree.array sign).toHahnSeries) :
    p.TailSeriesRetained (derivativeSeries C L i hi (slot,false) σ src l)
      (derivativeSeries C' L' (p.node i) hi' (p.position slot,false) σ' src' (p.node l)) := by
  intro a sign
  unfold TailSeries.hahnCoefficient
  rw [derivativeSeries_coef_array,derivativeSeries_coef_array]
  exact p.derivativeCoef_retained L L' i hi hi' slot σ σ' src src' l retained later a sign

#print axioms derivativeSeries_retained
#print axioms derivativeCoef_retained

end Hilbert16.CleanRoom.Retention
