import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestIndependentSymbolBackground
import Hilbert16.CleanRoom.Tools.RetestIndependentTailArithmetic
import Hilbert16.CleanRoom.Tools.RetestIndependentUnknownArrays
import Hilbert16.CleanRoom.Tools.RetestSymbolDerivative
import Hilbert16.CleanRoom.Tools.RetestTailArithmetic
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Independent ambient unknown derivative of the selected background series -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {r : ℕ} {u : Space r} {TU TW : Type}
  {C : PacketCore TU E.F (E.n+r) (Fin.append E.b u)}
  {C' : PacketCore TW D.F (D.n+r) (Fin.append D.b u)}
  (π : Space (D.n+r) →L[ℝ] Space (E.n+r)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  (L : PacketData C) (L' : PacketData C') (i : Fin E.m)
  (hi : i.val+1 < E.m) (hi' : (p.node i).val+1 < D.m)
  (slot : Fin r) (imaginary : Bool)
  (σ : ∀ q : Fin E.m, nextBand i hi ≤ q → ∀ t : ComplexDerivativeSlot ((E.n+r)+E.k), SymbolTail C L q t)
  (σ' : ∀ q : Fin D.m, nextBand (p.node i) hi' ≤ q → ∀ t : ComplexDerivativeSlot ((D.n+r)+D.k), SymbolTail C' L' q t)
  (src : LaterSlotSources C L i hi (unknownDerivativeSlot E.n E.k slot imaginary) σ)
  (src' : LaterSlotSources C' L' (p.node i) hi' (unknownDerivativeSlot D.n D.k slot imaginary) σ')

/-- The selected differentiated background coefficient uses the ordinary
coefficient derivative and only the symbols strictly after its own band.
An inserted node has zero exponent weight. -/
theorem independentDerivativeCoef_retained
    (select : ∀ (t : Space D.n) (x : Space r), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x) (l : Fin E.m)
    (retained : ∀ sign, ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (later : ∀ (q : Fin E.m) (h : nextBand i hi ≤ q) (h' : nextBand (p.node i) hi' ≤ p.node q) (sign : Bool),
      ((σ' (p.node q) h' (unknownDerivativeSlot D.n D.k slot imaginary)).atlas.tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((σ q h (unknownDerivativeSlot E.n E.k slot imaginary)).atlas.tree.array sign).toHahnSeries)
    (a : ℝ) (sign : Bool) :
    ((derivativeCoef C' L' (p.node i) hi' (unknownDerivativeSlot D.n D.k slot imaginary) σ' src' (p.node l) a).tail.atlas.tree.array sign).toHahnSeries =
      p.independentReindexSeries π base (((derivativeCoef C L i hi (unknownDerivativeSlot E.n E.k slot imaginary) σ src l a).tail.atlas.tree.array sign).toHahnSeries) := by
  classical
  unfold derivativeCoef
  rw [derivativeCoefOf_array,derivativeCoefOf_array,map_add,map_sum]
  let X := (backgroundCoefOf C L i hi l a).tail.atlas.tree.array sign
  let Y := (backgroundCoefOf C' L' (p.node i) hi' (p.node l) a).tail.atlas.tree.array sign
  have keep : Y.toHahnSeries = p.independentReindexSeries π base X.toHahnSeries :=
    p.independentBackgroundCoef_retained π base L L' i hi hi' l retained a sign
  rw [p.unknownSlotDerivativeArray_series π base select slot imaginary keep]
  congr 1
  let nodes := Finset.univ.map p.node.toEmbedding
  let f := fun q : Fin D.m => if h : nextBand (p.node i) hi' ≤ q then
    (exponentWeightArray q Y).toHahnSeries * ((σ' q h (unknownDerivativeSlot D.n D.k slot imaginary)).atlas.tree.array sign).toHahnSeries else 0
  let g := fun q : Fin E.m => p.independentReindexSeries π base (if h : nextBand i hi ≤ q then
    (exponentWeightArray q X).toHahnSeries * ((σ q h (unknownDerivativeSlot E.n E.k slot imaginary)).atlas.tree.array sign).toHahnSeries else 0)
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
      · rw [p.independentExponentWeight_fresh π base fresh keep,zero_mul]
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
      · rw [dif_pos h,dif_pos (same.mpr h),map_mul,p.independentExponentWeight_series π base q keep,later q h (same.mpr h) sign]
      · rw [dif_neg h,dif_neg (fun h' => h (same.mp h')),map_zero]

/-- The whole actual series of differentiated background coefficients
retains each signed array under the exponent insertion. -/
theorem independentDerivativeSeries_retained
    (select : ∀ (t : Space D.n) (x : Space r), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x) (l : Fin E.m)
    (retained : ∀ sign, ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (later : ∀ (q : Fin E.m) (h : nextBand i hi ≤ q) (h' : nextBand (p.node i) hi' ≤ p.node q) (sign : Bool),
      ((σ' (p.node q) h' (unknownDerivativeSlot D.n D.k slot imaginary)).atlas.tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((σ q h (unknownDerivativeSlot E.n E.k slot imaginary)).atlas.tree.array sign).toHahnSeries) :
    p.IndependentTailSeriesRetained π base (derivativeSeries C L i hi (unknownDerivativeSlot E.n E.k slot imaginary) σ src l)
      (derivativeSeries C' L' (p.node i) hi' (unknownDerivativeSlot D.n D.k slot imaginary) σ' src' (p.node l)) := by
  intro a sign
  unfold TailSeries.hahnCoefficient
  rw [derivativeSeries_coef_array,derivativeSeries_coef_array]
  exact p.independentDerivativeCoef_retained π base L L' i hi hi' slot imaginary σ σ' src src' select l retained later a sign


#print axioms independentDerivativeSeries_retained

#print axioms independentDerivativeCoef_retained

end Hilbert16.CleanRoom.Retention
