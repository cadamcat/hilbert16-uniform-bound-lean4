import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestFreeSymbols
import Hilbert16.CleanRoom.Tools.RetestIndependentScaleDescent
import Hilbert16.CleanRoom.Tools.RetestIndependentSymbolDerivative
import Hilbert16.CleanRoom.Tools.RetestIndependentSymbolRows
import Hilbert16.CleanRoom.Tools.RetestIndependentTailArithmetic
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Pending.SymbolScaleDerivGerms
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
/-! # The finite affine derivative recursion on retained rows -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols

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
  (later : LaterScaleSeries C L i hi) (later' : LaterScaleSeries C' L' (p.node i) hi')

private theorem ordinaryFreeSlotConstant_zero {M N K : ℕ} {G : FlagSignature M K}
    (i : Fin N) (imaginary : Bool) (l : Fin K) :
    freeSlotConstant (F := G) (Fin.castAdd K i,imaginary) (G.freeNode l) = 0 := by
  let h : G.freeNode l ∈ range G.freeNode := ⟨l,rfl⟩
  have choice : h.choose = l := G.freeNode.injective h.choose_spec
  rw [freeSlotConstant,dif_pos h,choice]
  change fderiv ℝ (ContinuousLinearMap.proj (Fin.natAdd N l) : ComplexSpace (N+K) →L[ℝ] ℂ) 0
    (Pi.single (Fin.castAdd K i) (if imaginary then Complex.I else 1)) = 0
  rw [ContinuousLinearMap.fderiv]
  have ne : Fin.natAdd N l ≠ Fin.castAdd K i := by
    intro eq
    have read := congrArg Fin.val eq
    simp at read
    omega
  simp [Pi.single_apply,ne]

private theorem independentFreeSlotConstant_eq (l : Fin E.k) :
    freeSlotConstant (F := D.F) (unknownDerivativeSlot D.n D.k slot imaginary) (p.node (E.F.freeNode l)) =
      freeSlotConstant (F := E.F) (unknownDerivativeSlot E.n E.k slot imaginary) (E.F.freeNode l) := by
  rw [p.freeNode]
  unfold unknownDerivativeSlot
  rw [ordinaryFreeSlotConstant_zero,ordinaryFreeSlotConstant_zero]

/-- The selected intercept and slope retain the exact coefficient
arrays once the actual current-scale and differentiated background
series do. The recursion depth only needs to cover the retained later
nodes of the row. -/
theorem independentAffineDescent_retained
    (scales : ∀ l ∉ range E.F.freeNode,
      p.IndependentTailSeriesRetained π base (scaleDescent C L i hi later E.m l).val
        (scaleDescent C' L' (p.node i) hi' later' D.m (p.node l)).val)
    (background : ∀ l ∉ range E.F.freeNode,
      p.IndependentTailSeriesRetained π base (backgroundSeries C L i hi l) (backgroundSeries C' L' (p.node i) hi' (p.node l)))
    (derivative : ∀ l ∉ range E.F.freeNode,
      p.IndependentTailSeriesRetained π base (derivativeSeries C L i hi (unknownDerivativeSlot E.n E.k slot imaginary) σ src l)
        (derivativeSeries C' L' (p.node i) hi' (unknownDerivativeSlot D.n D.k slot imaginary) σ' src' (p.node l))) :
    ∀ (l : Fin E.m) (d d' : ℕ), E.m-l.val ≤ d → E.m-l.val ≤ d' →
      let ab := (affineDescent C L i hi (unknownDerivativeSlot E.n E.k slot imaginary) σ src later d l).val
      let ab' := (affineDescent C' L' (p.node i) hi' (unknownDerivativeSlot D.n D.k slot imaginary) σ' src' later' d' (p.node l)).val
      p.IndependentTailSeriesRetained π base ab.1 ab'.1 ∧ p.IndependentTailSeriesRetained π base ab.2 ab'.2 := by
  intro l
  induction eq : E.m-l.val using Nat.strong_induction_on generalizing l with
  | _ rank ih =>
    intro d d' hd hd'
    have hl := l.isLt
    cases d with
    | zero => omega
    | succ d =>
      cases d' with
      | zero => omega
      | succ d' =>
        by_cases free : l ∈ range E.F.freeNode
        · obtain ⟨j,rfl⟩ := free
          have free' : p.node (E.F.freeNode j) ∈ range D.F.freeNode := ⟨p.free j,(p.freeNode j).symm⟩
          simp only [affineDescent,if_pos free',if_pos (show E.F.freeNode j ∈ range E.F.freeNode from ⟨j,rfl⟩)]
          rw [p.independentFreeSlotConstant_eq slot imaginary j]
          exact ⟨IndependentTailSeriesRetained.constant _,IndependentTailSeriesRetained.zero⟩
        · have free' := p.dependent l free
          simp only [affineDescent,if_neg free,if_neg free']
          have earlier (q : Fin E.m) (hq : l < q) : E.m-q.val < rank := by
            rw [← eq]
            change l.val < q.val at hq
            omega
          have prev (q : Fin E.m) (hq : l < q) :=
            ih (E.m-q.val) (earlier q hq) q rfl d d' (by have := earlier q hq; omega) (by have := earlier q hq; omega)
          constructor
          · apply (scales l free).mul
            apply IndependentTailSeriesRetained.add
            · apply p.independentLaterLinear_retained π base l free
              intro q hq
              exact (prev q hq).1
            · exact derivative l free
          · apply (scales l free).mul
            apply IndependentTailSeriesRetained.add
            · apply p.independentLaterLinear_retained π base l free
              intro q hq
              exact (prev q hq).2
            · exact (background l free).euler.scale (-1)

/-- The retained formal owning derivative is the negative intercept
multiplied by the geometric series of the actual positive-order slope. -/
theorem independentSymbolDescent_retained
    (scales : ∀ l ∉ range E.F.freeNode,
      p.IndependentTailSeriesRetained π base (scaleDescent C L i hi later E.m l).val
        (scaleDescent C' L' (p.node i) hi' later' D.m (p.node l)).val)
    (background : ∀ l ∉ range E.F.freeNode,
      p.IndependentTailSeriesRetained π base (backgroundSeries C L i hi l) (backgroundSeries C' L' (p.node i) hi' (p.node l)))
    (derivative : ∀ l ∉ range E.F.freeNode,
      p.IndependentTailSeriesRetained π base (derivativeSeries C L i hi (unknownDerivativeSlot E.n E.k slot imaginary) σ src l)
        (derivativeSeries C' L' (p.node i) hi' (unknownDerivativeSlot D.n D.k slot imaginary) σ' src' (p.node l))) :
    p.IndependentTailSeriesRetained π base (symbolDescent C L i hi (unknownDerivativeSlot E.n E.k slot imaginary) σ src later).val
      (symbolDescent C' L' (p.node i) hi' (unknownDerivativeSlot D.n D.k slot imaginary) σ' src' later').val := by
  have le : E.m ≤ D.m := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.node.toEmbedding
  have ab := p.independentAffineDescent_retained π base L L' i hi hi' slot imaginary σ σ' src src' later later'
    scales background derivative i E.m D.m (by omega) (by omega)
  unfold symbolDescent
  apply IndependentTailSeriesRetained.scale
  apply ab.1.mul
  exact ab.2.geom _ _ _ _

#print axioms independentAffineDescent_retained
#print axioms independentSymbolDescent_retained

end Hilbert16.CleanRoom.Retention
