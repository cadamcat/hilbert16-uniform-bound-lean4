import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestIndependentSymbolRows
import Hilbert16.CleanRoom.Tools.RetestIndependentTailArithmetic
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesPower
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesZero
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolBandInputs
import Hilbert16.OwningSymbols.TailSeries
/-! # The finite descending scales on the retained triangular rows -/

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
  (later : LaterScaleSeries C L i hi) (later' : LaterScaleSeries C' L' (p.node i) hi')

/-- The selected descending scale recursion agrees once its later-scale
inputs and background coefficients agree. Extra inserted levels do not
increase the necessary depth on a retained row, since their coefficient
in that row is zero. -/
theorem independentScaleDescent_retained
    (scaleBase : ∀ (l : Fin E.m) (h : i ≤ l) (dep : l ∉ range E.F.freeNode)
      (h' : p.node i ≤ p.node l) (dep' : p.node l ∉ range D.F.freeNode),
      p.IndependentTailSeriesRetained π base (later l h dep).val (later' (p.node l) h' dep').val)
    (background : ∀ l, l ∉ range E.F.freeNode →
      p.IndependentTailSeriesRetained π base (backgroundSeries C L i hi l) (backgroundSeries C' L' (p.node i) hi' (p.node l))) :
    ∀ (l : Fin E.m) (d d' : ℕ), E.m-l.val ≤ d → E.m-l.val ≤ d' →
      p.IndependentTailSeriesRetained π base (scaleDescent C L i hi later d l).val
        (scaleDescent C' L' (p.node i) hi' later' d' (p.node l)).val := by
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
        by_cases h : i ≤ l ∧ l ∉ range E.F.freeNode
        · have h' : p.node i ≤ p.node l ∧ p.node l ∉ range D.F.freeNode :=
            ⟨p.node.monotone h.1,p.dependent l h.2⟩
          simp only [scaleDescent,dif_pos h,dif_pos h']
          apply (scaleBase l h.1 h.2 h'.1 h'.2).mul
          apply IndependentTailSeriesRetained.exp
          unfold rateIncrement
          apply IndependentTailSeriesRetained.add
          · apply p.independentLaterLinear_retained π base l h.2
            intro q hq
            have lower : E.m-q.val < rank := by rw [← eq]; change l.val < q.val at hq; omega
            exact (ih (E.m-q.val) lower q rfl d d' (by omega) (by omega)).posPart
          · exact (background l h.2).posPart
        · have h' : ¬ (p.node i ≤ p.node l ∧ p.node l ∉ range D.F.freeNode) := by
            intro hn
            apply h
            refine ⟨p.node.le_iff_le.mp hn.1,?_⟩
            rintro ⟨j,rfl⟩
            exact hn.2 ⟨p.free j,(p.freeNode j).symm⟩
          simp only [scaleDescent,dif_neg h,dif_neg h']
          exact IndependentTailSeriesRetained.zero

#print axioms independentScaleDescent_retained

end Hilbert16.CleanRoom.Retention
