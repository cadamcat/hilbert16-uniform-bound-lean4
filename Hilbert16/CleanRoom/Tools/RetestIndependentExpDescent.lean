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
import Hilbert16.CleanRoom.Tools.RetestExpDescent
import Hilbert16.CleanRoom.Tools.RetestExpZeroBand
import Hilbert16.CleanRoom.Tools.RetestIndependentLastExp
import Hilbert16.CleanRoom.Tools.RetestIndependentLastExpMixed
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestIndependentSymbolBackground
import Hilbert16.CleanRoom.Tools.RetestIndependentSymbolGraft
import Hilbert16.CleanRoom.Tools.RetestIndependentTailArithmetic
import Hilbert16.CleanRoom.Tools.RetestTailArithmetic
import Hilbert16.CleanRoom.Tools.RetestTailZero
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedExponential
/-! # Independent ambient background exponential coefficient retention -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols Hilbert16.FlagSequences Hilbert16.IndependentDerivatives
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {r : ℕ} {u : Space r} {TU TW : Type}
  {C : PacketCore TU E.F (E.n+r) (Fin.append E.b u)}
  {C' : PacketCore TW D.F (D.n+r) (Fin.append D.b u)}
  (π : Space (D.n+r) →L[ℝ] Space (E.n+r)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  (L : PacketData C) (L' : PacketData C') (l : Fin E.m)

/-- The selected background exponential retains its complete signed array
when its original background arrays agree. The two starting prefixes
contain exactly the same retained bands, though they may differ by
inserted zero bands. -/
theorem independentRetainedExpCoef_series
    (background : ∀ sign, ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries) :
    ∀ (i : Fin E.m) (j : Fin D.m) (pos : 0 < i.val) (pos' : 0 < j.val),
      (∀ q : Fin E.m, q.val < i.val ↔ (p.node q).val < j.val) → ∀ sign,
      ((retainedExpCoef C' L' j pos' (p.node l)).tail.atlas.tree.array sign).toHahnSeries =
        p.independentReindexSeries π base (((retainedExpCoef C L i pos l).tail.atlas.tree.array sign).toHahnSeries) := by
  intro i j
  induction eq : D.m-j.val using Nat.strong_induction_on generalizing i j with
  | _ rank ih =>
    intro pos pos' align sign
    have le : j ≤ p.node i := Fin.le_iff_val_le_val.mpr (by
      by_contra! h
      exact (lt_irrefl i.val) ((align i).mpr h))
    by_cases atBand : j = p.node i
    · subst j
      by_cases last : i.val+1 = E.m
      · by_cases last' : (p.node i).val+1 = D.m
        · exact p.independentRetainedExpCoef_last_series π base i l L L' pos pos' last last' background sign
        · have next' : (p.node i).val+1 < D.m := by have := (p.node i).isLt; omega
          exact p.independentRetainedExpCoef_last_mixed π base i l last next' L' L pos pos' background sign
      · have next : i.val+1 < E.m := by have := i.isLt; omega
        have lt' : p.node i < p.node (nextBand i next) := p.node.strictMono (Nat.lt_succ_self _)
        have next' : (p.node i).val+1 < D.m := by
          have := (p.node (nextBand i next)).isLt
          change (p.node i).val < (p.node (nextBand i next)).val at lt'
          omega
        have aligned : ∀ q : Fin E.m, q.val < (nextBand i next).val ↔
            (p.node q).val < (nextBand (p.node i) next').val := by
          intro q
          change q.val < i.val+1 ↔ (p.node q).val < (p.node i).val+1
          simp only [Nat.lt_succ_iff]
          exact p.node.le_iff_le.symm
        have smaller : D.m-(nextBand (p.node i) next').val < rank := by
          rw [← eq]
          change D.m-((p.node i).val+1) < D.m-(p.node i).val
          omega
        have later := ih _ smaller (nextBand i next) (nextBand (p.node i) next') rfl
          (Nat.succ_pos _) (Nat.succ_pos _) aligned
        let X := retainedExpCoef C L (nextBand i next) (Nat.succ_pos _) l
        let Y := retainedExpCoef C' L' (nextBand (p.node i) next') (Nat.succ_pos _) (p.node l)
        let cX := expBackgroundProductControl_of_source C L i next l X
          (retainedExpCoef_sources C L (nextBand i next) (Nat.succ_pos _) l)
        let cY := expBackgroundProductControl_of_source C' L' (p.node i) next' (p.node l) Y
          (retainedExpCoef_sources C' L' (nextBand (p.node i) next') (Nat.succ_pos _) (p.node l))
        have laterBand : p.IndependentTailSeriesRetained π base (TailSeries.later X) (TailSeries.later Y) := by
          intro a sign
          rw [TailSeries.hahnCoefficient_later,TailSeries.hahnCoefficient_later]
          split_ifs
          · exact later sign
          · exact (map_zero _).symm
        have bg := p.independentBackgroundSeries_retained π base L L' i next next' l background
        have band : p.IndependentTailSeriesRetained π base (retainedExpSeries C L i next l X cX)
            (retainedExpSeries C' L' (p.node i) next' (p.node l) Y cY) := by
          change p.IndependentTailSeriesRetained π base (TailSeries.mul (TailSeries.later X)
            (TailSeries.exp (backgroundSeries C L i next l).posPart (TailSeries.posPart_positive _)
              (expBackgroundPowerControl C L i next l)) cX)
            (TailSeries.mul (TailSeries.later Y)
              (TailSeries.exp (backgroundSeries C' L' (p.node i) next' (p.node l)).posPart (TailSeries.posPart_positive _)
                (expBackgroundPowerControl C' L' (p.node i) next' (p.node l))) cY)
          exact laterBand.mul (bg.posPart.exp _ _ _ _) _ _
        apply p.independentGraftedSeries_of_coefficients π base i _ _
          (fun a => (((retainedExpSeries C L i next l X cX).coef a).tail.atlas.tree.array sign))
          (fun a => (((retainedExpSeries C' L' (p.node i) next' (p.node l) Y cY).coef a).tail.atlas.tree.array sign))
        · exact retainedExpCoef_step C L i pos next l sign
        · exact retainedExpCoef_step C' L' (p.node i) pos' next' (p.node l) sign
        · exact fun a => band a sign
    · have lt : j < p.node i := lt_of_le_of_ne le atBand
      have fresh : j ∉ range p.node := by
        rintro ⟨q,rfl⟩
        have h := p.node.lt_iff_lt.mp lt
        exact (lt_irrefl (p.node q).val) ((align q).mp h)
      have next' : j.val+1 < D.m := by have := (p.node i).isLt; change j.val < (p.node i).val at lt; omega
      have zero (ν : Retest.FlagExponent D.m) (before : ∀ q : Fin D.m, q.val < j.val → exponentCoordinates D.m ν q = 0)
          (own : exponentCoordinates D.m ν j ≠ 0) : ((C'.backgroundAtlas (p.node l)).tree.array sign).coeff ν = 0 := by
        have outside : ν ∉ range (raiseExponent p.node) := by
          rintro ⟨μ,rfl⟩
          exact own (by simp only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_new _ _ _ fresh])
        have read := congrArg (fun z => z.coeff ν) (background sign)
        rwa [p.independentReindex_new π base _ outside] at read
      rw [retainedExpCoef_step_zero C' L' j next' pos' (p.node l) sign zero]
      have aligned : ∀ q : Fin E.m, q.val < i.val ↔ (p.node q).val < (nextBand j next').val := by
        intro q
        rw [align]
        change (p.node q).val < j.val ↔ (p.node q).val < j.val+1
        have ne : (p.node q).val ≠ j.val := fun h => fresh ⟨q,Fin.ext h⟩
        omega
      exact ih _ (by rw [← eq]; change D.m-(j.val+1) < D.m-j.val; omega)
        i (nextBand j next') rfl pos (Nat.succ_pos _) aligned sign

#print axioms independentRetainedExpCoef_series

end Hilbert16.CleanRoom.Retention
